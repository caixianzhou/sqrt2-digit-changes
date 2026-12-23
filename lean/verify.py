"""Run via lake env python3 verify.py after installing the pinned dependencies."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "leanprover/lean4:v4.35.0"
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {"DigitChanges." + name for name in
           ("main_theorem", "decimal_corollary", "signed_general",
            "quadratic_corollary", "local_jump", "fourPrimePaths",
            "modular_steps", "LocalCount.split_atoms", "Sharpness.scalar_iff", "Sharpness.omit_one",
            "Sharpness.two_edges", "Sharpness.mod_six", "Eight.certificate")}
DENY = re.compile(r"\b(?:axiom|sorry|admit|sorryAx|native_decide|unsafe|implemented_by|extern|ofReduceBool)\b")
IMPORTS = re.compile(r"^(?:public )?import ((?:DigitChanges|FourAtom)[.A-Za-z0-9]*)", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")

def run():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--jobs", type=int, default=2)
    args.add_argument("--replay", action="store_true")
    opts = args.parse_args()
    if not os.environ.get("LEAN_PATH"):
        raise RuntimeError("Use lake env python3 verify.py in the project directory.")
    if (ROOT / "lean-toolchain").read_text().strip() != PIN:
        raise RuntimeError("Unexpected toolchain")
    ver = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    print(ver.rstrip(), flush=True)
    if "version 4.35.0," not in ver:
        raise RuntimeError("Lean version differs from the pinned version")
    mods = {}
    def visit(name):
        if name in mods:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        text = (ROOT/rel).read_text(encoding="utf8")
        if DENY.search(text):
            raise ValueError(f"Disallowed source token in {name}")
        children = set(IMPORTS.findall(text))
        mods[name] = (rel, children)
        for child in children:
            visit(child)
    visit("DigitChanges")
    on_disk = set(ROOT.glob("*.lean")) | set((ROOT / "DigitChanges").rglob("*.lean"))
    if on_disk != {ROOT/v[0] for v in mods.values()}:
        raise ValueError("Unexpected Lean sources outside the import graph")
    with tempfile.TemporaryDirectory(prefix="digit-changes-") as tmp:
        out = Path(tmp)
        deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep)
                if p and Path(p).resolve() not in (ROOT, (ROOT/".lake/build/lib/lean").resolve())]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
        def build(name):
            path = mods[name][0]
            dest = out / path.with_suffix(".olean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            task = subprocess.run(["lean", "-DwarningAsError=true", "-j", "3",
                                   "-o", str(dest), str(path)], text=True,
                                  env=env, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if task.returncode:
                raise RuntimeError(task.stdout)
            hits = AXIOMS.findall(task.stdout)
            for decl, ax in hits:
                if set(ax.split(", ")) - EXPECTED:
                    raise ValueError(f"{decl} depends on {ax}")
            return hits
        todo, pending, done, checks = set(mods), {}, set(), {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            while todo or pending:
                for name in sorted(todo):
                    if mods[name][1] <= done:
                        pending[pool.submit(build, name)] = name
                        todo.remove(name)
                if not pending:
                    raise RuntimeError("Unresolvable import graph")
                finished, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
                for job in finished:
                    name = pending.pop(job)
                    checks.update(job.result())
                    done.add(name)
                    print(f"Checked {name}", flush=True)
        if not TARGETS.issubset(checks):
            raise ValueError(f"Missing axiom reports {TARGETS-set(checks)}")
        for name in sorted(TARGETS):
            print(name, checks[name])
        print(f"Passed {len(done)} modules and {len(checks)} distinct axiom reports.", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "verification/Audit.lean"],
                       cwd=ROOT, env=env, check=True)
        if opts.replay:
            env.setdefault("LEAN_NUM_THREADS", "2")
            subprocess.run(["leanchecker", "-v", "DigitChanges", "FourAtom"],
                           cwd=ROOT, env=env, check=True)
            print("Project kernel replay passed.")
if __name__ == "__main__":
    run()
