import DigitChanges
import Lean.Util.CollectAxioms

/-!
A separate consumer of the compiled project, outside its import graph.
Check all project constants, including auxiliary and private declarations.
-/
open Lean in
run_elab do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    if (`DigitChanges).isPrefixOf m.module || m.module == `FourAtom then
      modules := modules + 1
      for n in data.constNames do
        decls := decls + 1
        let some ci := env.find? n | throwError "Missing constant {n}"
        match ci with
        | .axiomInfo _ => throwError "Axiom declaration {n}"
        | .thmInfo _ => proofs := proofs + 1
        | _ => pure ()
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {n}"
  unless modules == 74 && proofs > 0 do
    throwError "Incomplete verification. Found {modules} project modules"
  logInfo m!"Checked {modules} modules, {decls} constants, {proofs} theorem declarations."
  logInfo "No new axioms. Transitive dependencies confined to propext, Classical.choice, Quot.sound."
