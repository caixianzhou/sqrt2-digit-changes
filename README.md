# Digit changes in the decimal expansion of √2 via modular convolution

**Enzhe Cai** · Independent Researcher · Preprint v1 · 18 December 2026

[Read the paper](preprints/digit-changes/digit-changes.pdf) · [Inspect the theorem statements](lean/DigitChanges.lean) · [Reproduce the checks](lean/README.md) · [Cite the preprint](preprints/digit-changes/citation.bib) · [Zenodo record](https://doi.org/10.5281/zenodo.25400039)

Archived on Zenodo: version DOI [`10.5281/zenodo.25400039`](https://doi.org/10.5281/zenodo.25400039) (this version), all-versions DOI `10.5281/zenodo.25400038`.

How often do consecutive digits of √2 change? For example, the digits in a run of nines are all nonzero, but no adjacent pair inside the run changes. This paper counts changes directly. It also compares digits separated by any fixed positive gap.

## Result

Let $a_i$ denote the $i$th digit after the decimal point of $\sqrt 2$. For each fixed integer $P \ge 1$, there exist $c_P>0$ and $N_P$ such that for all $N\ge N_P$,

$$
\#\{1\le i\le N : a_i\ne a_{i+P}\}
\;\ge\; c_P\,\frac{(\log N)^{7/2}}{(\log\log N)^{9/2}}.
$$

For $P=1$ this gives a lower bound for the number of changes among the first $N$ adjacent pairs. The bound extends to real quadratic irrationals in every fixed integer base $b\ge 2$. It leaves open whether every finite digit string occurs in √2.

## What to check

The signed expansion theorem gives one constant and one threshold that work uniformly over all expansions with a given coefficient bound. Shifting the decimal point and subtracting converts a digit mismatch into a nonzero signed coefficient.

| Paper | Lean declaration in `DigitChanges` |
| --- | --- |
| Theorem 1.1 · Signed decimal expansions | [`main_theorem`](lean/DigitChanges.lean#L22) |
| Corollary 1.2 · Decimal digits of √2 | [`decimal_corollary`](lean/DigitChanges.lean#L31) |
| Section 2 · General signed expansions | [`signed_general`](lean/DigitChanges.lean#L38) |
| Theorem 3.1 · Local jump estimate | [`local_jump`](lean/DigitChanges.lean#L18) |
| Corollary 7.3 · Quadratic irrationals | [`quadratic_corollary`](lean/DigitChanges.lean#L47) |

The formal proof uses different arguments for the supply of primes, the splitting of moving sums and the final path count. The last section of the paper and the [proof map](lean/README.md#proof-map) explain these differences.

## Verification

The local build used Lean 4.35.0 and the [pinned Mathlib revision](lean/lake-manifest.json). All 74 project modules compiled and passed kernel replay. The audit found only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`.

[Build log](lean/verification/build.log) · [Axiom reports](lean/verification/axioms.log) · [Audit code](lean/verification/Audit.lean) · [Audit result](lean/verification/audit.log) · [Kernel replay](lean/verification/replay.log)

With elan and Python 3 installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake env python3 verify.py --replay
```

The [manual workflow](.github/workflows/verify.yml) runs the same project checks on GitHub Actions. The logs in this release come from a local run. Formal verification covers the mathematical statements encoded in Lean. The preprint has not undergone journal peer review. Priority and coverage of the literature remain open to scrutiny.

## Authorship, citation and corrections

The author chose the problem and directed the investigation. AI agents contributed substantially to mathematical arguments, formal proofs, literature searches and drafting. See the [full AI disclosure](AI-Use.txt). This is an independent research project.

Please cite the version you used. [BibTeX](preprints/digit-changes/citation.bib) and [CITATION.cff](CITATION.cff) identify this version. The [version history](HISTORY.md) records revisions. For a correction, open an issue with the version, page or Lean declaration, and the precise objection or reproduction steps. References to earlier work on the same bound are especially welcome.
