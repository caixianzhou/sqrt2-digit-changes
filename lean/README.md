# A Lean-verified bound for digit changes of quadratic irrationals (v2)

Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`

Start with [DigitChanges.lean](DigitChanges.lean). Its theorems take just the mathematical hypotheses specified below. The only logical dependencies reported for these statements are `propext`, `Classical.choice` and `Quot.sound`.

## Results

All names in this table are in the namespace `DigitChanges`.

| Paper | Declaration | Hypotheses and conclusion |
| --- | --- | --- |
| Theorem 1.1 | `main_theorem` | For each positive integer u and coefficient bound B, a constant and threshold work for all signed decimal expansions of u√2. |
| Corollary 1.2 | `decimal_corollary` | For each fixed P ≥ 1 the decimal digits of √2 have the stated mismatch lower bound. |
| Section 2 | `signed_general` | The signed estimate holds in every base b ≥ 2, with any positive nonsquare integer under the radical. |
| Theorem 3.1 | `local_jump` | Antiperiodic step functions with the required square discrepancy have at least c K^(3/2) jumps in [1,p). |
| Corollary 7.3 | `quadratic_corollary` | The mismatch bound holds for every real number of minimal polynomial degree two over ℚ, every b ≥ 2 and every P ≥ 1. |

## Algebraic additions

The file [Sharpness](DigitChanges/Sharpness.lean) contains the four declarations in the namespace DigitChanges.Sharpness that prove Proposition 6.4. The theorem scalar_iff characterizes the universal integer multipliers of the fixed monomial. The remaining declarations mod_six, omit_one and two_edges verify the explicit examples. The theorem DigitChanges.Eight.certificate in [Eight](DigitChanges/Eight.lean) provides the second polynomial identity used in Theorem 8.1. The six-vertex identity is FourAtom.certificate.

The general contraction in Theorem 8.1 is not formalized. Its two finite polynomial identities are checked in Lean. The multigrading, graph functional, relabelling and reverse inclusion are written arguments.

## Conventions

The coefficient at index 0 belongs to the series but is excluded from the count. Both counts run over 1 ≤ i ≤ N. The digit comparison uses i+P even when it exceeds N. [Statements.lean](DigitChanges/Statements.lean) proves the conversion from Mathlib's zero-based digits, the fractional expansion identity, the series convention and the real exponents 7/2 and 9/2. The `NeZero b` instance required to form `Real.digits` follows from b ≥ 2.

## Reproduction

With elan and Python 3 available, run these commands in this directory. The first dependency setup can download Lean, Mathlib and the package caches. No manuscript upload is involved.

```sh
lake exe cache get
lake build
lake env lean DigitChanges.lean
lake env python3 verify.py --replay
```

The last command rebuilds every project module from source in a fresh temporary directory. It uses the installed dependency libraries, excludes the project's old object directory, treats warnings as errors and checks the printed axiom lists. It then runs [Audit.lean](verification/Audit.lean) as a separate consumer of the rebuilt library. This checks every project constant, including private and generated declarations, for new axioms and transitive dependencies outside the three-name allowlist. The optional `--replay` step runs Lean's own `leanchecker` on all project modules against their imports. Use `--jobs 1` to reduce concurrent compilation. The package contains no cached object files.

The archived check used the pinned toolchain and a preinstalled matching checkout of Mathlib and its dependencies on macOS arm64. The project consists of 76 proof modules plus a separate audit file. The [verification log](verification/replay-v2.log) records the clean compilation, axiom reports and kernel replay. The checks cover the project's declarations and rely on the imported libraries. They do not establish priority or replace peer review.

## Proof map

| Step | Files and declarations |
| --- | --- |
| Signed expansions and truncations | [Digits](DigitChanges/Digits.lean), [Tails](DigitChanges/Tails.lean), [TailScale](DigitChanges/TailScale.lean). A recursive product estimate controls sums of absolute errors uniformly. |
| Finite fields and exceptional measure | [Modular](DigitChanges/Modular.lean) and [ModularStep](DigitChanges/ModularStep.lean). `modular_steps` uses Frobenius and gives both exceptional sets measure at most N^(1/20). |
| Step functions, precision and representatives | [LocalModel](DigitChanges/LocalModel.lean), [LocalCoarse](DigitChanges/LocalCoarse.lean), [LocalSamples](DigitChanges/LocalSamples.lean). These connect actual functions to the finite interval model and establish the samples needed for induction. |
| Weighted graph | [SelectionScales](DigitChanges/SelectionScales.lean), [SelectionGraph](DigitChanges/SelectionGraph.lean), [Separation](DigitChanges/Separation.lean), [LocalCandidate](DigitChanges/LocalCandidate.lean). |
| Pairing and cancellation | [Split](DigitChanges/Split.lean), [MovingAtoms](DigitChanges/MovingAtoms.lean), [SelectionPairing](DigitChanges/SelectionPairing.lean). The proof bounds every prefix of the formal quotient before recovering two disjoint finite supports. |
| Six vertices and induction | [FourAtom](FourAtom.lean), [Selection](DigitChanges/Selection.lean), [Induction](DigitChanges/Induction.lean), [PrecisionInput](DigitChanges/PrecisionInput.lean). `LocalCount.jump_bound` supplies the local theorem with both geometric inputs discharged. |
| Transfer and path count | [Transfer](DigitChanges/Transfer.lean), [Paths](DigitChanges/Paths.lean), [PathReduction](DigitChanges/PathReduction.lean). Fixing one row at each branch separates the endpoint sets after the first divergent step. |
| Primes for √2 | [PrimeTwo](DigitChanges/PrimeTwo.lean) uses a weighted Chebyshev argument with the character modulo 8. |
| Primes for all nonsquares | [Jacobi](DigitChanges/Jacobi.lean), [Harmonic](DigitChanges/Harmonic.lean), [Twisted](DigitChanges/Twisted.lean) and [PrimeGeneral](DigitChanges/PrimeGeneral.lean) prove the sufficient lower bound using the nonvanishing of the Dirichlet L-function at 1. |
| Final deductions | [Decimal](DigitChanges/Decimal.lean), [Quadratic](DigitChanges/Quadratic.lean) and [General](DigitChanges/General.lean) specialize the unconditional estimates. The root file presents them in manuscript notation. |

Some intermediate lemmas take `HasSamples`, `HasGeometry`, `LocalJumpBound`, `PrimeSupply`, `SparseRows` or `AllSigned` as hypotheses. Their proofs are supplied by downstream modules. None is an assumption of the main theorem or either corollary.

The formalization proves the results by a variant of the printed argument. It requires a lower bound for the number of usable primes, without formalizing the prime number theorem in arithmetic progressions. The auxiliary numerical constants and some cutoffs differ. The formal verification section of the article explains these choices.

## Supplementary checks

[The v2 log](verification/replay-v2.log) contains the build, axiom audit and kernel replay. All other Lean build logs in this directory are historical v1 records. The [separate cycle calculation](verification/cycle_test.py) uses the Python standard library and checks only the finite examples in its [output](verification/cycle-test.log).
