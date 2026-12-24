# A Lean-verified bound for digit changes of quadratic irrationals

**Enzhe Cai** · Independent Researcher · Preprint v2 · 23 December 2026

[English PDF](preprints/digit-changes/digit-changes.pdf) · [中文 PDF](preprints/digit-changes/digit-changes-zh.pdf) · [LaTeX sources](preprints/digit-changes) · [Lean statements](lean/DigitChanges.lean) · [Reproduce](lean/README.md) · [Cite](preprints/digit-changes/citation.bib)

**Related preprint** · [Digit mismatches of algebraic irrationals under polynomial shifts](preprints/polynomial-shifts) · [English PDF](preprints/polynomial-shifts/polynomial-shifts.pdf)

**Correction to v1.** Two earlier preprints by Marlon Moenius were missing from the first version. [The first](https://doi.org/10.5281/zenodo.25216055) develops related convolution and path-counting arguments. [The second](https://doi.org/10.5281/zenodo.25284858) gives a stronger digit bound, including the signed estimate via Section 1.1. This paper presents a direct proof in the quadratic case and verifies the bound in Lean 4.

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
| Theorem 1.1 · Signed decimal expansions | [`main_theorem`](lean/DigitChanges.lean) |
| Corollary 1.2 · Decimal digits of √2 | [`decimal_corollary`](lean/DigitChanges.lean) |
| Section 2 · General signed expansions | [`signed_general`](lean/DigitChanges.lean) |
| Theorem 3.1 · Local jump estimate | [`local_jump`](lean/DigitChanges.lean) |
| Corollary 7.3 · Quadratic irrationals | [`quadratic_corollary`](lean/DigitChanges.lean) |

## Algebraic results and verification

Proposition 6.4 establishes sharpness for a specified six-vertex identity. Section 8 computes the integral elimination ideal on the weights of a matching. The files [FourAtom](lean/FourAtom.lean), [Sharpness](lean/DigitChanges/Sharpness.lean) and [Eight](lean/DigitChanges/Eight.lean) verify the two identities and the sharpness examples. **Theorem 8.1 as a whole has a written proof only.** A [finite check](lean/verification/cycle_test.py) illustrates the cycle calculation for four, six and eight vertices.

The local audit with Lean 4.35.0 and [pinned Mathlib](lean/lake-manifest.json) checked all 76 project modules, 1,614 constants and 1,229 theorem declarations. Kernel replay passed. The logical dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. See the [log](lean/verification/replay-v2.log), [audit code](lean/verification/Audit.lean) and [proof map](lean/README.md#proof-map).

With elan and Python 3 installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake env python3 verify.py --replay
```

The [manual workflow](.github/workflows/verify.yml) can run the checks on GitHub Actions. The included log is from a local run.

## Authorship and versions

The author chose the problem and directed the investigation. AI agents contributed substantially to the proofs, formalization, literature search, writing and translation. See the [AI disclosure](AI-Use.txt). This independent preprint has not undergone journal peer review. Corrections and independent verification are welcome.

[Version history](HISTORY.md) · [Hexagon record](https://hexagonmath.org/2612.04144) · [GitHub v1](https://github.com/caixianzhou/sqrt2-digit-changes/releases/tag/v1) · [Zenodo v1 DOI](https://doi.org/10.5281/zenodo.25400039) · [All-versions DOI](https://doi.org/10.5281/zenodo.25400038)
