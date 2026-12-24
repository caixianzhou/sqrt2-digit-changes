# Digit mismatches of algebraic irrationals under polynomial shifts

Enzhe Cai’s research project · Public preprint · Manuscript dated 23 December 2026

[English paper (PDF)](polynomial-shifts.pdf) · [LaTeX source](polynomial-shifts.tex) · [Lean 4 source and verification log](lean-bpp-quantitative.zip) · [Checksums](SHA256SUMS)

For the fractional digits of a real algebraic irrational in base $b$, how closely can a long stretch of digits agree with a shifted copy? Let $U_r(N)$ count the positions $1 \le i \le N$ at which digits $i$ and $i+r$ differ. Theorem 1.1 gives a single threshold for $N$ that works for every integer shift in the indicated range.

$$
\min_{1\le r\le N^\delta}U_r(N)>(\log N)^A,
\qquad A>0,\quad 0<\delta<\frac{\rho}{\rho+\max(A-1,0)}.
$$

Here $\rho$ is the proportion of elements of the Galois group of the minimal polynomial fixing no root. For the decimal digits of $\sqrt{2}$, the choice $A=3$ allows any fixed $0<\delta<1/5$. The endpoint is excluded.

## What to examine

Section 1 explains the comparison with [Bugeaud and Evertse](https://arxiv.org/abs/0709.1560) and [Moenius](https://doi.org/10.5281/zenodo.25284858). Section 3 combines weighted prime selection with a count across disjoint valuation layers to obtain the polynomial shift range. Comments on earlier uniform bounds or on the significance of this range are welcome. The manuscript makes no priority claim.

This paper is separate from the [earlier quadratic preprint](../digit-changes/digit-changes.pdf). The Hexagon record and version identifiers for that paper apply to the earlier work only.

## Verification and AI disclosure

The Lean archive includes the proofs, build instructions, audit and replay log. After extraction, start with `BPP/lean/README.md`. The digit theorem is in `BPP/lean/Growth/Theorems.lean`. The external Diophantine approximation result used for the literature comparison is outside the main proof. Two links in the historical `Legacy.md` refer to an earlier layout. For the current scope and AI disclosure, use the archive's `BPP/lean/README.md` and the final sections of the manuscript.

OpenAI Codex and collaborating AI agents developed the arguments, wrote the manuscript and Lean proofs, and performed internal checks. This preprint has not undergone independent human peer review.
