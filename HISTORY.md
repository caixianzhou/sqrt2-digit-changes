# Version history

## v2 · 23 December 2026

The new title is *A Lean-verified bound for digit changes of quadratic irrationals*. Version 1 overlooked two earlier preprints by Marlon Moenius. [The first](https://doi.org/10.5281/zenodo.25216055) contains related convolution and walk arguments. [The second](https://doi.org/10.5281/zenodo.25284858) implies stronger bounds, including the signed result through the window argument in Section 1.1. The quantitative statements from v1 are retained with this correction to their context.

The paper now gives the deterministic path count used in Lean, studies sharpness in Proposition 6.4, and computes an elimination ideal for matchings in Theorem 8.1. Two new Lean modules verify the sharpness statements and an eight-vertex identity. The full elimination theorem has a written proof. There are 76 project modules. Both an English manuscript and a Chinese translation are supplied.

[Source and verification files for v1](https://github.com/caixianzhou/sqrt2-digit-changes/tree/v1) · [Hexagon v1](https://hexagonmath.org/2612.04144v1) · [Zenodo v1](https://doi.org/10.5281/zenodo.25400039)

## v1

Manuscript dated 18 December 2026. This version includes the English preprint, the Lean 4 project, axiom and replay logs, and the AI disclosure. The tag identifies a manuscript version. The Lake project has its own package version.

The Zenodo v1 record has version DOI `10.5281/zenodo.25400039` and all-versions DOI `10.5281/zenodo.25400038`. The Zenodo record was published after the PDF and source archive were finalized. After publication the uploaded files are immutable, but metadata may be updated.

## Corrections

Each revised manuscript will receive a new tag. Earlier releases will remain accessible. Entries here will identify the affected statements, changes to the proof, and the status of the corresponding Lean checks. Citation corrections and mathematical corrections will be distinguished.
