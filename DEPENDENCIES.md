# Published dependency ledger

Published inputs are kept separate from the new candidate deductions.

## Core Landesman--Litt inputs

### Canonical representations of surface groups

Aaron Landesman and Daniel Litt, *Annals of Mathematics* 199 (2024),
823--897. [Published version](https://annals.math.princeton.edu/2024/199-2/p06)
and [arXiv:2205.15352v4](https://arxiv.org/abs/2205.15352v4).

| Source item | Use in the manuscript |
|---|---|
| Theorem 1.2.1 | Published finite-image range `r < √(g + 1)` |
| Lemma 2.2.3 and the proof of Lemma 2.2.2 | Finite-cover projective globalization from exact linear intertwiners, unique up to scalars |
| Lemmas 2.1.4--2.1.5 and Lemma 2.4.1 | Finite-index base image, normality of the fibre group, and total-space unitarity |
| Proposition 2.3.4 and Corollary 2.3.5 | Linear globalization after dominant etale base change |
| Theorem 4.2.1, Proposition 4.2.2, and Lemma 6.1.1 | Fixed-part Hodge structure, coefficient case split, and multiplication-rank estimate |
| Theorem 4.1.1 and Theorem 5.1.6 | Logarithmic de Rham description of the Hodge filtration and multiplication map |
| Proposition 8.2.1; Lemmas 8.3.3--8.3.4; Proposition 8.4.1; Lemmas 8.5.1--8.5.2 | Rigidity, integrality, unitary finite image, and formal constancy |
| Lemma 2.4.2 and Proposition 3.2.1 | Fibral-unitary decomposition over an Artin base and constant-determinant deformation theory |
| Theorem 4.3.1, Lemma 4.3.2, and Theorem 7.2.1 | PVHS deformation and lower bounds for nonzero cohomology subrepresentations |
| Lemma 8.6.1 and Section 8.7 | Characteristic extensions and socle induction |

### Geometric local systems on very general curves and isomonodromy

Aaron Landesman and Daniel Litt, *Journal of the American Mathematical
Society* 37 (2024), 683--729.
[Published version](https://doi.org/10.1090/jams/1038) and
[arXiv:2202.00039v3](https://arxiv.org/abs/2202.00039v3).

| Source item | Use in the manuscript |
|---|---|
| Lemma 6.2.3 | Clifford/HN inequality and equality chain |
| Proposition 6.3.6 | High-HN quotient and section-deficit bound |
| Theorem 1.2.13 | Unitarity for the stated isomonodromic PVHS range |

## Other published inputs

| Source | Use in the manuscript |
|---|---|
| Brambila-Paz, Grzegorczyk, and Newstead, *Geography of Brill--Noether loci for small slopes*, J. Algebraic Geom. 6 (1997), 645--669; [arXiv](https://arxiv.org/abs/alg-geom/9511003) | Small-slope Brill--Noether bounds |
| Earle and Kra, *On sections of some holomorphic families of closed Riemann surfaces*, Acta Math. 137 (1976), 49--79 | Classification of sections of universal-curve families |
| Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math. 163 (1970), II, Theorems 5.9 and 7.9 | Regular Riemann--Hilbert and regularity of the algebraic Gauss--Manin connection; algebraization of the full-base fixed-part line |
| Chen and Salter, *The Birman exact sequence does not virtually split*, Math. Res. Lett. 28 (2021), 383--413; [arXiv](https://arxiv.org/abs/1804.11235) | Background on unpointed universal curves; the present pointed zero-weight proof does not invoke descent or this exclusion |

## New interfaces

| Interface | Status in this repository |
|---|---|
| Stable endpoint `d ≥ g − s + 1`, `d ≥ 2` | `PROVED CONDITIONAL ON` the cited HN/equality chain |
| General-rank square endpoint `g ≥ r² − 1` | `CANDIDATE`; complete standalone note, not established literature |
| Rank-three genus-four extension `g = 4` | `CANDIDATE`; separate manuscript conditional on its explicitly enumerated interface package B1--B5, with no independent specialist acceptance |
| Normalizer boundary-cocycle obstruction | `PROVED` as a Cech and `sl₃` normalizer calculation; its applications additionally use `H⁰(C, E) = 0` to make the full extension boundary injective |
| Finite-projective anchors and repeated adjoint constituents | `CANDIDATE`; elementary line/plane invariant analysis and finite total projective image supply global constituents after a finite cover |
| Pointed zero-weight genus-five `q = 9,10` elimination | `CANDIDATE`; logarithmic Hodge sections, trace pairing, and the boundary-cocycle route are used without closed descent |
| Periodic-chain determinant theorem | `PROVED` as a local algebra statement |
| Algebraic fixed-part line on every connected finite cover | `PROVED CONDITIONAL ON` the cited Landesman--Litt Hodge inputs and Deligne's regular Riemann--Hilbert and Gauss--Manin theorems |
| Global canonical-Deligne determinant use | `PROVED` by the periodic-chain calculation together with the intrinsic generic determinant character, whose DVR extensions have zeros but no poles and therefore glue; retained as an independent reconstruction rather than a main-proof dependency |
| Weighted degree-one line on the full pointed base | `CANDIDATE`; saturation, semicontinuity, and base change precede the Earle--Kra marked-section theorem and the first-jet argument |
| Rank-three formal propagation | `PROVED CONDITIONAL ON` the specialized fixed-part and Artin substitutions, constant determinant, and the single characteristic-socle extension in the cited pipeline |

No published source listed here states the new rank-three `g ≥ 5` conclusion,
the genus-four extension, or the equality extension `r² = g + 1`.

The exact role of the published strict-rank hypothesis in Sections 8.2--8.7 is
tracked in [PIPELINE_AUDIT.md](PIPELINE_AUDIT.md).
The load-bearing interfaces and the independent determinant reconstruction
are recorded in [LOAD_BEARING_AUDIT.md](LOAD_BEARING_AUDIT.md).
