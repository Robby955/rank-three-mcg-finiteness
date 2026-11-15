# Proof and publication roadmap

The public Lean package proves the sl₃ normalizer obstruction, affine H¹
vanishing, and structure-sheaf H¹ finiteness for finite maps to ℙ¹ and several
classes of proper curves. [Results and source links](lean/normalizer-core/README.md).

These proofs support the proposed finite-image bounds for surface-group
representations. The written genus-five argument has been assembled and
internally reviewed. External specialist review and formalization of its
geometric section bound and representation argument remain outstanding.

## Published proof sources

[PR #9](https://github.com/Robby955/rank-three-mcg-finiteness/pull/9) is merged.
The following counts and hosted checks describe that earlier proof package.
Public commit `79cba419e3ddfd0a5d5c6c736a176402233e8e3d` contains 875 named
theorems, 1,230 audited declarations and 84 examples. Its
[Lean build and axiom audit](https://github.com/Robby955/rank-three-mcg-finiteness/actions/runs/34649596032)
and [repository checks](https://github.com/Robby955/rank-three-mcg-finiteness/actions/runs/34649596055)
passed. The only axioms used are `propext`, `Classical.choice`, and `Quot.sound`.

| Completed result | Scope |
|---|---|
| Normalizer boundary obstruction | Every characteristic-zero field; all nonzero traceless 3×3 matrices |
| Affine H¹ vanishing | Every commutative ring and module; also quasicoherent sheaves |
| H¹ finiteness for finite X → ℙ¹_k | Any field; source need not be integral or reduced |
| Finite-map construction and H¹ finiteness for proper curves | Normal integral curves, smooth integral curves, and integral curves normal away from one specified point |
| Exterior sheaves and determinant sections | Stalk comparison from bundle charts; nonzero section from generic independence |
| Line-section zero scheme and exact sequence | Constructed maps, finite zero scheme on a proper integral curve, and cokernel cohomology comparisons |

The table describes formalized statements, including classical supporting
mathematics. It is not a count of new mathematical results.

## The v0.1.7-candidate addition

The 14 November 2026 candidate adds the scalar zero-divisor cohomology bridge:
for the actual map `H¹(L⁻¹) → H¹(𝒪_X)`, a nonempty zero scheme `D` gives
`dim ker + 1 = dim Γ(D,𝒪_D)`. The empty case and the function-algebra
dimension-one and dimension-two consequences are proved separately.
The fresh local build and axiom audit cover **886 theorems, 1,243 declarations,
and 84 examples**. These are local candidate receipts, not new hosted results.

The bridge derives the kernel bound from the actual sheaf sequence. It does
not yet identify the zero-scheme function-algebra dimension with line-bundle
degree or instantiate all the manuscript's extension and HN data.

## Remaining formalization obligations

### 1. Determinant degree and nonvanishing

The line, its specified nonzero section, its zero scheme, the sheaf exact
sequence and cohomology comparisons have been constructed. What remains is
the passage to Euler characteristic and the established degree of a line
bundle. Structure-sheaf H¹ finiteness for smooth integral proper curves is
already proved. The unrestricted singular-curve extension remains separate
and is not required for the manuscript's smooth-curve applications;
higher-cohomology and degree comparisons still need their formal interfaces.

The intended conclusion is that a nonzero section of a line bundle of
nonpositive degree on a proper integral curve is nowhere vanishing.
[Detailed interfaces](lean/normalizer-core/DEGREE_NONVANISHING_GAP.md).

### 2. The geometric bound h⁰(E/M) ≤ 4

Construct the evaluation subbundle, establish its degree properties, finish
the rank-two estimate, and assemble the boundary argument for the specified
bundle and saturated line. The normalizer dimension obstruction alone does
not supply these geometric inputs.

### 3. The representation theorem

Formalize the written constructions from surface-group representations, the
exhaustive genus-five case reduction, and the fixed-part, Hodge-theoretic,
arithmetic and finiteness arguments. Their presence in the manuscript does
not make them Lean theorems. The general-rank endpoint and conditional
genus-four argument retain their separate proof and review boundaries.

## Status of the proposed bounds

| Statement | Status |
|---|---|
| Landesman–Litt: finite image when r < √(g + 1) | Published |
| General-rank equality endpoint r² = g + 1 | Candidate |
| Rank-three finite image for g ≥ 5 | Candidate |
| Rank-three finite image in genus four | Candidate, conditional on B1–B5 |
| Rank-three finite image in genus three | Open |
| General range g ≥ r² − 4 | Open |

[STATUS.md](STATUS.md) records the manuscript claim boundaries. The available
Lean proofs do not yet establish an improvement of the Landesman–Litt
representation bound.

## Release policy

A Lean release should name its principal theorems, link to the exact source,
and include the pinned dependencies and a successful build and axiom audit.
It should state the remaining mathematical assumptions once, with a link to
the detailed correspondence.

A representation-result announcement requires the complete argument and
independent mathematical review. Until then, the manuscripts remain
candidates and the Lean results are presented individually.

The [August manuscript release](https://github.com/Robby955/rank-three-mcg-finiteness/releases/tag/v0.1.5-candidate)
predates the Lean package. Its original tag and files identify that version;
the public branch contains the subsequent proof sources.
