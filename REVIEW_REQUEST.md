# Focused review request

## Status

This file requests review of the genus-at-least-five `CANDIDATE` manuscript.
It is not an established theorem and makes no genus-three or genus-four claim.
A separate conditional genus-four candidate is listed in the repository
README.

## Claim under review

For `g ≥ 5` and `n ≥ 0`, the manuscript argues that a representation

> `ρ: π₁(Σ_{g,n}) → GL₃(ℂ)`

with finite mapping-class-group orbit up to conjugacy has finite image.
Landesman--Litt prove the corresponding statement when
`r < √(g + 1)`, which covers rank three directly for `g ≥ 9`.

## Highest-value checks

A focused review of the following interfaces would be especially useful:

1. **Normalizer boundary-cocycle obstruction:** Section 6. Does the Cech
   identity for global quotient-normalizer sections force
   `[x, y] = λ(x)y − λ(y)x` when the full extension boundary is
   injective? Does the displayed `sl₃` normalizer calculation
   then exclude every generically rank-three space of global sections? In
   these genus-five applications, does `H⁰(C, E) = 0` give exactly the required
   injectivity of `H⁰(C, E/M) → H¹(C, M)`?
2. **Degree-two extension naturality:** Section 11. In the
   `(S, q) = (2, 10)` branch, does the displayed morphism of extensions give
   `s_* e A = 0` with zero on the kernel line? Does the degree-two divisor
   sequence make `ker s_*` one-dimensional, leaving a generically rank-four
   trivial subbundle in the quotient normalizer?
3. **Actual coefficients and HN reductions:** Sections 3, 7--9, and 12. Are
   finite-projective anchors covered, including repeated constituent copies
   after a finite base cover? Do the actual evaluation-kernel construction
   and generation prove an exhaustive branch list? Does the final high-HN
   branch produce three actual normalizer sections under the stated
   rank-two section bound?
4. **Pointed fixed part and full finite cover:** Sections 4, 10, and 11. Do
   the zero-weight `q = 9,10` arguments work directly with the pointed
   logarithmic section? Does the real fixed part and regular algebraic
   Gauss--Manin connection produce an algebraic Hodge line over the full
   finite cover? Do saturation, semicontinuity, and base change give a
   degree-one section before applying the marked-section theorem? Does the
   weighted first-jet calculation account for variation of the line and
   coincident marked points?
5. **Formal propagation:** Section 14. Does finite-cover adjoint vanishing
   pass correctly to the dominant-etale Artin base for irreducible, reducible
   nonscalar, and scalar residual systems, with constant determinant imposed
   on the formal family? Does the final single extension by the canonical
   socle follow from the actual cohomology subrepresentation, and do the
   cited downstream arguments use no additional strict-rank hypothesis?

The periodic-chain no-pole determinant argument in Section 13 is available
for separate review. Its conditional four-section consequence is not used
in the main three-section high-HN proof.

The finite branch review should also use the explicit parabolic-stability
bookkeeping in Section 2 when checking the genus-six and genus-five HN tables.

The source-level audit is recorded in
[LOAD_BEARING_AUDIT.md](LOAD_BEARING_AUDIT.md), and the downstream source map
is in [PIPELINE_AUDIT.md](PIPELINE_AUDIT.md). These are navigation aids, not
independent referee reports.

## Finite checks

Run:

```sh
make verify-math
```

This checks the no-high-HN arithmetic and historical relaxed high-HN
supersets, together with the historical `q = 9` spectral algebra and `q = 10`
local jet diagnostic. It does not verify the current actual-kernel
generation, strict high-HN pruning, or revised piecewise section bounds.
The spectral and jet checks are non-load-bearing. Passing scripts also do
not certify extension naturality, Hodge theory, parabolic geometry,
saturation, moduli descent, or mapping-class-group propagation.

## Most useful response

Corrections, missing hypotheses, or pointers to relevant literature would be
very helpful.
