# Normalizer obstructions and curve cohomology in Lean

Lean 4 proofs of a dimension obstruction for line normalizers in $\mathfrak{sl}_3$, and
algebraic geometry used in its proposed application to surface-group
representations. The package contains 1482 named theorems and lemmas and 84 examples.

## Genus-eight section estimate

For a parabolically stable degree-zero bundle of rank at least two, the rank of the bundle plus the rank of contraction by a prescribed nonzero logarithmic section exceeds the genus. The theorem takes canonical generation and Serre pairings for vector bundles as inputs. At equality in the semistable estimate it gives a proper subbundle of the same parabolic slope. [Strict section estimate and equality case](Normalizer/SquareEndpointStableSection.lean#L43)

To build this part of the package, run `lake build Normalizer.SquareEndpointStableSection`. The finite-image theorem for rank-three representations in genus eight remains a manuscript argument.

## Normalizer obstruction

Over a characteristic-zero field $F$, let $m\ne0$ lie in $\mathfrak{sl}_3(F)$,
let $N(m)$ normalize $Fm$, and let $\lambda$ be the character defined by
$[x,m]=\lambda(x)m$. Every subspace $U\subseteq N(m)/Fm$ satisfying

$$
[x,y]=\lambda(x)y-\lambda(y)x \qquad \text{for all }x,y\in U
$$

has $\dim_F U\le2$. The proof classifies all nonzero traceless
$3\times3$ matrices and includes the semisimple and minimal-nilpotent normalizer
calculations. The linear representatives used in the proof are constructed.

Start with
[`slThree_quotient_boundary_finrank`](Normalizer/ActualNormalizerQuotient.lean#L91).
[Boundary.lean](Normalizer/Boundary.lean) proves the cocycle identity that
produces the bracket law when the boundary map is injective.
[Flagship.lean](Normalizer/Flagship.lean) gives the explicit quotient obstructions,
and [Examples.lean](Normalizer/Examples.lean) contains the matrix checks.

## Cohomology and curve maps

Throughout this table $k$ is a field. Cohomology uses mathlib's Ext construction
for abelian sheaves; its $k$-action comes from the scheme's structure morphism.

| Result | Hypotheses | Declaration |
|---|---|---|
| $H^1(\mathrm{Spec}(R),\widetilde{M})=0$ | Any commutative ring $R$ and $R$-module $M$ | [`tilde_H1_subsingleton`](Normalizer/AffineH1Vanishing.lean#L43) |
| $H^1(\mathrm{Spec}(R),F)=0$ | $F$ a quasicoherent module sheaf | [`quasicoherent_Spec_H1_subsingleton`](Normalizer/AffineH1Vanishing.lean#L59) |
| $H^1(X,\mathcal{O}_X)$ finite-dimensional over $k$ | A finite morphism $X\to\mathbb{P}^1_k$ | [`finiteMap_projectiveLine_unit_H1_finite`](Normalizer/FiniteMapH1.lean#L115) |
| A finite map $X\to\mathbb{P}^1_k$ exists | $X$ proper, integral, normal, of dimension at most one | [`properNormalCurve_exists_finite_projectiveLine`](Normalizer/CurveMapExistence.lean#L206) |
| A finite map exists, giving finite-dimensional $H^1(X,\mathcal{O}_X)$ | $X$ proper and integral of dimension at most one, normal away from one specified point | [`properCurve_exists_finite_projectiveLine_of_normalAwayPoint`](Normalizer/CurveMapSingular.lean#L64) |

The finite-map theorem allows nonreduced and nonintegral sources. The curve
existence theorems construct the map; they do not require a rational function
or a finite map as input. The smooth-curve case follows by deriving normality.
[Proof order and hypotheses](COHOMOLOGY_REVIEW.md).

## Bundles, determinants and zero schemes

The supporting constructions include:

- Local freeness of a finitely presented module sheaf with free stalks:
  [`sheaf_isLocallyFree_of_free_stalks`](Normalizer/LocallyFreeAssembly.lean#L60).
- The stalk comparison for a top exterior sheaf, preserving wedges of germs:
  [`schemeExteriorStalkEquivOfChart`](Normalizer/ExteriorStalkComparison.lean#L231).
- A nonzero determinant section from generic independence of the specified
  sections: [`schemeExteriorGlobalSection_ne_zero`](Normalizer/DeterminantGenericNonzero.lean#L33).
- The zero scheme $D$ of a nonzero line-bundle section $s$, and the short exact
  sequence $`0\to\mathcal{O}_X\to L\to i_*(L\vert_D)\to0`$:
  [`properScheme_exists_sectionLine_shortExact`](Normalizer/SectionLineExact.lean#L282).

The zero scheme is finite on a proper integral curve. The package proves
its section-dimension comparisons, the associated cohomology sequence, and
vanishing of positive-degree cohomology of the section cokernel.
[Construction details](DEGREE_NONVANISHING_GAP.md) ·
[Complete declaration correspondence](CORRESPONDENCE.md).

## Scalar-divisor cohomology

For a nonzero section of a line bundle $L$ on a proper integral curve over
an algebraically closed field, let $D$ be its actual zero scheme. The scalar
sequence $0\to L^\vee\to\mathcal O_X\to i_*\mathcal O_D\to0$ gives

$$
\dim\ker\bigl(H^1(L^\vee)\to H^1(\mathcal O_X)\bigr)+1
=\dim\Gamma(D,\mathcal O_D)
$$

when $D$ is nonempty. Function dimension one gives injectivity; dimension
two gives kernel dimension one, including nonreduced zero schemes. Empty
$D$ gives injectivity separately. These statements use the specified
dual-evaluation map and do not assume finiteness of either entire $H^1$
space. The degree-to-length identification and the application to the
normalizer extension remain separate.
[`properCurve_sectionScalarH1_kernel_finrank`](Normalizer/ScalarDivisorCohomology.lean#L221).

## Remaining application

The determinant degree/nonvanishing implication, the actual normalizer
extension and its naturality square, and the complete geometric section
bounds remain unformalized. The unrestricted singular-curve case
still requires a construction yielding $H^1$ finiteness. Higher curve vanishing
and the Euler-characteristic comparison with line-bundle degree are also
unfinished.

The proposed rank-three finite-image theorem and general-rank square endpoint
remain candidates. Their representation-derived geometric inputs, branch
coverage and final finiteness arguments are separate obligations.
[Project roadmap](../../PUBLICATION_ROADMAP.md).

## Reproduce the build

Install [elan](https://github.com/leanprover/elan#installation), Git and Python
3.10 or later. From this directory:

```sh
lake exe cache get
python3 scripts/verify.py
python3 scripts/check_correspondence.py
```

The package pins Lean `4.34.0-rc2` and mathlib commit
`7974e751bece493b6ff508039423ca9fa2452fa8`. The verifier builds the library
and examples, generates `AxiomAudit.lean`, and checks every named declaration.
All 1,243 declarations pass; the only axioms used are `propext`,
`Classical.choice`, and `Quot.sound`. There are no proof placeholders or
custom axioms. [The preceding public build](https://github.com/Robby955/rank-three-mcg-finiteness/actions/runs/34732143411)
covers the September snapshot. Local verification of this update is recorded
below; hosted verification of the new source remains pending.

Build logs, axiom output and source hashes are written to `receipts/`.
Check the distribution with `sha256sum -c SHA256SUMS` on Linux or
`shasum -a 256 -c SHA256SUMS` on macOS.
[Verification record](VERIFICATION.md).

## Attribution and license

The candidate application builds on Aaron Landesman and Daniel Litt's work
on surface-group representations. Classical support lemmas and manuscript
claims are identified separately in [CORRESPONDENCE.md](CORRESPONDENCE.md).

Licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution
and dependency licenses.
