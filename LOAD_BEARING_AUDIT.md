# Supplementary notes on proof interfaces

Snapshot: 14 November 2026, v0.1.7-candidate.

## Scope

This note expands the following interfaces that merit specialist scrutiny:

1. the normalizer boundary cocycle directly excludes a generically
   rank-three trivial subbundle once the full extension boundary is injective;
2. the fixed-part argument produces a global rank-zero Hodge line on every
   connected finite-etale cover where the coefficient is defined;
3. actual adjoint constituents cover finite as well as infinite projective
   images, including repeated copies after a finite base cover;
4. finite-cover adjoint vanishing propagates to the dominant-etale Artin base
   after treating irreducible, reducible nonscalar, and scalar residual types
   separately.

The coparabolic convention remains part of the HN input. The canonical
adjoint Deligne lattice and no-pole determinant character are included as a
separate reconstruction rather than a dependency of the main elimination.
The old `q = 9` spectral route is not part of the current manuscript.
These notes record the proposed
deductions and their exact published inputs; they do not constitute
independent referee acceptance. The genus-at-least-five theorem remains
`CANDIDATE`.

Primary sources checked:

- Landesman--Litt, [*Canonical representations of surface
  groups*](https://annals.math.princeton.edu/2024/199-2/p06), especially
  Proposition 4.2.2, Theorems 4.1.1, 4.2.1, and 5.1.6, Lemma 6.1.1, Theorem 1.7.1,
  and Sections 8.2--8.7;
- Landesman--Litt, [*Geometric local systems on very general curves and
  isomonodromy*](https://doi.org/10.1090/jams/1038)
  ([arXiv:2202.00039v3](https://arxiv.org/abs/2202.00039v3)), especially the
  definitions of parabolic duality and coparabolic bundles and Proposition
  6.3.6;
- Deligne, *Équations différentielles à points singuliers réguliers*,
  II, Theorems 5.9 and 7.9, for regular Riemann--Hilbert and Gauss--Manin
  regularity;
- Earle--Kra, *On sections of some holomorphic families of closed Riemann
  surfaces*, for the marked sections of the full pointed Teichmüller family.

## 1. Normalizer boundary cocycle

Let `M ⊂ E` be a saturated line in a Lie bundle with generic fibre
`sl₃`, put `G = E/M`, and let

```text
K = N_E(M)/M = ker(G → G ⊗ M⁻¹).
```

For global sections `x, y ∈ H⁰(C,K)`, choose local normalizer lifts
`X_i, Y_i`. Their differences `a_ij = X_j − X_i` and
`b_ij = Y_j − Y_i` are `M`-valued Čech cocycles representing the boundary
classes `∂x` and `∂y`. The normalizer action on `M` gives a grading
character `λ: K → 𝒪_C`. Projectivity makes `λ(x)` and `λ(y)` constant,
and direct expansion gives

```text
∂[x,y] = λ(x)∂y − λ(y)∂x.
```

If the full boundary `H⁰(C,G) → H¹(C,M)` is injective, this becomes

```text
[x,y] = λ(x)y − λ(y)x.
```

The generic quotient normalizer of a nonzero element of
`sl₃` has dimension `1`, `2`, `3`, or `4`. A generically
three-dimensional space of global sections therefore leaves only the
semisimple `(2,1)` and minimal-nilpotent cases. In the semisimple case the
quotient normalizer is `sl₂` and `λ = 0`, while the displayed law would make
it abelian. In the minimal-nilpotent case, with `m = E₁₂`,
the quotient normalizer has basis

```text
D = diag(1/2,−1/2,0),    H = diag(1/2,1/2,−1),
P = E₁₃,              Q = E₃₂.
```

Here `λ(D) = 1`, the other three basis vectors lie in `ker λ`, and
`[D,P] = P/2`, `[D,Q] = Q/2`, `[H,P] = 3P/2`, and
`[H,Q] = −3Q/2`. If the three-space lies in `ker λ`, the law incorrectly
makes `⟨H,P,Q⟩` abelian. Otherwise its two-dimensional intersection with
`ker λ` must be `⟨P,Q⟩`; writing its grading-one element as
`D + cH + aP + bQ` would require both eigenvalues `(1 + 3c)/2` and
`(1 − 3c)/2` to equal one, which is impossible.

The two application hypotheses are explicit. The trivial subbundle must have
generic rank at least three; three abstract sections are not enough. The
boundary must be the full boundary for `0 → M → E → G → 0`; injectivity
only on the original universal-extension subspace is not enough. In the
pointed zero-weight `q = 9` branch, stability gives `H⁰(C,E) = 0`. In the punctured high-HN
branch, parabolic stability gives the same vanishing. Thus the full boundary
is injective in both cases, and their displayed trivial subbundles of ranks at
least three give the contradiction directly.

Internal review found the Cech identity, the two normalizer calculations,
and both application hypotheses consistent. The final high-HN argument uses
the sufficient rank-two section bound of two to produce three actual
normalizer sections; it does not require the former four-section premise.
No no-pole determinant or spectral projector is used in these eliminations.

### Degree-two application in `(S, q) = (2, 10)`

The earlier localization of the unique effective degree-two divisor at the
marked point was unjustified and is no longer used. Let `W` have dimension
six, let `P` be its inverse image in `E`, and let `M` have degree `-2`.
Parabolic stability gives `H0(E) = 0`, so the extension boundary

```text
e: W -> H1(M)
```

is injective. Riemann--Roch makes both spaces six-dimensional, hence `e` is
an isomorphism. If `s` spans the unique section of the effective degree-two
line `L`, the quotient bracket has kernel `W0` of dimension at least five and
the remaining block is `sA` for a constant map `A: W0 -> W`.

For the inverse image `P0` of `W0`, bracket with `M` gives a morphism from
the extension `0 -> M -> P0 -> W0 -> 0` to the twist
`0 -> O -> P tensor L -> W tensor L -> 0`. The kernel map is zero because
`[M,M] = 0`, while the quotient map is `sA`. Naturality of extension classes
therefore gives

```text
s_* e A = 0.
```

The divisor sequence `0 -> M -> O -> O_Z -> 0`, with `length(Z) = 2`, makes
the kernel of `s_*: H1(M) -> H1(O)` one-dimensional. Thus `rank(A) <= 1`
and at least four independent constant sections lie in `N_E(M)/M`. The full
boundary is injective because `H0(E) = 0`, so the normalizer obstruction
above eliminates the branch with one dimension to spare.

This replacement uses neither `L = O(2p)` nor the former local
jet matrices. The finite jet checker is retained only as a local diagnostic.

The Lean scalar-divisor bridge now proves the actual cohomology kernel
formula from `0 -> L⁻¹ -> O -> O_Z -> 0`. Its dimension-two consequence
is the kernel bound above once the geometric length is supplied. Identifying
that length with the degree of `L`, and instantiating the complete sheaf
extension argument, are not yet formalized.

## 2. Fixed part and the full-cover Hodge line

The pointwise rank-zero calculation and the global weighted construction
serve different purposes. Lemma 6.1.1 supplies a logarithmic rank-zero
Hodge vector on a general pointed fibre. The zero-weight `q = 9,10`
arguments use that vector directly, with the actual adjoint bracket and
trace pairing. A nonhyperelliptic fibre is chosen before analyzing these
branches. No residue vanishing or descent to unpointed moduli is required.

The weighted branches need a line over the full base. For a nonzero fixed
part of `R¹π_*^∘𝕌`, apply the fixed-part theorem to the real variation
associated to `𝕌 ⊕ conjugate(𝕌)`. Its fixed mixed Hodge structure has
types `(1,0)`, `(0,1)`, and `(1,1)`. Conjugacy and strictness give a
nonzero `F¹` vector, and one of its two projections is nonzero. After
choosing that coefficient, it gives a horizontal section in `F¹` on the
whole base, nonzero at every point.

The base need not be proper. Algebraicity therefore comes from regular
Gauss--Manin and the full faithfulness of regular Riemann--Hilbert
(Deligne II, Theorems 7.9 and 5.9), not from GAGA on the base. The Hodge
filtration is algebraic, so the horizontal algebraic section factors through
`F¹`. Logarithmic degeneration and `H⁰(𝓔_b)=0` identify

```text
F¹ = π_*(𝓔 ⊗ ω_π(D)).
```

Adjunction gives an algebraic map `ω_π(D)⁻¹ -> 𝓔` on the full compact
family. Theorem 5.1.6 and the etale classifying map turn horizontality into
zero multiplication on each fibre. Global coefficient unitarity follows
from the actual constituent decomposition, finite determinant, and
irreducible unitary fibre restriction; for finite total image it is immediate.
These hypotheses persist under every further connected finite-etale cover.

On the regular total space, take the double dual of the saturated rank-one
image. This is an invertible sheaf `𝓜` injecting into `𝓔`. Its difference
from the saturated image is supported in codimension at least two and misses
the generic curve, so the fibre degree is constant. For the weighted
application the line `𝓙 = det(𝓔) ⊗ 𝓜⁻¹` is generically effective of
degree one. Upper semicontinuity gives effectivity on every fibre; on a
positive-genus curve its space of sections has dimension one. Cohomology and
base change then give an evaluation divisor finite flat of degree one over
the full base, hence a section. This construction precedes restriction to
the open HN branch locus.

Pullback to the full pointed Teichmüller family permits the Earle--Kra
classification: the section is a marked section `r`. In the weighted
branches this gives the required fibrewise divisor identity, including
`L = O(2p+r)`. The simultaneous good locus includes `r=p`. The subsequent
first-jet argument accounts for variation of the line rather than freezing
its representative. The existence of a pointed section alone is never
treated as a contradiction.

Dependency boundary: this construction uses the stated regular algebraic
Hodge and full-base hypotheses. It replaces the former dense point-pushing
descent argument and applies to actual irreducible adjoints with finite as
well as infinite projective image.

### Actual coefficient coverage, including finite anchors

Infinite projective image gives the closure types listed in Section 3:
the dense rank-eight adjoint, the orthogonal `5+3` decomposition, or
the two monomial alternatives. Finite projective image needs a separate
argument because it can occur as a unitary anchor in formal propagation.

An invariant line in `sl(V)` is spanned by an invertible character
intertwiner. Its character has order three, giving three permuted eigenlines.
An invariant plane either brackets to an invariant line or generates,
together with the identity, a commutative algebra. Its nilpotent radical
annihilates a nonzero invariant subspace, hence all of irreducible `V`.
The algebra is therefore `C³`, again giving three permuted lines. Thus a
nonmonomial adjoint has constituent dimensions `8`, `5+3`, or `4+4`.

For finite fibre projective image `H`, its projective centralizer has zero
Lie algebra by Schur's lemma and is finite; its normalizer is finite because
the quotient embeds in `Aut(H)`. The total projective image lies in that
normalizer. A chosen constituent decomposition has a finite orbit, and its
stabilizer contains the fibre image. A finite base cover therefore fixes
each chosen summand, even two isomorphic rank-four copies. The same argument
fixes a chosen monomial line system and its diagonal/off-diagonal split.

The geometric rank-eight arguments require an actual irreducible adjoint,
not projective density: its stable canonical bundle, bracket, trace pairing,
and puncture weights are available in both cases. Rank eight is covered by
the published strict range for `g ≥ 9`, the endpoint for `g=8`, and the
geometric arguments for `g=5,6,7`. The irreducible monomial rank-six case uses
the published range for `g ≥ 7`, the endpoint for `g=6`, and the first
super-endpoint at `g=5`. Rank five uses the endpoint at genus five; smaller
constituents are in the published range. Repeated copies do not introduce
uncontrolled base multiplicity after the specified cover.

## 3. Coparabolic and canonical Deligne lattices

For

```text
P_* = (E_*)^∨ ⊗ ω_C(D),
```

the parabolic dual formula

```text
(E_*^∨)_α = (Ê_{−α})^∨(−D)
```

and the definition `P̂₀ = P_ε` for small positive `ε` give

```text
P̂₀ = E^∨ ⊗ ω_C.
```

This is also the ordinary bundle explicitly used in the published proof of
the Landesman--Litt pairing proposition. Thus the manuscript's HN section
counts do not contain a hidden `D` twist.

At a puncture, diagonalize the semisimple unitary residue with weights
`0 ≤ α_i < 1`. On `E_ij` the adjoint residue is `α_i − α_j`. Its
canonical representative is obtained by multiplying `E_ij` by `z` exactly
when `α_i < α_j`. Hence the canonical adjoint
Deligne lattice is

```text
(⊕ᵢ R H_i) ⊕ (⊕_{i ≠ j} z^[α_i < α_j] R E_ij),
```

which is precisely the trace-zero endomorphism algebra of the periodic chain
defined by the ordered residue weights. Repeated weights merely enlarge a
block. The endomorphism algebra is closed under commutators, so the global
bracket has zeros but no poles.

For a saturated minimal-nilpotent line `M`, primitivity over the DVR gives

```text
M = Hom_ch(Q,I).
```

The line normalizer is the flag parabolic preserving
`I ⊂ H ⊂ V`. Filtering it by its action on `I`, `J = H/I`, and
`Q = V/H` gives the two off-diagonal chain-Hom lattices. Their composition is an
integral generically perfect pairing. The diagonal factor is controlled by
the split trace sequence; the inclusion
`End_ch(J) ↪ End_R(J₀)` has the determinant direction used in the
manuscript. These maps yield

```text
det 𝒦 → M^{⊗(r−2)}
```

without a pole. All local maps restrict to the same intrinsic generic
determinant character, so they glue. Flat completion and saturation identify
the completed global bracket kernel with the integral normalizer quotient.

More explicitly, over the function field the flag
`I ⊂ H ⊂ V` attached to a minimal-nilpotent line canonically gives
the off-diagonal pairing
`Hom(J,I) ⊗ Hom(Q,J) → Hom(Q,I)`.
The trace-zero diagonal factor has canonically trivial determinant. Together
these define one generic character

```text
det(N(ℓ)/ℓ) → ℓ^{⊗(r−2)}.
```

The periodic-chain construction at every DVR restricts to this same character.
Its determinant inclusions can contribute only effective cokernel lengths, so
the character has no pole at any closed point and extends uniquely to the
global determinant morphism.

Dependency boundary: the coparabolic convention and the canonical Deligne
periodic-chain model are used for the semisimple unitary residues specified in
the manuscript. The no-pole determinant conclusion is a separate
reconstruction, not a dependency of the main proof.

## 4. Finite-cover geometry and Artin propagation

For an irreducible residual representation, pull a dominant-etale linear
globalization back to the finite-etale projective-globalization cover.
Exact linear intertwiners, unique up to scalars by Schur's lemma, identify
its adjoint with the pullback of the canonical projective adjoint. This
does not assume uniqueness of arbitrary projective intertwiners. The image
of the pullback fundamental group in the
finite-cover fundamental group has finite index. A hypothetical invariant on
the dominant-etale base would therefore become an invariant on a further
connected finite-etale cover, contradicting the assumed vanishing there.

For a free Artin coefficient with irreducible residual fibre, Schur gives
`R⁰π_*^∘ ad R = 0`. Induction over a small extension
`0 → I → A → A′ → 0` and the long exact sequence then propagates both
`R⁰` vanishing and global `R¹` fixed-part vanishing for the punctured family.

For a reducible nonscalar unitary residual fibre, the Landesman--Litt
fibral-unitary decomposition gives summands `U_i ⊗ π⁎W_i`. Passing to
the first nonzero maximal-ideal graded piece of `W_i` produces a complex map

```text
(W_i⁰)∨ → R¹π_*^∘ U_i.
```

Its image has rank at most the residual multiplicity `w_i`. The complete
rank-three residual table gives

```text
(u_i,w_i) = (1,w_i ≤ 4), (2,w_i ≤ 3), (3,1),
```

whereas the published fixed-part lower bounds at genus five are respectively
`8`, `6`, and `4`. In particular, when `R = χ ⊕ χ ⊕ ψ` and
`χψ⁻¹` has order two, the adjoint is `1⁴ ⊕ (χψ⁻¹)⁴`, consistent with
the rank-one multiplicity bound of four.

For a scalar residual fibre, the actual adjoint over the Artin algebra is
trivial on the fibre, so it factors through a free base coefficient of rank
eight. Its first nonzero graded piece would give a cohomology subsystem of
rank at most eight. Multiplication by a nonzero logarithmic one-form is injective
on `H⁰(ω_C)`, so Lemma 6.1.1 gives the sharper lower bound `2g` for a
nonzero fixed sub-local system. This excludes rank at most eight when
`g ≥ 5`.

These three cases provide the Artin vanishing substituted into Lemma 8.5.1.
The subsequent formal family has constant determinant, so adjoint rigidity
controls the relevant deformations. The unitary anchors include finite
projective image. The cited arithmetic and PVHS arguments then give the
semisimple conclusion.

For a nonsemisimple rank-three representation, take its canonical socle
once. The socle and quotient have smaller rank and are MCG-finite, so the
published strict theorem gives finite image for both; in particular the
quotient is semisimple. A nonzero component of the characteristic extension gives an actual
cohomology subrepresentation, via the dual of a quotient, of dimension at
most two. For a coefficient of rank at most two the published lower bound
is at least six in genus five, a contradiction. Thus no further
uncontrolled induction on extension data is needed.

The source audit in [PIPELINE_AUDIT.md](PIPELINE_AUDIT.md) records the
rigidity, integrality, isomonodromy, constancy, and characteristic-extension
steps.

Dependency boundary: this interface uses the named Landesman--Litt
decomposition, fixed-part, deformation, and socle results.

## Remaining boundary

These notes isolate the specialist-review boundary in genus five. They do not
provide independent verification of the assembled theorem. The deterministic
verifiers under [`verification/math`](verification/math) check the no-high-HN
arithmetic, historical relaxed high-HN supersets, and historical `q = 9`
fibre algebra. They do not verify actual-kernel generation, strict high-HN
pruning, or the global geometric constructions.

These genus-five notes do not establish a lower-genus theorem. The separate
genus-four candidate manuscript uses additional no-high, high-HN,
proper-projective-closure, and propagation arguments and is conditional on its
stated interface package B1--B5; this audit does not independently verify that
extension. Genus three remains open.
