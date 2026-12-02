# Verification record

## Genus-eight strict section estimate, 2 December 2026

The package contains the source and imports of
`schemeEndpoint_stable_section_strict` and
`schemeEndpoint_semistable_equal_slope_subbundle`. From this directory:

```sh
lake exe cache get
lake build Normalizer.SquareEndpointStableSection
python3 scripts/verify.py
python3 scripts/check_correspondence.py
shasum -a 256 -c SHA256SUMS
```

The first build checks the geometric estimate and its dependencies. The package
audit also checks the umbrella library, examples and the axioms of each named
declaration. The two theorem statements specify the required curve geometry,
canonical generation and Serre pairings.

## Scalar-divisor cohomology update — 14 November 2026

This package update is based on public main
`b02773cc8b0a6c330ec186ff5adfae53ff77fd78`. It adds only
`Normalizer/ScalarDivisorCohomology.lean` and one umbrella import:
11 named theorems and two named constructions. All 177 preceding proof
modules, including the 84 examples, remain byte-identical to that public
base. The Lean, Lake and mathlib pins are unchanged.

| Check | Result |
|---|---|
| `python3 scripts/verify.py` | PASS: full-target build, 886 named theorems, 1243 audited declarations, 84 compiled examples; 4158 build jobs. |
| Complete `#print axioms` audit | Only `propext`, `Classical.choice`, and `Quot.sound`. |
| Proof placeholders or custom axioms | None in the proved core. |
| `python3 scripts/check_correspondence.py` | PASS: 1243 accurate declaration links and package documentation links. |
| Source identity | All 184 proof/pin hashes checked against the completed verification receipt. |
| Distribution manifest | 195 source/documentation/pin files, excluding itself, receipts, dependencies and build outputs. |

The build used an isolated filesystem copy of the previously verified pinned
dependencies and compiled project cache. No writable directory was shared.
Lake rebuilt the changed targets and ran the full library, examples and
regenerated declaration audit. This is a full-target cached build, not an
independent clean dependency rebuild. Complete axiom output is generated in
`receipts/axioms.log`; the verification receipt records the exact source hashes,
toolchain and dependency commit.

## New mathematical scope

The new module starts from the actual dual-evaluation sequence
`0 -> L-dual -> O_X -> i_*O_D -> 0` of a nonzero section of a line bundle.
It constructs its actual linear connecting map and degree-zero comparison
with functions on D. For a proper integral curve over an algebraically
closed field and nonempty D, it proves

```text
dim ker[H1(L-dual) -> H1(O_X)] + 1 = dim Gamma(D,O_D).
```

Function dimension one gives injectivity; dimension two gives a kernel of
dimension one, without assuming D reduced. Empty D gives injectivity by
a separate argument. Kernel finiteness is derived without assuming either
whole H1 space finite. The exact geometric and chart hypotheses appear in
the linked declarations in [CORRESPONDENCE.md](CORRESPONDENCE.md).

The degree-to-length identification and construction of the actual
normalizer extension and its naturality square are not proved by this
addition. It does not formalize the complete genus-five representation
theorem.

## Existing scope and remaining interfaces

The preceding package proves the actual characteristic-zero sl3 normalizer
dimension obstruction, affine H1 vanishing, finite-map H1 finiteness, and
finite-map existence for normal, smooth and one-exceptional-point proper
integral curves. The unrestricted singular-curve construction, higher
curve vanishing, Euler/degree comparison, determinant nowhere vanishing,
the full geometric section estimates and representation-theorem
obligations remain separate. [OVERVIEW.md](OVERVIEW.md) records these
formalization boundaries.

The historical manuscript references in [CORRESPONDENCE.md](CORRESPONDENCE.md)
remain pinned to their stated public source. They are not line references
to the revised manuscript. The new scalar-divisor section gives its own
coverage description and exact Lean links.

## Reproduction and hosted status

```sh
lake exe cache get
python3 scripts/verify.py
python3 scripts/check_correspondence.py
shasum -a 256 -c SHA256SUMS
```

Use `sha256sum -c SHA256SUMS` on Linux. Lean remains pinned to
`leanprover/lean4:v4.34.0-rc2`, commit
`6a10ac8c22beadecabdbb0919c2b50214762f91d`; mathlib remains pinned to
`7974e751bece493b6ff508039423ca9fa2452fa8`.

The [preceding public Lean workflow](https://github.com/Robby955/rank-three-mcg-finiteness/actions/runs/34732143411)
passed on `b02773cc...`. Hosted verification of this update remains pending.
The workflow checks distribution hashes before building, regenerates the
full declaration audit, checks correspondence and pins, and uploads the
generated evidence. A prior receipt is not required to run these checks.
