# Proof and review map

This map is an entry point for a specialist reader. Section names refer to the
[canonical manuscript](manuscript/rank3_genus5_reader.tex).

| Manuscript component | Role | Focused review question |
|---|---|---|
| Section 2, published inputs and conventions | Fixes Landesman--Litt, Brill--Noether, universal-curve, coparabolic, canonical-Deligne, and parabolic-stability bookkeeping | Are the published hypotheses, ordinary degrees, and induced weights imported in their exact form? |
| Section 3, actual adjoint constituents | Treats infinite projective closures and finite-projective anchors, including repeated constituent copies | Do the line/plane invariant argument and finite total adjoint image justify every coefficient and finite-cover splitting used later? |
| Section 4, fixed-part interface | Establishes total-space coefficient unitarity, converts an invariant into multiplication rank zero, and permits a general test fibre | Does the pointed logarithmic argument apply to each actual coefficient, including irreducible adjoints with finite image? |
| Sections 5--6, endpoint and first super-endpoint | Strengthens the stable coefficient estimate, classifies the next equality case, and proves the normalizer boundary-cocycle obstruction | Are stability, parabolic degree, and equality cases used with the correct strictness, and does the Cech identity exclude a generically rank-three normalizer subspace? |
| Sections 7--9, genera seven, six, and genus-five HN tree | Constructs the actual evaluation kernel and reduces it to finitely many branches | Does generation of that kernel justify the section bounds, and are the high-HN and no-high-HN branches exhaustive? |
| Section 10, zero-weight `(S, q) = (0, 9),(0,10)` branches | Uses the pointed logarithmic section, trace pairing, and full extension boundary directly | Is the nonhyperelliptic fibre chosen before the branch analysis, and do the degree-one quotient and alternating-pairing arguments supply the required contradictions? |
| Section 10.3, global Hodge line and relative degree-one closure | Algebraizes and saturates the Hodge line over the full finite cover | Do regular Riemann--Hilbert, constant relative degree, semicontinuity, and base change produce a full-base section before the marked-section theorem is used? |
| Section 11, punctured no-high branches | Uses the full-base line and first jets in the weighted branches, and extension naturality for `(S, q) = (2, 10)` | Does the first-jet argument account for the moving line, including coincident marked points, and does the degree-two scalar map have kernel dimension one? |
| Section 12, final high-HN branch | Produces three actual independent quotient-normalizer sections | Does the sufficient rank-two section bound give three sections, and does the full boundary character give the normalizer contradiction without a four-section premise? |
| Section 13, independent canonical-Deligne reconstruction | Retains the no-pole map `det 𝒦 → M` as an independent construction with a conditional four-section consequence | Is the periodic lattice-chain model exactly the canonical adjoint Deligne lattice for all contact orders? |
| Section 14, propagation | Returns adjoint vanishing to finite image for all rank-three representations | Are finite anchors, finite-index descent, constant-determinant Artin families, scalar and reducible residual types, and the single characteristic-socle extension all covered? |

The strict-rank substitutions in the final row are expanded in
[PIPELINE_AUDIT.md](PIPELINE_AUDIT.md). The principal load-bearing interfaces,
together with the independent reconstruction in Section 13, are
recorded in
[LOAD_BEARING_AUDIT.md](LOAD_BEARING_AUDIT.md).

## Separate genus-four candidate

The [genus-four manuscript](manuscript/rank3_genus4_extension.tex) is a
separate conditional candidate, not a corollary certified by the map above.

| Genus-four component | Role | Focused review question |
|---|---|---|
| Sections 1--2, statement and B1--B5 | Makes the imported dependency package part of the candidate statement | Are B1--B5 exactly the interfaces proved or proposed in the companion manuscript, with no hidden strict-genus use? |
| Sections 4--5, finite frontiers | Records the no-high and high-HN survivor tables | Are the HN types, section bounds, parabolic weights, and degree inequalities exhaustive? |
| Section 6, dense rank-eight coefficient | Proposes the fibrewise and global elimination of every remaining dense branch | Do the Cech--Petri symmetry, evaluation-lattice saturation, Killing/Spin comparison, primitive pairing bound, and BPGN equality cases hold as stated? |
| Section 7, proper projective closures | Treats the rank-five orthogonal and rank-six monomial coefficients | Do the imported first-super classification, invariant form, and determinant-sign arguments exclude all proper-closure cases? |
| Section 8, propagation | Handles the genus-four scalar equality and carries fixed-part vanishing to finite image | Is the standard rank-eight symplectic subsystem identified on every finite cover, and do the B5 descent and socle steps apply at equality? |
| Section 9, verification boundary | Separates exact finite calculations from the unrefereed geometric argument | Are all conditional dependencies and nonclaims stated accurately? |

For genus four, begin with Sections 1--2, then review Sections 6, 7, and 8 in
that order. The `verify_genus4_candidate.py` gate checks the source/PDF
identity and public claim boundary; it does not certify the proof.

## Suggested review order

1. Read Sections 2--4 to fix conventions, coefficient coverage, and the
   fixed-part interface.
2. Check the boundary-cocycle proposition in Section 6 and its direct
   applications in Sections 10.2, 11.3, and 12.
3. Check the actual HN reductions in Sections 7--9 and the full-base and
   weighted arguments in Sections 10.3--11.
4. Check Section 14 against the cited Landesman--Litt statements.
5. Separately check the no-pole reconstruction in Section 13, keeping its
   conditional four-section consequence separate from the main proof.

The exact finite arithmetic under [`verification/math`](verification/math)
and the PDF verification do not certify the Hodge-theoretic, parabolic, or
mapping-class-group steps.
