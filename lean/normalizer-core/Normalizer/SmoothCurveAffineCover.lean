import Normalizer.CurveMapExistence

/-! Actual affine-cover geometry for smooth proper integral curves.
The cover is derived from a finite morphism to the projective line; no
cover, affine-intersection premise, or cohomology vanishing is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A proper scheme over a field is Noetherian. This derives both local
Noetherianness and compactness from the actual structure morphism. -/
theorem properScheme_isNoetherian_overField
    (p : X ⟶ Spec (.of k)) [IsProper p] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  exact {}

/-- A smooth proper integral scheme of dimension at most one has an actual
cover by two affine opens with affine intersection. The zero-dimensional
case is included, and the original structure morphism is unchanged. -/
theorem properSmoothCurve_exists_twoAffineCover [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ U V : X.Opens, U ⊔ V = ⊤ ∧ IsAffineOpen U ∧ IsAffineOpen V ∧
      IsAffineOpen (U ⊓ V) := by
  obtain ⟨f, _, hf⟩ := properSmoothCurve_exists_finite_projectiveLine p hdim
  have : IsFinite f := hf
  have : X.IsSeparated := by
    constructor
    have : IsSeparated (p ≫ terminal.from (Spec (.of k))) := inferInstance
    simpa using this
  have hU := projectiveLinePullbackChart_isAffine f 0
  have hV := projectiveLinePullbackChart_isAffine f 1
  exact ⟨projectiveLinePullbackChart f 0, projectiveLinePullbackChart f 1,
    projectiveLinePullbackChart_cover f, hU, hV, hU.inf hV⟩

end Normalizer
