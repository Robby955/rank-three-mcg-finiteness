import Normalizer.AffineModuleSectionComparison
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Affine chart presentations of pushforwards along affine morphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
variable {Y B : Scheme.{u}} (q : Y ⟶ B) [IsAffineHom q] (F : Y.Modules) [F.IsQuasicoherent]

/-- The actual affine direct image localizes on principal opens of an affine base chart. -/
theorem affinePushforward_localizes {U W : B.Opens} (hU : IsAffineOpen U) (r : Γ(B,U))
    (h : W ≤ U) (hw : W = B.basicOpen r) :
    let P := (Scheme.Modules.pushforward q).obj F
    letI := sectionScalars P h
    IsLocalizedModule.Away r (sectionRestriction P h) := by
  let P := (Scheme.Modules.pushforward q).obj F
  let a := (q.app U).hom
  let := a.toAlgebra
  let h' : q ⁻¹ᵁ W ≤ q ⁻¹ᵁ U := fun _ hx => h hx
  have e : q ⁻¹ᵁ W = Y.basicOpen (q.app U r) := hw ▸ q.preimage_basicOpen r
  let := sectionScalars P h
  let := sectionScalars F h'
  have hr : IsLocalizedModule.Away (algebraMap Γ(B,U) Γ(Y,q ⁻¹ᵁ U) r) (sectionRestriction F h') :=
    affineOpen_localizes F (hU.preimage q) (q.app U r) h' e
  let : Module Γ(B,U) Γ(F,q ⁻¹ᵁ U) := inferInstanceAs (Module Γ(B,U) Γ((Scheme.Modules.pushforward q).obj F,U))
  let : Module Γ(B,U) Γ(F,q ⁻¹ᵁ W) := sectionScalars ((Scheme.Modules.pushforward q).obj F) h
  have : IsScalarTower Γ(B,U) Γ(Y,q ⁻¹ᵁ U) Γ(F,q ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(B,U) Γ(Y,q ⁻¹ᵁ U) Γ(F,q ⁻¹ᵁ W) := by
    apply IsScalarTower.of_algebraMap_smul
    intro c m
    change (Y.presheaf.map (homOfLE h').op) ((q.app U) c) • m =
      (q.app W) ((B.presheaf.map (homOfLE h).op) c) • m
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    exact congrArg (fun f : Γ(B,U) ⟶ Γ(Y,q ⁻¹ᵁ W) => f c • m) (q.naturality (homOfLE h).op).symm
  exact IsLocalizedModule.restrictScalars_powers r (sectionRestriction F h') (h := hr)

/-- On an affine chart, a quasicoherent sheaf pushed along an affine morphism is the
sheaf associated to its actual module of sections on that chart. -/
def affinePushforward_chartIso (U : B.affineOpens) :
    ((Scheme.Modules.pushforward q).obj F).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B,U.1) Γ((Scheme.Modules.pushforward q).obj F,U.1)) := by
  let P := (Scheme.Modules.pushforward q).obj F
  let M := P.restrict U.2.fromSpec
  have : IsIso M.fromTildeΓ := (isIso_fromTildeΓ_iff_isLocalizing M).mpr fun r =>
    (affineOpen_localizes_iff P U.2 r (B.basicOpen_le r) rfl).mp
      (affinePushforward_localizes q F U.2 r (B.basicOpen_le r) rfl)
  exact (asIso M.fromTildeΓ).symm ≪≫ (tilde.functor _).mapIso (affineTopEquiv P U.2).toModuleIso

end Normalizer
