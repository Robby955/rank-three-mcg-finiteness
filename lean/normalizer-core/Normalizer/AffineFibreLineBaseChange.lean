import Normalizer.AffineFibreSectionSpan
import Normalizer.LineMorphismZero
import Mathlib.RingTheory.Flat.IsBaseChange

/-! On an affine trivialization of a line, taking sections commutes with passage
to a field-valued fibre via the canonical pullback of sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped TensorProduct
universe u
variable {B X : Scheme.{u}} (π : X ⟶ B) {k : Type u} [Field k] (g : Spec (.of k) ⟶ B)
    (U : B.affineOpens) (V : X.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1)
    (gU : Spec (.of k) ⟶ U.1.toScheme) (hg : gU ≫ U.1.ι = g)
local notation "i₁" => pullback.fst π g
local notation "q" => pullback.snd π g
local notation "C" => pullback π g

set_option maxRecDepth 5000 in
include hg in
/-- Tensoring affine-chart line sections with the fibre field identifies them with all
sections of the pulled-back line on the inverse-image chart. It specializes each
original section by the pullback adjunction unit. -/
theorem schemeFieldFibre_affineLine_tensorSections (L : X.Modules)
    (e : (SheafOfModules.unit X.ringCatSheaf).over V.1 ≅ L.over V.1) :
    let W := i₁ ⁻¹ᵁ V.1
    let M := (Scheme.Modules.pullback i₁).obj L
    letI := (U.1.topIso.inv ≫ gU.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom.toAlgebra
    letI := Module.compHom Γ(L,V.1) (π.appLE U.1 V.1 h).hom
    letI := Module.compHom Γ(M,W) (schemeConstantAt q W)
    ∃ φ : k ⊗[Γ(B,U.1)] Γ(L,V.1) ≃ₗ[k] Γ(M,W),
      ∀ z, φ (1 ⊗ₜ z) = ((Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app L).app V.1 z := by
  let R := Γ(B,U.1)
  let W := i₁ ⁻¹ᵁ V.1
  let M := (Scheme.Modules.pullback i₁).obj L
  let A := Γ(X,V.1)
  let E := Γ(C,W)
  let a := π.appLE U.1 V.1 h
  let b := U.1.topIso.inv ≫ gU.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom
  let j := (i₁).app V.1
  let c := CommRingCat.ofHom (schemeConstantAt q W)
  have sq := schemeFieldFibre_affineChart_isPushout π g U V h gU hg
  let := b.hom.toAlgebra
  let := a.hom.toAlgebra
  let := j.hom.toAlgebra
  let := c.hom.toAlgebra
  let := (a ≫ j).hom.toAlgebra
  have : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R k E := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w.symm)
  have : Algebra.IsPushout R k A E := CommRingCat.isPushout_iff_isPushout.mp sq
  let := Module.compHom Γ(L,V.1) a.hom
  let := Module.compHom Γ(M,W) c.hom
  have : IsScalarTower R A Γ(L,V.1) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower k E Γ(M,W) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let vA : A ≃ₗ[A] Γ(L,V.1) := moduleLineFrameAt L e V.1 le_rfl
  let v := vA.restrictScalars R
  let wE : E ≃ₗ[E] Γ(M,W) := moduleLineFrameAt M (schemePullbackLineChart i₁ L V.1 e) W le_rfl
  let w := wE.restrictScalars k
  let ψ := Algebra.IsPushout.equiv R k A E
  refine ⟨(v.symm.baseChange R k).trans (ψ.toLinearEquiv.trans w),fun z => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,LinearEquiv.trans_apply]
  simp only [AlgEquiv.toLinearEquiv_apply, ψ, Algebra.IsPushout.equiv_tmul,map_one,one_mul]
  have he := schemePullbackLineChart_unit_frame i₁ L e le_rfl (v.symm z)
  exact he.symm.trans (congrArg _ (v.apply_symm_apply z))

end Normalizer
