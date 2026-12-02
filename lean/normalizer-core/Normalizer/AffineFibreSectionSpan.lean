import Normalizer.FiniteFibreLengthBound
import Normalizer.CartesianH0BaseChangeSections

/-! Regular functions on an affine chart of a field-valued fibre are spanned over the
field by ordinary pullbacks of regular functions from the total space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
universe u
variable {X B T : Scheme.{u}} (π : X ⟶ B) (t : T ⟶ B)
local notation "i" => pullback.fst π t
local notation "q" => pullback.snd π t

/-- The actual inverse image of a total-space affine chart on the fibre, viewed
over any base open through which both maps factor, is still a pullback square. -/
theorem schemeFibre_restrictChart_isPullback (U : B.Opens) (V : X.Opens) (h : V ≤ π ⁻¹ᵁ U)
    (tU : T ⟶ U.toScheme) (ht : tU ≫ U.ι = t) :
    IsPullback (i ∣_ V) ((i ⁻¹ᵁ V).ι ≫ q) (π.resLE U V h) tU := by
  let f := π.resLE U V h
  have outer := (isPullback_morphismRestrict i V).paste_vert (IsPullback.of_hasPullback π t)
  apply IsPullback.of_right (h₁₂ := 𝟙 V.toScheme) (v₁₃ := V.ι ≫ π) (h₂₂ := U.ι)
  · simpa only [Category.comp_id,ht] using outer
  · apply (cancel_mono U.ι).mp
    simp only [Category.assoc,Scheme.Hom.resLE_comp_ι,ht,← pullback.condition,morphismRestrict_ι_assoc]
  · apply IsPullback.of_horiz_isIso_mono
    exact ⟨by simp⟩

/-- An affine pushout of rings is spanned over one factor by the image of the other. -/
theorem affinePushout_span_range {R A K E : CommRingCat.{u}}
    (a : R ⟶ A) (k : R ⟶ K) (j : A ⟶ E) (kToE : K ⟶ E)
    (sq : IsPushout k a kToE j) :
    letI := kToE.hom.toAlgebra
    Submodule.span K (Set.range j : Set E) = ⊤ := by
  let := kToE.hom.toAlgebra
  let := k.hom.toAlgebra
  let := a.hom.toAlgebra
  let := j.hom.toAlgebra
  let := (a ≫ j).hom.toAlgebra
  have : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w.symm)
  have : Algebra.IsPushout R K A E := CommRingCat.isPushout_iff_isPushout.mp sq
  let e := Algebra.IsPushout.equiv R K A E
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨z,rfl⟩ := e.surjective y
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero e ▸ (Submodule.zero_mem _))
  | tmul x m =>
    have h : j m ∈ Submodule.span K (Set.range j : Set E) := Submodule.subset_span ⟨m,rfl⟩
    rw [Algebra.IsPushout.equiv_tmul]
    exact Submodule.smul_mem (Submodule.span K (Set.range j : Set E)) x h
  | add x y hx hy => simpa using (Submodule.add_mem _ hx hy)

/-- The rings of functions on affine charts of a field-valued fibre form the actual
pushout under the pullback of functions and the field's constant-function map. -/
theorem schemeFieldFibre_affineChart_isPushout {k : Type u} [Field k] (g : Spec (.of k) ⟶ B)
    (U : B.affineOpens) (V : X.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1)
    (gU : Spec (.of k) ⟶ U.1.toScheme) (hg : gU ≫ U.1.ι = g) :
    let i₁ := pullback.fst π g
    let q₁ := pullback.snd π g
    IsPushout (U.1.topIso.inv ≫ gU.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom)
      (π.appLE U.1 V.1 h) (CommRingCat.ofHom (schemeConstantAt q₁ (i₁ ⁻¹ᵁ V.1))) (i₁.app V.1) := by
  let i₁ := pullback.fst π g
  let q₁ := pullback.snd π g
  let W := i₁ ⁻¹ᵁ V.1
  let X' := pullback π g
  have := U.2
  have := V.2
  have sq := isPushout_appTop_of_isPullback (schemeFibre_restrictChart_isPullback π g U.1 V.1 h gU hg)
  let e := Scheme.ΓSpecIso (.of k)
  let a := π.appLE U.1 V.1 h
  let b := U.1.topIso.inv ≫ gU.appTop ≫ e.hom
  let η := CommRingCat.ofHom (schemeConstantAt q₁ W)
  have hq : e.hom ≫ η = (W.ι ≫ q₁).appTop ≫ W.topIso.hom := by
    change e.hom ≫ e.inv ≫ q₁.appTop ≫ X'.presheaf.map (homOfLE le_top).op = _
    simp only [Iso.hom_inv_id_assoc,Scheme.Hom.comp_appTop,Category.assoc]
    apply congrArg (fun f : Γ(X',⊤) ⟶ Γ(X',W) => q₁.appTop ≫ f)
    simp [Scheme.Hom.appTop,Scheme.Opens.ι_app,Scheme.Opens.topIso,← Functor.map_comp]
    rfl
  have hj : V.1.topIso.hom ≫ i₁.app V.1 = (i₁ ∣_ V.1).appTop ≫ W.topIso.hom := by
    rw [← i₁.resLE_eq_morphismRestrict (U := V.1),Scheme.Hom.appTop,Scheme.Hom.resLE_app_top]
    simp [W, Scheme.Hom.appLE]
  have square : IsPushout b a η (i₁.app V.1) := sq.flip.of_iso U.1.topIso e V.1.topIso W.topIso
    (by simp [b]) (by simp [a,Scheme.Hom.appTop]) hq.symm hj.symm
  exact square

/-- On the inverse image of an affine chart, all fibre functions are field-linear
combinations of pullbacks of ordinary functions on the chart. -/
theorem schemeFieldFibre_affineChart_span {k : Type u} [Field k] (g : Spec (.of k) ⟶ B)
    (U : B.affineOpens) (V : X.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1)
    (gU : Spec (.of k) ⟶ U.1.toScheme) (hg : gU ≫ U.1.ι = g) :
    let C := pullback π g
    let i₁ := pullback.fst π g
    let q₁ := pullback.snd π g
    let W := i₁ ⁻¹ᵁ V.1
    letI := (schemeConstantAt q₁ W).toAlgebra
    Submodule.span k (Set.range (i₁.app V.1) : Set Γ(C,W)) = ⊤ := by
  exact affinePushout_span_range _ _ _ _ (schemeFieldFibre_affineChart_isPushout π g U V h gU hg)

end Normalizer
