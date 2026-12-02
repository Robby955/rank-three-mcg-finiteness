import Normalizer.LocalFrameStalk
import Normalizer.SaturatedStalkQuotient
import Normalizer.GenericSections
import Normalizer.LineDegreeAdditivity
import Mathlib.RingTheory.Localization.Integer

/-! The saturated subsheaf cut out by a subspace of the generic fibre. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : X.Modules)
local notation "η" => genericPoint X
local notation "K" => X.functionField

/-- The map from a module stalk to the generic fibre along specialization. -/
abbrev schemeStalkToGeneric (x : X) := E.presheaf.stalkSpecializes (genericPoint_specializes x)

/-- Taking a germ on an open neighborhood and then passing to the generic point
agrees with taking the original generic germ. -/
theorem schemeStalkToGeneric_germ {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(E,U)) :
    schemeStalkToGeneric E x (E.presheaf.germ U x hx s) =
      E.presheaf.germ U η ((genericPoint_specializes x).mem_open U.isOpen hx) s :=
  ConcreteCategory.congr_hom (E.presheaf.germ_stalkSpecializes hx (genericPoint_specializes x)) s

/-- Specialization to the generic point respects the local ring's embedding into the function field. -/
theorem schemeStalkToGeneric_smul (x : X) (a : X.presheaf.stalk x) (v : E.presheaf.stalk x) :
    schemeStalkToGeneric E x (a • v) = algebraMap (X.presheaf.stalk x) K a • schemeStalkToGeneric E x v := by
  obtain ⟨U, hx, s, rfl⟩ := E.presheaf.exists_germ_eq v
  obtain ⟨V, hVU, hxV, r, rfl⟩ := X.presheaf.exists_le_germ_eq a hx
  let t := E.presheaf.map (homOfLE hVU).op s
  have he : E.presheaf.germ V x hxV t = E.presheaf.germ U x hx s := E.presheaf.germ_res_apply _ _ _ _
  rw [← he, ← schemeModule_germ_smul, schemeStalkToGeneric_germ, schemeStalkToGeneric_germ,
    schemeModule_germ_smul]
  let : Nonempty V := ⟨⟨x,hxV⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hxV r]

/-- The full-base subsheaf of regular sections whose generic germ belongs to W. -/
def schemeGenericSubspaceClosure (W : Submodule K (E.presheaf.stalk η)) : E.Submodule where
  toSubmodule := {
    obj U := {
      carrier := {s | ∀ h : η ∈ U.unop, E.presheaf.germ U.unop η h s ∈ W}
      zero_mem' := fun _ => by rw [map_zero]; exact W.zero_mem
      add_mem' := fun hs ht h => by rw [map_add]; exact W.add_mem (hs h) (ht h)
      smul_mem' := fun r _ hs h => by rw [schemeModule_germ_smul]; exact W.smul_mem _ (hs h) }
    map := by
      intro U V f s hs h
      exact (E.presheaf.germ_res_apply f.unop η h s) ▸ hs (f.unop.le h) }
  isSheaf := by
    intro U s hs h
    obtain ⟨V, f, hv, hV⟩ := hs η h
    exact (E.presheaf.germ_res_apply f η hV s) ▸ hv hV


/-- On every stalk the closure is exactly the inverse image of W. -/
theorem schemeGenericSubspaceClosure_stalk (W : Submodule K (E.presheaf.stalk η)) (x : X) (v : E.presheaf.stalk x) :
    v ∈ (schemeModuleStalkMap (schemeGenericSubspaceClosure E W).ι x).range ↔
      schemeStalkToGeneric E x v ∈ W := by
  let S := schemeGenericSubspaceClosure E W
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨U,hx,s,rfl⟩ := (Scheme.Modules.presheaf S.toSheafOfModules).exists_germ_eq a
    rw [schemeModuleStalkMap_germ, schemeStalkToGeneric_germ]
    exact s.property _
  · intro h
    obtain ⟨U,hx,s,rfl⟩ := E.presheaf.exists_germ_eq v
    rw [schemeStalkToGeneric_germ] at h
    exact ⟨(Scheme.Modules.presheaf S.toSheafOfModules).germ U x hx (⟨s,fun _ => h⟩ : S.obj (op U)),
      schemeModuleStalkMap_germ S.ι x U hx _⟩

/-- The generic fibre of the closure recovers the original subspace. -/
theorem schemeGenericSubspaceClosure_generic_range (W : Submodule K (E.presheaf.stalk η)) :
    (schemeModuleStalkMap (schemeGenericSubspaceClosure E W).ι η).range = W := by
  ext s
  rw [schemeGenericSubspaceClosure_stalk]
  simp [schemeStalkToGeneric]

/-- Its actual quotient in the ambient sheaf is torsion-free at all points. -/
theorem schemeGenericSubspaceClosure_quotient_torsionFree (W : Submodule K (E.presheaf.stalk η)) (x : X) :
    Module.IsTorsionFree (X.presheaf.stalk x)
      ((Scheme.Modules.presheaf (cokernel (schemeGenericSubspaceClosure E W).ι)).stalk x) := by
  let S := schemeGenericSubspaceClosure E W
  have : Mono (X := (S.toSheafOfModules : X.Modules)) S.ι := inferInstanceAs (Mono S.ι)
  apply sheaf_cokernel_stalk_isTorsionFree_of_saturated
  intro a ha v h
  rw [schemeGenericSubspaceClosure_stalk, schemeStalkToGeneric_smul] at h
  rw [schemeGenericSubspaceClosure_stalk]
  have hn : algebraMap (X.presheaf.stalk x) K a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (X.presheaf.stalk x) K).ne ha
  simpa only [← mul_smul, inv_mul_cancel₀ hn, one_smul] using W.smul_mem (algebraMap _ K a)⁻¹ h

/-- A map whose generic image lies in W factors through the canonical closure. -/
def schemeGenericSubspaceClosure_lift (W : Submodule K (E.presheaf.stalk η))
    {A : X.Modules} (f : A ⟶ E) (hf : (schemeModuleStalkMap f η).range ≤ W) :
    A ⟶ (schemeGenericSubspaceClosure E W).toSheafOfModules where
  val := {
    app := fun V => ModuleCat.ofHom ((f.val.app V).hom.codRestrict _ (by
      intro a hη
      exact hf ⟨A.presheaf.germ V.unop η hη a, schemeModuleStalkMap_germ f η V.unop hη a⟩))
    naturality := by
      intro V T g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact PresheafOfModules.naturality_apply f.val g a }

/-- Composing the lift with the inclusion is the original map. -/
theorem schemeGenericSubspaceClosure_lift_ι (W : Submodule K (E.presheaf.stalk η))
    {A : X.Modules} (f : A ⟶ E) (hf : (schemeModuleStalkMap f η).range ≤ W) :
    schemeGenericSubspaceClosure_lift E W f hf ≫ (schemeGenericSubspaceClosure E W).ι = f := by
  ext V a
  rfl

section Frame
variable {E}
variable {ι : Type u} [Fintype ι] {n : ℕ} (j : ι ≃ Fin n)
variable {U : X.Opens} (e : (schemeTrivialBundle X ι).over U ≅ E.over U)

/-- In a bundle chart the generic coordinates are the images of the stalk coordinates. -/
theorem schemeStalkToGeneric_coord (x : X) (hx : x ∈ U) (m : E.presheaf.stalk x) (i : Fin n) :
    (schemeLocalFrameStalkBasis j e η ((genericPoint_specializes x).mem_open U.isOpen hx)).repr
      (schemeStalkToGeneric E x m) i =
      algebraMap (X.presheaf.stalk x) K ((schemeLocalFrameStalkBasis j e x hx).repr m i) := by
  obtain ⟨V, hVU, hxV, s, rfl⟩ := E.presheaf.exists_le_germ_eq m hx
  let : Nonempty V := ⟨⟨x,hxV⟩⟩
  rw [schemeStalkToGeneric_germ, schemeLocalFrameStalkBasis_repr_germ j e _ _ V hVU,
    schemeLocalFrameStalkBasis_repr_germ j e _ _ V hVU, X.algebraMap_germ_eq_germToFunctionField]

include j e in
/-- A bundle stalk embeds in its generic fibre over an integral scheme. -/
theorem schemeStalkToGeneric_injective_of_frame (x : X) (hx : x ∈ U) :
    Function.Injective (schemeStalkToGeneric E x) := by
  intro v w hvw
  apply (schemeLocalFrameStalkBasis j e x hx).equivFun.injective
  funext i
  apply IsFractionRing.injective (X.presheaf.stalk x) K
  exact (schemeStalkToGeneric_coord j e x hx v i).symm.trans ((congrArg (fun t =>
    (schemeLocalFrameStalkBasis j e η ((genericPoint_specializes x).mem_open U.isOpen hx)).repr t i)
    hvw).trans (schemeStalkToGeneric_coord j e x hx w i))

end Frame

end Normalizer
