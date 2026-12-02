import Normalizer.GenericSubspaceClosure
import Normalizer.CurveBundleDegree
import Normalizer.ModulePushforwardSections
import Mathlib.RingTheory.SimpleModule.Rank

/-! A section of the relative direct image of a Hom sheaf determines a map
on the total space, and a nonzero map from a line to a bundle is injective. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer

open CategoryTheory AlgebraicGeometry Limits Opposite
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {X B : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "η" => genericPoint X
local notation "K" => X.functionField

/-- Global sections of the actual direct image of the internal Hom are
additively equivalent to total-space sheaf morphisms. The inverse sends a
morphism to its restrictions on every open. -/
def schemeRelativeHomGlobalSectionsEquiv (π : X ⟶ B) (A E : X.Modules) :
    Γ((Scheme.Modules.pushforward π).obj (moduleHomSheaf A E rc), ⊤) ≃+ (A ⟶ E) where
  toFun s := ⟨{
    app := fun V => ModuleCat.ofHom (moduleHomEval A E rc ⊤ V.unop le_top s)
    naturality := by
      intro V W i
      ext a
      exact (moduleHomEval_natural A E rc ⊤ V.unop W.unop le_top i.unop.le s a).symm }⟩
  invFun f := (moduleHomOverEquiv A E rc ⊤).symm (f.over ⊤)
  left_inv s := by
    apply moduleHom_ext A E rc ⊤
    intro W h a
    rfl
  right_inv f := by ext; rfl
  map_add' s t := by ext; rfl

/-- The restriction of the section-induced sheaf morphism to any open is the
original local internal-Hom evaluation. -/
theorem schemeRelativeHomGlobalSectionsEquiv_apply (π : X ⟶ B) (A E : X.Modules)
    (s : Γ((Scheme.Modules.pushforward π).obj (moduleHomSheaf A E rc), ⊤))
    (V : X.Opens) (a : Γ(A,V)) :
    (schemeRelativeHomGlobalSectionsEquiv π A E s).app V a =
      moduleHomEval A E rc ⊤ V le_top s a := rfl

variable [IsIntegral X]

private theorem specializes_naturality {A E : X.Modules} (f : A ⟶ E) (x : X) (a : A.presheaf.stalk x) :
    schemeModuleStalkMap f η (schemeStalkToGeneric A x a) =
      schemeStalkToGeneric E x (schemeModuleStalkMap f x a) := by
  obtain ⟨U,hx,s,rfl⟩ := A.presheaf.exists_germ_eq a
  rw [schemeStalkToGeneric_germ, schemeModuleStalkMap_germ,
    schemeModuleStalkMap_germ, schemeStalkToGeneric_germ]

/-- A morphism to a finite-rank bundle on an integral scheme is determined
by its map on the generic fibre. -/
theorem schemeModuleHom_eq_zero_of_genericStalk_eq_zero {A E : X.Modules}
    {ι : Type u} [Fintype ι]
    (hE : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (f : A ⟶ E) (hf : schemeModuleStalkMap f η = 0) : f = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change f.app V.unop a = 0
  apply TopCat.Presheaf.section_ext ⟨E.presheaf,E.isSheaf⟩ V.unop
  intro x hx
  obtain ⟨U,hU,⟨e⟩⟩ := hE x
  apply schemeStalkToGeneric_injective_of_frame (Fintype.equivFin ι) e x hU
  rw [map_zero, map_zero, ← schemeModuleStalkMap_germ, ← specializes_naturality, hf]
  rfl

private theorem lineStalkToGeneric_injective (A : X.Modules) (hA : schemeLineCharts A) (x : X) :
    Function.Injective (schemeStalkToGeneric A x) := by
  let I := ULift.{u} (Fin 1)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : schemeTrivialBundle X I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  obtain ⟨U,hx,⟨b⟩⟩ := hA x
  exact schemeStalkToGeneric_injective_of_frame Equiv.ulift
    ((SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e ≪≫ b) x hx

/-- A nonzero morphism from a line to a vector bundle is a sheaf
monomorphism on the whole integral total space, and its generic image
has dimension one over the function field. -/
theorem schemeLineToBundle_mono_and_genericRank {A E : X.Modules}
    (hA : schemeLineCharts A) {ι : Type u} [Fintype ι]
    (hE : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (f : A ⟶ E) (hf : f ≠ 0) :
    Mono f ∧ Module.finrank K (schemeModuleStalkMap f η).range = 1 := by
  have hη : schemeModuleStalkMap f η ≠ 0 := fun h =>
    hf (schemeModuleHom_eq_zero_of_genericStalk_eq_zero hE f h)
  have hr : Module.finrank K (A.presheaf.stalk η) = 1 := schemeGenericBundleRank_eq_one_of_lineCharts A hA
  have : IsSimpleModule K (A.presheaf.stalk η) := isSimpleModule_iff_finrank_eq_one.mpr hr
  have hinj := LinearMap.injective_of_ne_zero hη
  refine ⟨?_, (LinearMap.finrank_range_of_inj hinj).trans hr⟩
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have (x : X) : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (F.map f).hom) := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b hab
    apply lineStalkToGeneric_injective A hA x
    apply hinj
    rw [specializes_naturality, specializes_naturality]
    exact congrArg (schemeStalkToGeneric E x) hab
  exact F.mono_of_mono_map (TopCat.Presheaf.mono_of_stalk_mono (F.map f))

/-- A nonzero relative Hom section yields an actual line injection on the
integral total space and an actual one-dimensional image in the generic stalk. -/
theorem schemeRelativeHodgeSection_mono_and_genericRank (π : X ⟶ B) (A E : X.Modules)
    (hA : schemeLineCharts A) {ι : Type u} [Fintype ι]
    (hE : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (s : Γ((Scheme.Modules.pushforward π).obj (moduleHomSheaf A E rc), ⊤)) (hs : s ≠ 0) :
    Mono (schemeRelativeHomGlobalSectionsEquiv π A E s) ∧
      Module.finrank K (schemeModuleStalkMap (schemeRelativeHomGlobalSectionsEquiv π A E s) η).range = 1 := by
  let e := schemeRelativeHomGlobalSectionsEquiv π A E
  exact schemeLineToBundle_mono_and_genericRank hA hE (e s)
    (fun h => hs (e.injective (h.trans (map_zero e).symm)))

end Normalizer
