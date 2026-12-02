import Normalizer.AffineFibreLineBaseChange
import Normalizer.FlatSectionsOnFiniteCover
import Normalizer.ModuleSheafCohomologyScalars

/-! Module-valued sheaves of bundle sections and their canonical pullback to a field-valued fibre. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- Giving compatible ring maps into functions on opens turns an actual bundle sheaf into
an ordinary sheaf of modules over the fixed scalar ring. -/
def schemeModuleSheafOverScalars (L : X.Modules) (a : ∀ V : X.Opens, R →+* Γ(X,V))
    (ha : ∀ {V W : X.Opens} (i : W ⟶ V) (r : R), X.presheaf.map i.op (a V r) = a W r) :
    TopCat.Sheaf (ModuleCat.{u} R) X := by
  letI (V : X.Opens) : Module R Γ(L,V) := Module.compHom _ (a V)
  let F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R := {
    obj := fun V => ModuleCat.of R Γ(L,V.unop)
    map := fun {V W} i => ModuleCat.ofHom {
      toFun := L.presheaf.map i
      map_add' := (L.presheaf.map i).hom.map_add
      map_smul' := fun r s => by
        change L.val.map i (a V.unop r • s) = a W.unop r • _
        rw [L.val.map_smul]
        exact congrArg (fun c : Γ(X,W.unop) => c • (show Γ(L,W.unop) from L.presheaf.map i s)) (ha i.unop r) }
    map_id := fun V => by ext; exact ConcreteCategory.congr_hom (L.presheaf.map_id V) _
    map_comp := fun i j => by ext; exact ConcreteCategory.congr_hom (L.presheaf.map_comp i j) _ }
  refine ⟨F,?_⟩
  apply Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X) _
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  exact L.isSheaf

variable {B : Scheme.{u}} (π : X ⟶ B) {k : Type u} [Field k] (g : Spec (.of k) ⟶ B)

private theorem baseFunctions_restrict (V W : X.Opens) (j : W ⟶ V) (r : Γ(B,⊤)) :
    X.presheaf.map j.op ((π.appLE ⊤ V le_top) r) = π.appLE ⊤ W le_top r := by
  change (π.appLE ⊤ V le_top ≫ X.presheaf.map j.op) r = _
  rw [Scheme.Hom.appLE_map]

/-- Sections of a bundle as modules over the functions on the base. -/
def schemeBundleSectionsOverBase (L : X.Modules) : TopCat.Sheaf (ModuleCat.{u} Γ(B,⊤)) X :=
  schemeModuleSheafOverScalars L (fun V => (π.appLE ⊤ V le_top).hom) (fun i r => baseFunctions_restrict π _ _ i r)

/-- Fibre bundle sections on the inverse images of total-space opens, as a sheaf of
vector spaces over the fibre field on that same total space. -/
def schemeFieldFibreSections (L : X.Modules) : TopCat.Sheaf (ModuleCat.{u} k) X :=
  let i := pullback.fst π g
  let q := pullback.snd π g
  (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i.base).obj
    (schemeModuleSheafOverScalars ((Scheme.Modules.pullback i).obj L) (schemeConstantAt q)
      (fun j r => schemeConstantAt_restrict q j r))

/-- The structure morphism of a field-valued point gives the scalars for taking its fibre. -/
def schemeFieldPointScalar (g : Spec (.of k) ⟶ B) : Γ(B,⊤) →+* k :=
  (g.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

private theorem fieldFibreScalar (V : X.Opens) (r : Γ(B,⊤)) :
    let i := pullback.fst π g
    let q := pullback.snd π g
    i.app V (π.appLE ⊤ V le_top r) = schemeConstantAt q (i ⁻¹ᵁ V) (schemeFieldPointScalar g r) := by
  let i := pullback.fst π g
  let q := pullback.snd π g
  let X' := pullback π g
  have h : π.appTop ≫ i.appTop = g.appTop ≫ q.appTop :=
    congrArg Scheme.Hom.appTop (pullback.condition (f := π) (g := g))
  change (π.appTop ≫ X.presheaf.map (homOfLE le_top).op ≫ i.app V) r =
    (g.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop ≫
      X'.presheaf.map (homOfLE le_top).op) r
  rw [i.naturality,← Category.assoc,h,Iso.hom_inv_id_assoc,Category.assoc]
  rfl

/-- The canonical pullback of bundle sections on opens, linear over global base functions. -/
def schemeBundleFibreSectionMap (L : X.Modules) :
    (schemeBundleSectionsOverBase π L).obj ⟶
      (schemeFieldFibreSections π g L).obj ⋙ ModuleCat.restrictScalars (schemeFieldPointScalar g) := by
  let i := pullback.fst π g
  let q := pullback.snd π g
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
  letI (V : X.Opens) : Module Γ(B,⊤) Γ(L,V) := Module.compHom _ (π.appLE ⊤ V le_top).hom
  let M := (Scheme.Modules.pullback i).obj L
  letI (V : X.Opens) : Module k Γ(M,i ⁻¹ᵁ V) := Module.compHom Γ(M,i ⁻¹ᵁ V) (schemeConstantAt q (i ⁻¹ᵁ V))
  letI (V : X.Opens) : Module Γ(B,⊤) Γ(M,i ⁻¹ᵁ V) := Module.compHom _ (schemeFieldPointScalar g)
  exact {
    app := fun V => (show ModuleCat.of Γ(B,⊤) Γ(L,V.unop) ⟶ ModuleCat.of Γ(B,⊤) Γ(M,i ⁻¹ᵁ V.unop) from ModuleCat.ofHom {
      toFun := η.app V.unop
      map_add' := (η.val.app V).hom.map_add
      map_smul' := fun r z => by
        change (η.val.app V).hom ((π.appLE ⊤ V.unop le_top r) • z) =
          schemeConstantAt q (i ⁻¹ᵁ V.unop) (schemeFieldPointScalar g r) •
            (show Γ(M,i ⁻¹ᵁ V.unop) from η.app V.unop z)
        rw [map_smul]
        exact congrArg (fun c : Γ(pullback π g,i ⁻¹ᵁ V.unop) => c •
          (show Γ(M,i ⁻¹ᵁ V.unop) from η.app V.unop z)) (fieldFibreScalar π g V.unop r) })
    naturality := fun V W j => by
      ext z
      exact PresheafOfModules.naturality_apply η.val j z }

/-- At the top open the fixed-scalar sheaf has the global sections of the direct image. -/
def schemeGlobalBaseSectionEquiv {Y Z : Scheme.{u}} (q : Y ⟶ Z) (M : Y.Modules) :
    (schemeBundleSectionsOverBase q M).obj.obj (op ⊤) ≃ₗ[Γ(Z,⊤)] Γ((Scheme.Modules.pushforward q).obj M,⊤) := by
  let sm (r : Γ(Y,⊤)) (x : Γ(M,⊤)) := r • x
  refine { __ := AddEquiv.refl _
           map_smul' := fun r x => ?_ }
  change sm (q.appLE ⊤ ⊤ le_top r) x = sm (q.app ⊤ r) x
  simp [Scheme.Hom.appLE]

/-- Top sections of the fibre sheaf have the usual vector space of global sections
on the fibre. -/
def schemeFieldFibreSectionEquiv {Y Z : Scheme.{u}} (q : Y ⟶ Z) {k : Type u} [Field k]
    (g : Spec (.of k) ⟶ Z) (M : Y.Modules) :
    let F := (Scheme.Modules.pullback (pullback.fst q g)).obj M
    letI := schemeGlobalSectionsModuleOfMorphism (pullback.snd q g) F
    (schemeFieldFibreSections q g M).obj.obj (op ⊤) ≃ₗ[k] Γ(F,⊤) := by
  let F := (Scheme.Modules.pullback (pullback.fst q g)).obj M
  letI := schemeGlobalSectionsModuleOfMorphism (pullback.snd q g) F
  let sm (r : Γ(pullback q g,⊤)) (x : Γ(F,⊤)) := r • x
  refine { __ := AddEquiv.refl _
           map_smul' := fun c x => ?_ }
  change sm (schemeConstantAt (pullback.snd q g) ⊤ c) x = sm (schemeConstantMap (pullback.snd q g) c) x
  simp [schemeConstantAt]

end Normalizer
