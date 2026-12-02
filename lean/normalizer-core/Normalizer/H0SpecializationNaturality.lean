import Normalizer.GeometricH0Specialization

/-! Functoriality of the canonical degree-zero comparison and the specialization
of germs in the coefficient sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
universe u
variable {B X T : Scheme.{u}}

/-- Pulling a base germ back to the whole geometric point commutes with
morphisms of modules on the base. -/
theorem schemePointPullbackStalkToGlobal_naturality (g : T ⟶ B) (b : B)
    (hg : ∀ t : T, g t = b) {P Q : B.Modules} (f : P ⟶ Q) (z : P.presheaf.stalk b) :
    schemePointPullbackStalkToGlobal g b hg Q (schemeModuleStalkMap f b z) =
      ((Scheme.Modules.pullback g).map f).val.app (op ⊤) (schemePointPullbackStalkToGlobal g b hg P z) := by
  obtain ⟨U, hb, s, rfl⟩ := P.presheaf.exists_germ_eq z
  rw [schemeModuleStalkMap_germ, schemePointPullbackStalkToGlobal_germ, schemePointPullbackStalkToGlobal_germ]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction g).unit
  let p := (Scheme.Modules.pullback g).map f
  have h : (η.app Q).val.app (op U) (f.app U s) =
      p.val.app (op (g ⁻¹ᵁ U)) ((η.app P).val.app (op U) s) :=
    congrArg (fun a => a.val.app (op U) s) (η.naturality f)
  rw [h]
  exact (PresheafOfModules.naturality_apply p.val
    (homOfLE (schemeConstantPoint_preimage_top g b hg U hb).ge).op _).symm

/-- Naturality of the degree-zero cohomology base-change morphism on any
Cartesian square of schemes. -/
theorem schemeH0BaseChangeMap_naturality (π : X ⟶ B) {J M : X.Modules} (α : J ⟶ M) (g : T ⟶ B) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward π).map α) ≫ schemeH0BaseChangeMap π M g =
      schemeH0BaseChangeMap π J g ≫
        (Scheme.Modules.pushforward (pullback.snd π g)).map ((Scheme.Modules.pullback (pullback.fst π g)).map α) := by
  let q := pullback.snd π g
  let i := pullback.fst π g
  let e := Scheme.Modules.pullbackComp q g ≪≫
    Scheme.Modules.pullbackCongr (pullback.condition (f := π) (g := g)).symm ≪≫
    (Scheme.Modules.pullbackComp i π).symm
  let f := (Scheme.Modules.pushforward π).map α
  have he : (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback g).map f) ≫
        (schemeEvaluationPullbackIso π M g).hom =
      (schemeEvaluationPullbackIso π J g).hom ≫ (Scheme.Modules.pullback i).map ((Scheme.Modules.pullback π).map f) :=
    e.hom.naturality f
  apply (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv_naturality_left_square
  rw [← Category.assoc, he, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun v => (schemeEvaluationPullbackIso π J g).hom ≫ (Scheme.Modules.pullback i).map v)
    ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.naturality α)

/-- Specializing the image of a direct-image germ is the image of its
specialization under the actual pullback of the sheaf morphism to the fibre. -/
theorem schemeGeometricH0Specialization_naturality (π : X ⟶ B) {J M : X.Modules} (α : J ⟶ M)
    (b : B) (z : ((Scheme.Modules.pushforward π).obj J).presheaf.stalk b) :
    schemeGeometricH0Specialization π M b (schemeModuleStalkMap ((Scheme.Modules.pushforward π).map α) b z) =
      ((Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b))).map α).app ⊤
        (schemeGeometricH0Specialization π J b z) := by
  let g := schemeGeometricPointAt B b
  let f := (Scheme.Modules.pushforward π).map α
  let w := schemePointPullbackStalkToGlobal g b (schemeGeometricPointAt_apply b) ((Scheme.Modules.pushforward π).obj J) z
  calc
    _ = (schemeH0BaseChangeMap π M g).val.app (op ⊤) (((Scheme.Modules.pullback g).map f).val.app (op ⊤) w) :=
      congrArg ((schemeH0BaseChangeMap π M g).val.app (op ⊤))
        (schemePointPullbackStalkToGlobal_naturality g b (schemeGeometricPointAt_apply b) f z)
    _ = _ := congrArg (fun d => d.val.app (op ⊤) w) (schemeH0BaseChangeMap_naturality π α g)

end Normalizer
