import Normalizer.FibreEvaluationComparison

/-! The canonical specialization of a germ of relative sections to H⁰ of an
actual geometric fibre. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
universe u

variable {B T : Scheme.{u}} (g : T ⟶ B) (b : B) (hg : ∀ t : T, g t = b)

include hg in
/-- A neighbourhood of the image of a constant-on-points map has full inverse image. -/
theorem schemeConstantPoint_preimage_top (U : B.Opens) (hb : b ∈ U) : g ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro t _
  change g t ∈ U
  rwa [hg t]

private def pointPushforwardCocone (F : T.Modules) :
    Cocone ((OpenNhds.inclusion b).op ⋙ ((Scheme.Modules.pushforward g).obj F).presheaf) where
  pt := F.presheaf.obj (op ⊤)
  ι := {
    app := fun V => F.presheaf.map
      (homOfLE (schemeConstantPoint_preimage_top g b hg V.unop.1 V.unop.2).ge).op
    naturality := by
      intro V W i
      ext s
      change F.presheaf.map _ (F.presheaf.map _ s) = F.presheaf.map _ s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl }

private def pointPushforwardStalkToGlobal (F : T.Modules) :
    ((Scheme.Modules.pushforward g).obj F).presheaf.stalk b →+ Γ(F, ⊤) :=
  (colimit.desc _ (pointPushforwardCocone g b hg F)).hom

private theorem pointPushforwardStalkToGlobal_germ (F : T.Modules) (U : B.Opens) (hb : b ∈ U)
    (s : Γ((Scheme.Modules.pushforward g).obj F, U)) :
    pointPushforwardStalkToGlobal g b hg F (((Scheme.Modules.pushforward g).obj F).presheaf.germ U b hb s) =
      F.presheaf.map (homOfLE (schemeConstantPoint_preimage_top g b hg U hb).ge).op s :=
  ConcreteCategory.congr_hom (colimit.ι_desc (pointPushforwardCocone g b hg F) (op ⟨U,hb⟩)) s

/-- Pull a germ of a sheaf on the base back to a global section on a scheme
whose underlying points all lie above the given point. -/
def schemePointPullbackStalkToGlobal (P : B.Modules) :
    P.presheaf.stalk b →+ Γ((Scheme.Modules.pullback g).obj P, ⊤) :=
  (pointPushforwardStalkToGlobal g b hg _).comp
    (schemeModuleStalkMap ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P) b).toAddMonoidHom

/-- On a germ represented on U, specialization applies the pullback unit on U
and identifies the inverse image of U with the whole source. -/
theorem schemePointPullbackStalkToGlobal_germ (P : B.Modules) (U : B.Opens)
    (hb : b ∈ U) (s : Γ(P, U)) :
    schemePointPullbackStalkToGlobal g b hg P (P.presheaf.germ U b hb s) =
      ((Scheme.Modules.pullback g).obj P).presheaf.map
        (homOfLE (schemeConstantPoint_preimage_top g b hg U hb).ge).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app (op U) s) := by
  let unitMap := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P
  exact (congrArg (pointPushforwardStalkToGlobal g b hg ((Scheme.Modules.pullback g).obj P))
    (schemeModuleStalkMap_germ unitMap b U hb s)).trans
    (pointPushforwardStalkToGlobal_germ g b hg ((Scheme.Modules.pullback g).obj P) U hb
      (unitMap.val.app (op U) s))

variable {X : Scheme.{u}} (π : X ⟶ B) (J : X.Modules)

/-- The underlying image of the chosen geometric point is b. -/
theorem schemeGeometricPointAt_apply (b : B) (t : Spec (.of (AlgebraicClosure (B.residueField b)))) :
    schemeGeometricPointAt B b t = b :=
  B.fromSpecResidueField_apply b _

/-- A germ of the relative direct image specializes canonically to an actual
global section of the geometric fibre via the degree-zero comparison map. -/
def schemeGeometricH0Specialization (b : B) :
    ((Scheme.Modules.pushforward π).obj J).presheaf.stalk b →+ Γ(schemeGeometricFibreModule π J b, ⊤) :=
  ((schemeH0BaseChangeMap π J (schemeGeometricPointAt B b)).val.app (op ⊤)).hom.toAddMonoidHom.comp
    (schemePointPullbackStalkToGlobal _ b (schemeGeometricPointAt_apply b) _)

/-- The specialization of a represented germ is the comparison applied to the
pullback of that very local section to the geometric point. -/
theorem schemeGeometricH0Specialization_germ (b : B) (U : B.Opens) (hb : b ∈ U)
    (s : Γ((Scheme.Modules.pushforward π).obj J, U)) :
    schemeGeometricH0Specialization π J b (((Scheme.Modules.pushforward π).obj J).presheaf.germ U b hb s) =
      let g := schemeGeometricPointAt B b
      let P := (Scheme.Modules.pushforward π).obj J
      (schemeH0BaseChangeMap π J g).val.app (op ⊤)
        (((Scheme.Modules.pullback g).obj P).presheaf.map
          (homOfLE (schemeConstantPoint_preimage_top g b (schemeGeometricPointAt_apply b) U hb).ge).op
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app P).val.app (op U) s)) := by
  exact congrArg ((schemeH0BaseChangeMap π J (schemeGeometricPointAt B b)).val.app (op ⊤))
    (schemePointPullbackStalkToGlobal_germ _ b (schemeGeometricPointAt_apply b)
      ((Scheme.Modules.pushforward π).obj J) U hb s)

/-- A zero canonical sheaf comparison specializes every germ to zero. -/
theorem schemeGeometricH0Specialization_eq_zero_of_baseChange_zero (b : B)
    (hz : schemeH0BaseChangeMap π J (schemeGeometricPointAt B b) = 0) :
    schemeGeometricH0Specialization π J b = 0 := by
  unfold schemeGeometricH0Specialization
  rw [hz]
  rfl

end Normalizer
