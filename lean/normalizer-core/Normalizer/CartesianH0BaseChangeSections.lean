import Normalizer.GeometricH0Specialization
import Normalizer.PullbackRestrictionUnit

/-! The actual degree-zero base-change map agrees with ordinary pullback on sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
universe u
variable {X B T : Scheme.{u}} (π : X ⟶ B) (g : T ⟶ B)
local notation "i₁" => pullback.fst π g
local notation "q" => pullback.snd π g
local notation "PB(" f ")" => Scheme.Modules.pullback f
local notation "PF(" f ")" => Scheme.Modules.pushforward f
local notation "adj(" f ")" => Scheme.Modules.pullbackPushforwardAdjunction f

/-- Pushforward around the two sides of a pullback square is canonically identified. -/
def schemeCartesianPushforwardIso : PF(q) ⋙ PF(g) ≅ PF(i₁) ⋙ PF(π) :=
  Scheme.Modules.pushforwardComp q g ≪≫ Scheme.Modules.pushforwardCongr pullback.condition.symm ≪≫
    (Scheme.Modules.pushforwardComp i₁ π).symm


private theorem pullbackSquare_unit (J : X.Modules) :
    let P := (PF(π)).obj J
    ((adj(g)).comp (adj(q))).unit.app P ≫
      (PF(q) ⋙ PF(g)).map (schemeEvaluationPullbackIso π J g).hom ≫
      (schemeCartesianPushforwardIso π g).hom.app _ =
        ((adj(π)).comp (adj(i₁))).unit.app P := by
  let P := (PF(π)).obj J
  let G := PF(q) ⋙ PF(g)
  let F := PF(i₁ ≫ π)
  let b := (Scheme.Modules.pullbackComp q g).hom.app P
  let c := (Scheme.Modules.pullbackCongr (pullback.condition (f := π) (g := g)).symm).hom.app P
  let d := (Scheme.Modules.pullbackComp i₁ π).inv.app P
  let r := (Scheme.Modules.pushforwardComp q g).hom
  let t := (Scheme.Modules.pushforwardCongr (pullback.condition (f := π) (g := g)).symm).hom
  let w := (Scheme.Modules.pushforwardComp i₁ π).inv
  have h₁ := schemePullbackComp_hom_unit_compatibility q g P
  have h₂ := schemePullbackCongr_unit_compatibility (pullback.condition (f := π) (g := g)).symm P
  have h₃ : (adj(i₁ ≫ π)).unit.app P ≫ F.map d ≫ w.app _ = ((adj(π)).comp (adj(i₁))).unit.app P := by
    rw [← Category.assoc, ← schemePullbackComp_unit_compatibility]
    simp [w]
  change ((adj(g)).comp (adj(q))).unit.app P ≫ G.map (b ≫ c ≫ d) ≫ r.app _ ≫ t.app _ ≫ w.app _ = _
  rw [G.map_comp,G.map_comp]
  simp only [Category.assoc]
  rw [r.naturality_assoc d, r.naturality_assoc c, t.naturality_assoc d]
  change ((adj(g)).comp (adj(q))).unit.app P ≫ G.map b ≫ r.app _ = _ at h₁
  change (adj(q ≫ g)).unit.app P ≫ PF(q ≫ g).map c ≫ t.app _ = _ at h₂
  rw [← Category.assoc, ← Category.assoc, Category.assoc (((adj(g)).comp (adj(q))).unit.app P), h₁]
  rw [← Category.assoc, ← Category.assoc, Category.assoc ((adj(q ≫ g)).unit.app P), h₂]
  exact h₃

/-- The Cartesian H⁰ comparison composed with the base morphism's adjunction unit
sends a base section to its ordinary pullback to the total-space fibre. -/
theorem schemeH0BaseChangeMap_unit (J : X.Modules) :
    let P := (PF(π)).obj J
    (adj(g)).unit.app P ≫ (PF(g)).map (schemeH0BaseChangeMap π J g) ≫
        (schemeCartesianPushforwardIso π g).hom.app ((PB(i₁)).obj J) =
      (PF(π)).map ((adj(i₁)).unit.app J) := by
  let P := (PF(π)).obj J
  let e := schemeEvaluationPullbackIso π J g
  let G := PF(q) ⋙ PF(g)
  let w := (schemeCartesianPushforwardIso π g).hom
  let ε := (adj(π)).counit.app J
  have he := pullbackSquare_unit π g J
  change ((adj(g)).comp (adj(q))).unit.app P ≫ G.map e.hom ≫ w.app _ = _ at he
  dsimp only
  rw [schemeH0BaseChangeMap,Adjunction.homEquiv_unit,Functor.map_comp,Category.assoc]
  change ((adj(g)).comp (adj(q))).unit.app P ≫ G.map (e.hom ≫ (PB(i₁)).map ε) ≫ w.app _ = _
  rw [G.map_comp,Category.assoc,w.naturality (PB(i₁).map ε)]
  simp only [Functor.comp_obj]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (((adj(g)).comp (adj(q))).unit.app P), he]
  change (adj(π)).unit.app P ≫ PF(π).map ((adj(i₁)).unit.app (PB(π).obj P)) ≫
    PF(π).map (PF(i₁).map (PB(i₁).map ε)) = _
  rw [← PF(π).map_comp, (adj(i₁)).unit_naturality,PF(π).map_comp]
  exact (adj(π)).right_triangle_components_assoc _ _

/-- On each base open, the comparison takes a pulled-back direct-image section to the
ordinary pullback of the same section on its inverse image in the total space. -/
theorem schemeH0BaseChangeMap_unit_section (J : X.Modules) (U : B.Opens)
    (s : Γ((PF(π)).obj J,U)) :
    let eqU : i₁ ⁻¹ᵁ (π ⁻¹ᵁ U) = q ⁻¹ᵁ (g ⁻¹ᵁ U) :=
      congrArg (fun f : pullback π g ⟶ B => f ⁻¹ᵁ U) pullback.condition
    ((PB(i₁)).obj J).presheaf.map (eqToHom eqU).op
      ((schemeH0BaseChangeMap π J g).app (g ⁻¹ᵁ U)
        (((adj(g)).unit.app ((PF(π)).obj J)).app U s)) =
      ((adj(i₁)).unit.app J).app (π ⁻¹ᵁ U) s := by
  exact congrArg (fun f : (PF(π)).obj J ⟶ (PF(π)).obj ((PF(i₁)).obj ((PB(i₁)).obj J)) =>
    f.app U s) (schemeH0BaseChangeMap_unit π g J)

/-- The specialization of a germ, restricted to an open of the fibre, is the ordinary
pullback of its representative restricted to the corresponding total-space open. -/
theorem schemeGeometricH0Specialization_germ_restrict (J : X.Modules) (b : B) (U : B.Opens)
    (hb : b ∈ U) (V : X.Opens) (h : V ≤ π ⁻¹ᵁ U) (s : Γ((PF(π)).obj J,U)) :
    let t := schemeGeometricPointAt B b
    let i := pullback.fst π t
    let P := (PF(π)).obj J
    let M := (PB(i)).obj J
    M.presheaf.map (homOfLE (show i ⁻¹ᵁ V ≤ ⊤ from le_top)).op
      (schemeGeometricH0Specialization π J b (P.presheaf.germ U b hb s)) =
      ((adj(i)).unit.app J).app V (J.val.map (homOfLE h).op s) := by
  let t := schemeGeometricPointAt B b
  let i := pullback.fst π t
  let q₁ := pullback.snd π t
  let P := (PF(π)).obj J
  let M := (PB(i)).obj J
  let bc := schemeH0BaseChangeMap π J t
  have ht := schemeConstantPoint_preimage_top t b (schemeGeometricPointAt_apply b) U hb
  let k := (homOfLE ht.ge).op
  have hc := PresheafOfModules.naturality_apply bc.val k (((adj(t)).unit.app P).val.app (op U) s)
  have eqW : i ⁻¹ᵁ (π ⁻¹ᵁ U) = q₁ ⁻¹ᵁ (t ⁻¹ᵁ U) :=
    congrArg (fun f : pullback π t ⟶ B => f ⁻¹ᵁ U) pullback.condition
  have hu := schemeH0BaseChangeMap_unit_section π t J U s
  let h' : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ (π ⁻¹ᵁ U) := fun _ hx => h hx
  have hn := PresheafOfModules.naturality_apply ((adj(i)).unit.app J).val (homOfLE h).op s
  dsimp only
  rw [schemeGeometricH0Specialization_germ]
  change M.val.map _ (bc.val.app (op ⊤) (((PB(t)).obj P).val.map k _)) = _
  rw [hc]
  refine Eq.trans ?_ hn.symm
  let htop : q₁ ⁻¹ᵁ ⊤ ≤ q₁ ⁻¹ᵁ (t ⁻¹ᵁ U) := fun _ hx => ht.ge hx
  change M.val.map (homOfLE (show i ⁻¹ᵁ V ≤ ⊤ from le_top)).op (M.val.map (homOfLE htop).op _) =
    M.val.map (homOfLE h').op (((adj(i)).unit.app J).app (π ⁻¹ᵁ U) s)
  rw [← hu]
  let y := bc.val.app (op (t ⁻¹ᵁ U)) (((adj(t)).unit.app P).val.app (op U) s)
  change M.val.map (homOfLE (show i ⁻¹ᵁ V ≤ ⊤ from le_top)).op (M.val.map (homOfLE htop).op y) =
    M.val.map (homOfLE h').op (M.val.map (eqToHom eqW).op y)
  let j : i ⁻¹ᵁ V ≤ q₁ ⁻¹ᵁ ⊤ := fun _ _ => trivial
  exact (M.val.map_comp_apply (homOfLE htop).op (homOfLE j).op y).symm.trans
    (M.val.map_comp_apply (eqToHom eqW).op (homOfLE h').op y)

end Normalizer
