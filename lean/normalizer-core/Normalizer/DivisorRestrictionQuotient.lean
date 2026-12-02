import Normalizer.LineMorphismZero
import Normalizer.SectionLineExact

/-! Restriction to the zero subscheme of a morphism between two line bundles. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
variable {X : Scheme.{u}} {A L : X.Modules}
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- The closed-immersion adjunction unit restricts a sheaf to the divisor
and pushes it back to the ambient scheme. -/
abbrev schemeDivisorRestriction (D : X.IdealSheafData) (L : X.Modules) :
    L ⟶ (Scheme.Modules.pushforward D.subschemeι).obj ((Scheme.Modules.pullback D.subschemeι).obj L) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (D).subschemeι).unit.app L

private theorem coefficient_square (φ : A ⟶ L) {W : X.Opens}
    (a : (O).over W ≅ A.over W) (b : (O).over W ≅ L.over W) :
    let F := moduleHomSheaf A L rc
    let s := schemeLineMorphismSection φ
    let e := b ≪≫ (schemeModuleHomFrameIso A L rc a).symm
    φ.over W ≫ b.inv =
      (a.symm ≪≫ schemeDualLineFrameIso F e).hom ≫ (schemeSectionDualEvaluation F s).over W := by
  dsimp only
  apply (cancel_epi a.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let e := b ≪≫ (schemeModuleHomFrameIso A L rc a).symm
  let h : V.unop.left ≤ W := leOfHom V.unop.hom
  change schemeLineMorphismCoefficient φ a b V.unop.left h =
    (schemeSectionDualEvaluation _ (schemeLineMorphismSection φ)).val.app (op V.unop.left)
      (moduleLineFrameAt _ (schemeDualLineFrameIso _ e) V.unop.left h 1)
  rw [schemeSectionDualEvaluation_frame_one]
  exact (schemeLineMorphismSection_equation φ a b V.unop.left h).symm

variable [IsNoetherian X] (φ : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L)
local notation "D" => schemeLineMorphismZeroIdeal φ hA hL
local notation "q" => schemeDivisorRestriction D L

private theorem restriction_stalk (x : X) :
    Function.Surjective (schemeModuleStalkMap q x) ∧
    LinearMap.ker (schemeModuleStalkMap q x) = LinearMap.range (schemeModuleStalkMap φ x) := by
  let F := moduleHomSheaf A L rc
  let s := schemeLineMorphismSection φ
  let ψ := schemeSectionDualEvaluation F s
  have scalar : LinearMap.ker (schemeModuleStalkMap (closedSubschemeStructureMap D) x) =
      LinearMap.range (schemeModuleStalkMap ψ x) := by
    unfold schemeLineMorphismZeroIdeal
    apply schemeSectionZeroQuotient_stalk_ker_eq_range
  obtain ⟨U, hxU, ⟨ea⟩⟩ := hA x
  obtain ⟨V, hxV, ⟨eb⟩⟩ := hL x
  let W := U ⊓ V
  have hx : x ∈ W := ⟨hxU, hxV⟩
  let a := schemeLineChartRestrict (inf_le_left : W ≤ U) ea
  let b := schemeLineChartRestrict (inf_le_right : W ≤ V) eb
  let c := schemeLineRestrictionComparison (D).subschemeι L W b
  let e := b ≪≫ (schemeModuleHomFrameIso A L rc a).symm
  let α := schemeLocalStalkEquiv (a.symm ≪≫ schemeDualLineFrameIso F e) x hx
  let β := schemeLocalStalkEquiv b.symm x hx
  let γ := schemeLocalStalkEquiv c x hx
  have hleft (v) : β (schemeModuleStalkMap φ x v) = schemeModuleStalkMap ψ x (α v) :=
    schemeLocalStalkMap_square _ _ _ _ (coefficient_square φ a b) x hx v
  have hq : (q).over W ≫ c.hom = b.inv ≫ (closedSubschemeStructureMap D).over W := by
    apply (cancel_epi b.hom).mp
    simpa only [closedSubschemeStructureMap, schemeDivisorRestriction, SheafOfModules.Hom.over,
      Category.assoc, Iso.hom_inv_id_assoc] using
      schemeLineRestrictionComparison_unit_compatibility (D).subschemeι L W b
  have hright (w) : γ (schemeModuleStalkMap q x w) =
      schemeModuleStalkMap (closedSubschemeStructureMap D) x (β w) :=
    schemeLocalStalkMap_square _ _ _ _ hq x hx w
  constructor
  · intro z
    obtain ⟨w, hw⟩ := closedSubschemeStructureMap_stalk_surjective D x (γ z)
    refine ⟨β.symm w, γ.injective ?_⟩
    rw [hright, LinearEquiv.apply_symm_apply, hw]
  · ext w
    constructor
    · intro hw
      have hmem : β w ∈ LinearMap.ker (schemeModuleStalkMap (closedSubschemeStructureMap D) x) := by
        change _ = 0
        rw [← hright, show schemeModuleStalkMap q x w = 0 from hw, map_zero]
      obtain ⟨v, hv⟩ := scalar ▸ hmem
      refine ⟨α.symm v, β.injective ?_⟩
      rw [hleft, LinearEquiv.apply_symm_apply, hv]
    · rintro ⟨v, rfl⟩
      have hmem : schemeModuleStalkMap ψ x (α v) ∈ LinearMap.range (schemeModuleStalkMap ψ x) :=
        ⟨_, rfl⟩
      apply γ.injective
      rw [hright, hleft, map_zero]
      rw [← scalar] at hmem
      exact hmem

/-- A map between line bundles followed by restriction to its zero subscheme vanishes. -/
theorem schemeLineMorphism_comp_divisorRestriction : φ ≫ q = 0 := by
  let Q := (Scheme.Modules.pushforward (D).subschemeι).obj ((Scheme.Modules.pullback (D).subschemeι).obj L)
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro v
  change (q).app W (φ.app W v) = (0 : Γ(Q,W))
  apply TopCat.Presheaf.section_ext ⟨Q.presheaf, Q.isSheaf⟩ W _ 0
  intro x hx
  have h : schemeModuleStalkMap φ x (A.presheaf.germ W x hx v) ∈ LinearMap.range (schemeModuleStalkMap φ x) :=
    ⟨_, rfl⟩
  rw [← (restriction_stalk φ hA hL x).2] at h
  change schemeModuleStalkMap q x (schemeModuleStalkMap φ x (A.presheaf.germ W x hx v)) = 0 at h
  rw [schemeModuleStalkMap_germ φ x W hx v,
    schemeModuleStalkMap_germ q x W hx (φ.app W v)] at h
  simpa only [map_zero] using h

/-- The cokernel of a map of line bundles is the pushforward of its target
restricted to its scheme-theoretic zero subscheme. -/
def schemeLineMorphismRestrictionCokernelIso :
    cokernel φ ≅ (Scheme.Modules.pushforward (D).subschemeι).obj ((Scheme.Modules.pullback (D).subschemeι).obj L) :=
  sheafCokernelComparisonIso φ q (schemeLineMorphism_comp_divisorRestriction φ hA hL)
    (fun x => (restriction_stalk φ hA hL x).1) (fun x => (restriction_stalk φ hA hL x).2)

/-- The cokernel comparison carries the quotient projection to the restriction unit. -/
theorem schemeLineMorphismRestrictionCokernelIso_π_hom :
    cokernel.π φ ≫ (schemeLineMorphismRestrictionCokernelIso φ hA hL).hom = q :=
  sheafCokernelComparisonIso_π_hom φ q (schemeLineMorphism_comp_divisorRestriction φ hA hL)
    (fun x => (restriction_stalk φ hA hL x).1) (fun x => (restriction_stalk φ hA hL x).2)

/-- The sequence with actual restriction to a prescribed divisor whose ideal
is the zero ideal of the line map. -/
def schemeLineMorphismDivisorComplex (Z : X.IdealSheafData) (hZ : D = Z) : ShortComplex X.Modules :=
  ShortComplex.mk φ (schemeDivisorRestriction Z L) (hZ ▸ schemeLineMorphism_comp_divisorRestriction φ hA hL)

/-- The identification of the third terms gives an isomorphism of short
complexes, including the differential into the restriction. -/
def schemeLineMorphismDivisorComplexIso (Z : X.IdealSheafData) (hZ : D = Z) :
    ShortComplex.cokernelSequence φ ≅ schemeLineMorphismDivisorComplex φ hA hL Z hZ := by
  subst Z
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (schemeLineMorphismRestrictionCokernelIso φ hA hL)
    (by simp [schemeLineMorphismDivisorComplex])
    (by simpa [schemeLineMorphismDivisorComplex] using
      (schemeLineMorphismRestrictionCokernelIso_π_hom φ hA hL).symm)

end Normalizer
