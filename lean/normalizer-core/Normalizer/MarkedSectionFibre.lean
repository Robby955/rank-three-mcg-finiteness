import Normalizer.RelativeLineCohomology
import Normalizer.CurveMapExistence
import Normalizer.ZeroIdealPullback

/-! The marked section after base change, and points outside its image. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X B T : Scheme.{u}}

/-- The section induced by a specified marking after any base change. -/
def schemeMarkedSectionBaseChange (π : X ⟶ B) (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (f : T ⟶ B) : T ⟶ pullback π f :=
  pullback.lift (f ≫ p) (𝟙 T) (by simp [Category.assoc, hp])

/-- The marked section after base change is the actual inverse-image subscheme. -/
theorem schemeMarkedSectionBaseChange_isPullback (π : X ⟶ B) (p : B ⟶ X)
    (hp : p ≫ π = 𝟙 B) (f : T ⟶ B) :
    IsPullback (schemeMarkedSectionBaseChange π p hp f) f (pullback.fst π f) p := by
  apply IsPullback.of_right (v₁₃ := f) (h₁₂ := pullback.snd π f) (h₂₂ := π)
  · simp only [schemeMarkedSectionBaseChange, pullback.lift_snd, hp]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · exact pullback.lift_fst _ _ _
  · exact (IsPullback.of_hasPullback π f).flip

/-- Set-theoretic inverse image of the original mark under an arbitrary base change. -/
theorem schemeMarkedSectionBaseChange_range (π : X ⟶ B) (p : B ⟶ X)
    (hp : p ≫ π = 𝟙 B) (f : T ⟶ B) :
    Set.range (schemeMarkedSectionBaseChange π p hp f) = (pullback.fst π f) ⁻¹' Set.range p := by
  let s := schemeMarkedSectionBaseChange_isPullback π p hp f
  rw [← Scheme.Pullback.range_fst]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨s.isoPullback.hom t, by rw [← Scheme.Hom.comp_apply, s.isoPullback_hom_fst]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨s.isoPullback.inv t, by rw [← Scheme.Hom.comp_apply, s.isoPullback_inv_fst]⟩

/-- The ideal of the marked section extends to the ideal of the induced section. -/
theorem schemeMarkedSectionBaseChange_ker (π : X ⟶ B) [IsSeparated π] (p : B ⟶ X)
    (hp : p ≫ π = 𝟙 B) (f : T ⟶ B) :
    (schemeMarkedSectionBaseChange π p hp f).ker = p.ker.comap (pullback.fst π f) := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  let s := schemeMarkedSectionBaseChange_isPullback π p hp f
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion p,
    ← Scheme.Hom.ker_comp_of_isIso s.isoPullback.hom, s.isoPullback_hom_fst]

/-- Scheme-theoretic inverse image commutes with powers of quasi-coherent ideals. -/
theorem schemeIdealSheaf_comap_pow (D : B.IdealSheafData) (f : T ⟶ B) (N : ℕ) :
    (D ^ N).comap f = (D.comap f) ^ N := by
  have localEq (x : T) : ∃ V : T.affineOpens, x ∈ V.1 ∧
      ((D ^ N).comap f).ideal V = ((D.comap f) ^ N).ideal V := by
    obtain ⟨W,hW,hxW,_⟩ := exists_isAffineOpen_mem_and_subset (X := B)
      (show f x ∈ (⊤ : B.Opens) from trivial)
    obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset (X := T)
      (show x ∈ f ⁻¹ᵁ W from hxW)
    let U : B.affineOpens := ⟨W,hW⟩
    let A : T.affineOpens := ⟨V,hV⟩
    refine ⟨A,hxV,?_⟩
    rw [schemeIdealSheaf_comap_ideal_appLE (D ^ N) f U A hVW]
    change (D.ideal U ^ N).map _ = (D.comap f).ideal A ^ N
    rw [Ideal.map_pow, schemeIdealSheaf_comap_ideal_appLE D f U A hVW]
  choose V hx he using localEq
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V
    (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩) he

/-- The N-fold thickening of the section pulls back to the N-fold thickening of the induced mark. -/
theorem schemeMarkedSectionBaseChange_ker_pow (π : X ⟶ B) [IsSeparated π] (p : B ⟶ X)
    (hp : p ≫ π = 𝟙 B) (f : T ⟶ B) (N : ℕ) :
    (p.ker ^ N).comap (pullback.fst π f) = (schemeMarkedSectionBaseChange π p hp f).ker ^ N := by
  rw [schemeIdealSheaf_comap_pow, schemeMarkedSectionBaseChange_ker π p hp f]

/-- A positive-genus proper geometric fibre contains a point outside the given mark. -/
theorem schemeGeometricFibre_exists_outside_markedSection (π : X ⟶ B) [IsProper π]
    (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (b : B) (hg : 0 < schemeGeometricFibreGenus π b) :
    ∃ x : schemeGeometricFibreAt π b, (pullback.fst π (schemeGeometricPointAt B b)) x ∉ Set.range p := by
  classical
  let f := schemeGeometricPointAt B b
  let σ := schemeMarkedSectionBaseChange π p hp f
  by_contra! hall
  have hsurj : Function.Surjective σ := fun x =>
    (schemeMarkedSectionBaseChange_range π p hp f).ge (hall x)
  have : Subsingleton (schemeGeometricFibreAt π b) := hsurj.subsingleton
  let q := schemeGeometricFibreMap π b
  let O := SheafOfModules.unit (schemeGeometricFibreAt π b).ringCatSheaf
  have : Subsingleton ((schemeModuleCohomologyGraded q O) 1) :=
    proper_dimZero_positiveCohomology_subsingleton q (topologicalKrullDim_zero_of_discreteTopology _)
      ((schemeModulesToAbelianSheaves _).obj O) 0
  have hz : schemeGeometricFibreGenus π b = 0 := Module.finrank_zero_of_subsingleton
  omega

end Normalizer
