import Normalizer.SectionDegreeFormula
import Normalizer.SchemeGenericEvaluation
import Normalizer.SectionZeroIdealAffine

/-! Ratios of sections of a line bundle and the low-degree section bound on a curve. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

/-- Multiplication by the rational function carries the ideal of D into regular
functions on an affine neighborhood of every point. This retains multiplicities. -/
def schemePolesBoundedBy (f : X.functionField) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (V : X.affineOpens) (hx : x ∈ V.1), ∀ a ∈ D.ideal V,
    let g := X.presheaf.germ V.1 (genericPoint X) ((genericPoint_specializes x).mem_open V.1.isOpen hx)
    ∃ b : Γ(X, V.1), g b = f * g a

/-- Functions bounded by a finite subscheme of length at most n are constant.
Length is the dimension of the finite scheme's algebra over the base field. -/
def schemeNoPoleFunctionOfLengthLE (p : X ⟶ Spec (.of k)) (n : ℕ) : Prop :=
  ∀ (D : X.IdealSheafData) (f : X.functionField), IsFinite (D.subschemeι ≫ p) →
    (letI := schemeGlobalFunctionsAlgebra (D.subschemeι ≫ p)
     Module.finrank k Γ(D.subscheme, ⊤) ≤ n) →
    schemePolesBoundedBy f D → ∃ c : k, f = schemeFunctionFieldConstantMap p c

/-- The polar-divisor formulation excluding functions of degree one or two. -/
def schemeNoSmallPoleFunction (p : X ⟶ Spec (.of k)) : Prop :=
  schemeNoPoleFunctionOfLengthLE p 2

variable (L : X.Modules)
  (hlocal : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ L.over U))
local notation "η" => genericPoint X

include hlocal in
/-- A nonzero global section gives a denominator for every global section
in the actual one-dimensional generic stalk. -/
theorem lineSheaf_exists_sectionRatio (s t : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ f : X.functionField, L.presheaf.germ ⊤ η trivial t = f • L.presheaf.germ ⊤ η trivial s := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hlocal η
  let coord := (schemeLocalStalkEquiv e.symm η hU).trans (schemeUnitStalkEquiv η)
  have h := (lineSheaf_genericGerm_ne_zero_iff L hlocal s).2 hs
  have hd : coord (L.presheaf.germ ⊤ η trivial s) ≠ 0 := fun hz => h (coord.map_eq_zero_iff.mp hz)
  refine ⟨coord (L.presheaf.germ ⊤ η trivial t) / coord (L.presheaf.germ ⊤ η trivial s),
    coord.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]

private theorem chartCoord_germ (s : Γ(L, ⊤)) {U V : X.Opens} (h : V ≤ U)
    (hx : η ∈ V) (e : (SheafOfModules.unit X.ringCatSheaf).over U ≅ L.over U) :
    ((schemeLocalStalkEquiv e.symm η (h hx)).trans (schemeUnitStalkEquiv η))
      (L.presheaf.germ ⊤ η trivial s) = X.presheaf.germ V η hx (sectionLocalEquation L s e V h) := by
  have hg := schemeLocalStalkEquiv_germ e.symm η (h hx) V h hx
    (L.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s)
  rw [TopCat.Presheaf.germ_res_apply] at hg
  rw [LinearEquiv.trans_apply, hg, schemeUnitStalkEquiv_germ]
  rfl

/-- The ratio has poles bounded by the actual zero scheme of its denominator,
including the order of vanishing at each point. -/
theorem lineSheaf_sectionRatio_polesBounded (s t : Γ(L, ⊤)) (f : X.functionField)
    (hf : L.presheaf.germ ⊤ η trivial t = f • L.presheaf.germ ⊤ η trivial s)
    {ι : Type u} [Finite ι] (U : ι → X.Opens) [∀ i, QuasiCompact (U i).ι]
    (e : ∀ i, (SheafOfModules.unit X.ringCatSheaf).over (U i) ≅ L.over (U i))
    (hU : iSup U = ⊤) : schemePolesBoundedBy f
      (schemeSectionZeroIdeal (schemeSectionDualEvaluation L s) U (fun i => schemeDualLineFrameIso L (e i)) hU) := by
  intro x
  have hx : x ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨V, hV, hxV, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) hi
  refine ⟨⟨V, hV⟩, hxV, ?_⟩
  intro a ha
  rw [schemeSectionZeroIdeal_ideal_of_le _ _ _ _ i _ hsub,
    schemeSectionDualEvaluation_imageIdeal L s (e i) V hsub, Ideal.mem_span_singleton] at ha
  obtain ⟨d, rfl⟩ := ha
  let hη := (genericPoint_specializes x).mem_open V.isOpen hxV
  let coord := (schemeLocalStalkEquiv (e i).symm η (hsub hη)).trans (schemeUnitStalkEquiv η)
  have heq := congrArg coord hf
  rw [map_smul, smul_eq_mul] at heq
  change _ = f * _ at heq
  dsimp only [coord] at heq
  rw [chartCoord_germ L t hsub hη, chartCoord_germ L s hsub hη] at heq
  exact ⟨sectionLocalEquation L t (e i) V hsub * d, by
    dsimp only; rw [map_mul, map_mul, heq, mul_assoc]⟩

include hlocal in
/-- On a smooth proper integral curve satisfying the pole condition, every
line bundle of cohomological degree at most n has at most one section
up to base-field scalars. -/
theorem properSmoothCurve_lineSections_finrank_le_one_of_pole_bound
    [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hdim : topologicalKrullDim X ≤ 1) (n : ℕ) (hgon : schemeNoPoleFunctionOfLengthLE p n)
    (hdeg : schemeCohomologicalLineDegree p L ≤ n) :
    letI := schemeGlobalSectionsModuleOfMorphism p L
    Module.finrank k Γ(L, ⊤) ≤ 1 := by
  classical
  let := schemeGlobalSectionsModuleOfMorphism p L
  have := properCurve_lineSections_finite_of_lineCharts L p hlocal hdim
  apply finrank_le_one_iff.mpr
  by_cases hex : ∃ s : Γ(L, ⊤), s ≠ 0
  · obtain ⟨s, hs⟩ := hex
    refine ⟨s, fun t => ?_⟩
    obtain ⟨f, hf⟩ := lineSheaf_exists_sectionRatio L hlocal s t hs
    have := properScheme_isNoetherian_overField p
    obtain ⟨_, V, hV, ⟨frame⟩⟩ := exists_finite_lineCharts L hlocal
    have hfin := schemeSectionZeroScheme_isFinite_of_ne_zero L s V hV frame hs p hdim
    have hlen := properSmoothCurve_section_degree_eq_length p L s V frame hV hs hdim
    have hp := lineSheaf_sectionRatio_polesBounded L s t f hf V frame hV
    obtain ⟨c, rfl⟩ := hgon _ f hfin (by exact_mod_cast hlen ▸ hdeg) hp
    refine ⟨c, lineSheaf_genericGerm_injective L hlocal ?_⟩
    exact (schemeModule_germ_smul L η ⊤ trivial (schemeConstantMap p c) s).trans hf.symm
  · exact ⟨0, fun t => ⟨0, by rw [smul_zero]; exact (not_not.mp fun h => hex ⟨t, h⟩).symm⟩⟩

include hlocal in
/-- The degree-two specialization for curves without small pole functions. -/
theorem properSmoothCurve_lineSections_finrank_le_one_of_small_degree
    [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hdim : topologicalKrullDim X ≤ 1) (hgon : schemeNoSmallPoleFunction p)
    (hdeg : schemeCohomologicalLineDegree p L ≤ 2) :
    letI := schemeGlobalSectionsModuleOfMorphism p L
    Module.finrank k Γ(L, ⊤) ≤ 1 :=
  properSmoothCurve_lineSections_finrank_le_one_of_pole_bound L hlocal p hdim 2 hgon hdeg

end Normalizer
