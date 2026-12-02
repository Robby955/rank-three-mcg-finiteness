import Normalizer.SectionDegreeFormula
import Normalizer.ScalarDivisorCohomology

/-! Applications of cohomological degree to a specified section on a smooth proper curve. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
  (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type u} [Finite ι] (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0) (hdim : topologicalKrullDim X ≤ 1)

local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU

include hs hdim in
/-- The degree is positive precisely when the specified section has a zero. -/
theorem properSmoothCurve_section_degree_pos_iff :
    0 < schemeCohomologicalLineDegree p L ↔ Nonempty D := by
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  have := schemeSectionZeroScheme_isFinite_of_ne_zero L s U hU e hs p hdim
  rw [properSmoothCurve_section_degree_eq_length p L s U e hU hs hdim]
  constructor
  · intro h
    by_contra! he
    have hz := (finiteScheme_globalFunctions_finrank_eq_zero_iff (iD ≫ p)).2 he
    omega
  · intro h
    exact_mod_cast finiteScheme_globalFunctions_finrank_pos (iD ≫ p)

include U e hU hs hdim in
/-- A prescribed section with a nonunit local equation germ forces positive degree. -/
theorem properSmoothCurve_section_degree_pos_of_vanishing (a : ι)
    (V : X.Opens) (h : V ≤ U a) (x : X) (hx : x ∈ V)
    (hz : ¬ IsUnit (X.presheaf.germ V x hx (sectionLocalEquation L s (e a) V h))) :
    0 < schemeCohomologicalLineDegree p L :=
  (properSmoothCurve_section_degree_pos_iff p L s U e hU hs hdim).2
    (schemeSectionZeroScheme_nonempty_of_nonunit L s U hU e a V h x hx hz)

include hU hs hdim in
/-- At degree zero (or nonpositive degree), every local equation of this section is a unit
at each point of its chart. -/
theorem properSmoothCurve_section_unit_of_degree_nonpos
    (hdeg : schemeCohomologicalLineDegree p L ≤ 0)
    (a : ι) (V : X.Opens) (h : V ≤ U a) (x : X) (hx : x ∈ V) :
    IsUnit (X.presheaf.germ V x hx (sectionLocalEquation L s (e a) V h)) := by
  by_contra hz
  exact (not_lt_of_ge hdeg)
    (properSmoothCurve_section_degree_pos_of_vanishing p L s U e hU hs hdim a V h x hx hz)

include hs hdim in
/-- Positive integral degree supplies both geometric inputs for the length-based
cohomology and matrix theorems, including for a nonreduced zero scheme. -/
theorem properSmoothCurve_section_length_of_positive_degree {d : ℕ} (hd : 0 < d)
    (hdeg : schemeCohomologicalLineDegree p L = (d : ℤ)) :
    let := schemeGlobalFunctionsAlgebra (iD ≫ p)
    Nonempty D ∧ Module.finrank k Γ(D, ⊤) = d := by
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  constructor
  · apply (properSmoothCurve_section_degree_pos_iff p L s U e hU hs hdim).1
    rw [hdeg]
    exact_mod_cast hd
  · exact_mod_cast (properSmoothCurve_section_degree_eq_length p L s U e hU hs hdim).symm.trans hdeg

local notation "f" => schemeModuleCohomologyMap p (schemeSectionDualEvaluation L s) 1
local notation "O" => SheafOfModules.unit X.ringCatSheaf

include U e hU hs hdim in
/-- At degree one, evaluation against this section is injective on H¹. -/
theorem properSmoothCurve_sectionScalarH1_injective_of_degree_one
    (hdeg : schemeCohomologicalLineDegree p L = 1) :
    letI := schemeModuleCohomologyModule p (schemeDualSheaf L) 1
    letI := schemeModuleCohomologyModule p O 1
    Function.Injective f := by
  obtain ⟨hD, hlen⟩ := properSmoothCurve_section_length_of_positive_degree
    p L s U e hU hs hdim (d := 1) (by decide) hdeg
  exact properCurve_sectionScalarH1_injective_of_length_one p L s U e hU hs hdim hlen

include U e hU hs hdim in
/-- At degree two, the kernel of the same evaluation map on H¹ has dimension one. -/
theorem properSmoothCurve_sectionScalarH1_kernel_finrank_of_degree_two
    (hdeg : schemeCohomologicalLineDegree p L = 2) :
    letI := schemeModuleCohomologyModule p (schemeDualSheaf L) 1
    letI := schemeModuleCohomologyModule p O 1
    Module.finrank k (f).ker = 1 := by
  obtain ⟨hD, hlen⟩ := properSmoothCurve_section_length_of_positive_degree
    p L s U e hU hs hdim (d := 2) (by decide) hdeg
  exact properCurve_sectionScalarH1_kernel_finrank_of_length_two p L s U e hU hs hdim hlen

section Determinant
variable (H : X.Modules) (n : ℕ) (t : Fin n → Γ(H, ⊤))
  {J : Type u} [Fintype J] (j : J ≃ Fin n)
  (frame : ∀ a, (schemeTrivialBundle X J).over (U a) ≅ H.over (U a))
  (hind : LinearIndependent X.functionField
    (fun i ↦ H.presheaf.germ ⊤ (genericPoint X) (by trivial) (t i)))

include hU hdim hind in
/-- The determinant of the original generically independent family has a unit germ
at every point if its exterior line has nonpositive degree. -/
theorem properSmoothCurve_determinant_unit_of_degree_nonpos
    (hdeg : schemeCohomologicalLineDegree p (schemeExteriorSheaf H n) ≤ 0)
    (a : ι) (V : X.Opens) (h : V ≤ U a) (x : X) (hx : x ∈ V) :
    IsUnit (X.presheaf.germ V x hx (sectionLocalEquation (schemeExteriorSheaf H n)
      (schemeExteriorGlobalSection H n t) (bundleTopExteriorSheafIsoOver j (frame a)) V h)) :=
  properSmoothCurve_section_unit_of_degree_nonpos p _ _ U
    (fun i ↦ bundleTopExteriorSheafIsoOver j (frame i)) hU
    (schemeExteriorGlobalSection_ne_zero H n t hind) hdim hdeg a V h x hx

end Determinant
end Normalizer
