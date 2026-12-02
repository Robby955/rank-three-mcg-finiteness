import Normalizer.SmoothSectionEuler
import Normalizer.CurveEulerSupport

/-! The standard cohomological degree expression and the actual section
zero-scheme length. Geometric higher vanishing of the structure sheaf is
still an explicit input, so this is a conditional degree-to-length bridge. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (L : X.Modules)

/-- The section-independent expression χ(L)−χ(O) used for line degree.
Its geometric interpretation requires finite cohomology with finite support;
the conditional theorem below supplies those facts under its stated input.
The formula is Stacks Definition 33.44.1, not a definition from section length. -/
def schemeCohomologicalLineDegree : ℤ :=
  schemeModuleCohomologyEuler p L -
    schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf)

variable [IsIntegral X] [IsAlgClosed k] [IsProper p] [Smooth p]
  (s : Γ(L, ⊤)) {ι : Type u} [Finite ι]
  (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0) (hdim : topologicalKrullDim X ≤ 1)

local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU

include hs hdim in
/-- Degree equals the actual zero-scheme function length once higher
structure-sheaf vanishing is supplied. All low-degree finiteness and the
corresponding higher vanishing for L are derived; empty D is included. -/
theorem properSmoothCurve_section_degree_eq_length_of_structure_vanishing
    (higherO : ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
        (SheafOfModules.unit X.ringCatSheaf)) n)) :
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    schemeCohomologicalLineDegree p L = (Module.finrank k Γ(D, ⊤) : ℤ) := by
  have hf := properSmoothCurve_line_lowCohomology_finite_of_section p L s U e hU hs hdim
  have higherL := schemeSectionLine_higher_vanishing_of_structure p L s U e hU hs hdim higherO
  rw [schemeCohomologicalLineDegree,
    schemeModuleCohomologyEuler_eq_zero_sub_one p L hf.2.2.1 hf.2.2.2 higherL,
    schemeModuleCohomologyEuler_eq_zero_sub_one p (SheafOfModules.unit X.ringCatSheaf)
      hf.1 hf.2.1 higherO]
  exact properSmoothCurve_section_euler01_difference p L s U e hU hs hdim

end Normalizer
