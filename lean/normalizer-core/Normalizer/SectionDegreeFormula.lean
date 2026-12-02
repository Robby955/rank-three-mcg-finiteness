import Normalizer.ProperSmoothCurveVanishing

/-! Standard degree equals the length of the actual zero scheme of a
nonzero section of a line bundle on a smooth proper integral curve. -/

noncomputable section
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
  (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type u} [Finite ι] (U : ι → X.Opens)
  [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0) (hdim : topologicalKrullDim X ≤ 1)

local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU

include hs hdim in
/-- The ordinary cohomological degree is the length of the actual section
zero scheme. All cohomological finiteness and higher vanishing are proved;
the caller supplies only the actual smooth proper integral curve, finite
line trivializations, and nonzero section. -/
theorem properSmoothCurve_section_degree_eq_length :
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    schemeCohomologicalLineDegree p L = (Module.finrank k Γ(D, ⊤) : ℤ) := by
  exact properSmoothCurve_section_degree_eq_length_of_structure_vanishing
    p L s U e hU hs hdim
    (properSmoothCurve_higherCohomology_subsingleton p hdim)

end Normalizer
