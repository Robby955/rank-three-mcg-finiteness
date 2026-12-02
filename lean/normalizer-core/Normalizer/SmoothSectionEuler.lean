import Normalizer.SectionEulerBalance
import Normalizer.SmoothLineH1Finite

/-! The numerical section-length identity on smooth proper integral curves.
Absolute low-degree finiteness is derived from geometry. This file does not
identify the full Euler sum without a higher-cohomology support theorem. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
  (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type v} [Finite ι] (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0) (hdim : topologicalKrullDim X ≤ 1)

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "H⁰(" M ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) M) 0
local notation "H¹(" M ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) M) 1
local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU

include hs hdim in
/-- The actual zero-scheme length is the numerical h⁰−h¹ difference, with
all low-degree finiteness derived from smooth proper geometry. -/
theorem properSmoothCurve_section_euler01_difference :
    letI := schemeModuleCohomologyModule p O 0
    letI := schemeModuleCohomologyModule p L 0
    letI := schemeModuleCohomologyModule p O 1
    letI := schemeModuleCohomologyModule p L 1
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    ((Module.finrank k (H⁰(L)) : ℤ) - Module.finrank k (H¹(L))) -
      ((Module.finrank k (H⁰(O)) : ℤ) - Module.finrank k (H¹(O))) =
        (Module.finrank k Γ(D, ⊤) : ℤ) := by
  have hf := properSmoothCurve_line_lowCohomology_finite_of_section p L s U e hU hs hdim
  exact properCurve_section_euler01_difference p L s U e hU hs hdim hf.2.1

include hs hdim in
/-- Two nonzero sections of the same actual line have zero schemes of the
same function-algebra length. Neither degree nor higher vanishing is used. -/
theorem properSmoothCurve_section_zero_length_eq (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    let Dt := schemeSectionZeroScheme (schemeSectionDualEvaluation L t)
      U (fun a => schemeDualLineFrameIso L (e a)) hU
    let iDt := schemeSectionZeroSchemeι (schemeSectionDualEvaluation L t)
      U (fun a => schemeDualLineFrameIso L (e a)) hU
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    letI := schemeGlobalFunctionsAlgebra (iDt ≫ p)
    Module.finrank k Γ(D, ⊤) = Module.finrank k Γ(Dt, ⊤) := by
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p L 0
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p L 1
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  let := schemeGlobalFunctionsAlgebra
    (schemeSectionZeroSchemeι (schemeSectionDualEvaluation L t)
      U (fun a => schemeDualLineFrameIso L (e a)) hU ≫ p)
  have hslen := properSmoothCurve_section_euler01_difference p L s U e hU hs hdim
  have htlen := properSmoothCurve_section_euler01_difference p L t U e hU ht hdim
  omega

end Normalizer
