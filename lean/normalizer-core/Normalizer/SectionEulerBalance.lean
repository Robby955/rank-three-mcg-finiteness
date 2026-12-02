import Normalizer.SectionCohomologyDimension

/-! Numerical degree-zero/one balance for the actual section sequence.
The only additional finiteness input is actual H¹(O_X). This is a truncated
cohomology identity; it does not identify an established line-bundle degree. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
universe u v

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type v} [Finite ι] (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0)
  [IsAlgClosed k] [IsProper p] (hdim : topologicalKrullDim X ≤ 1)

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "H⁰(" M ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) M) 0
local notation "H¹(" M ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) M) 1
local notation "f" => schemeModuleCohomologyMap p (schemeSectionHom L s) 1
local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU

include hs hdim in
/-- Actual H¹ finiteness turns the section-sequence kernel identity into
an equality of natural-number dimensions. The empty zero scheme is allowed. -/
theorem properCurve_section_euler01_balance
    (hfinite :
      letI := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
      Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
        (SheafOfModules.unit X.ringCatSheaf)) 1)) :
    letI := schemeModuleCohomologyModule p O 0
    letI := schemeModuleCohomologyModule p L 0
    letI := schemeModuleCohomologyModule p O 1
    letI := schemeModuleCohomologyModule p L 1
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    Module.finrank k (H⁰(L)) + Module.finrank k (H¹(O)) =
      Module.finrank k (H⁰(O)) + Module.finrank k (H¹(L)) +
        Module.finrank k Γ(D, ⊤) := by
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p L 0
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p L 1
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  let : Module.Finite k (H¹(O)) := hfinite
  have hsurj : Function.Surjective f :=
    schemeSectionLine_H1_surjective L s U e hU hs p hdim
  have hrank := (f).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  have hbalance := properCurve_sectionH0_add_H1_kernel_finrank p L s U e hU hs hdim
  have hconstants := properScheme_structureH0_finrank p
  omega

include hs hdim in
/-- The difference of actual h⁰−h¹ values equals the function-algebra
dimension of the specified section's actual zero scheme. No higher
cohomology vanishing or Euler/degree comparison is asserted. -/
theorem properCurve_section_euler01_difference
    (hfinite :
      letI := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
      Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
        (SheafOfModules.unit X.ringCatSheaf)) 1)) :
    letI := schemeModuleCohomologyModule p O 0
    letI := schemeModuleCohomologyModule p L 0
    letI := schemeModuleCohomologyModule p O 1
    letI := schemeModuleCohomologyModule p L 1
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    ((Module.finrank k (H⁰(L)) : ℤ) - Module.finrank k (H¹(L))) -
      ((Module.finrank k (H⁰(O)) : ℤ) - Module.finrank k (H¹(O))) =
        (Module.finrank k Γ(D, ⊤) : ℤ) := by
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p L 0
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p L 1
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  have hb := properCurve_section_euler01_balance p L s U e hU hs hdim hfinite
  omega

end Normalizer
