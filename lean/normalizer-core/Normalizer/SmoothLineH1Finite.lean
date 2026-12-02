import Normalizer.CurveMapExistence
import Normalizer.SectionCohomologyDimension

/-! Absolute low-degree cohomology finiteness for an actual line with a
nonzero section on a proper smooth integral curve. The structure-sheaf
finiteness and actual section-map surjectivity discharge the H¹ premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u v

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
  (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type v} [Finite ι] (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0) (hdim : topologicalKrullDim X ≤ 1)

include U e hU hs hdim in
/-- A nonzero section transfers the proved absolute structure-sheaf H¹
finiteness to the actual line bundle, preserving the original field action. -/
theorem properSmoothCurve_lineH1_finite_of_section :
    letI := schemeModuleCohomologyModule p L 1
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 1) := by
  let := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
  let := schemeModuleCohomologyModule p L 1
  exact (schemeSectionLineH1_finite_iff p L s U e hU hs hdim).mp
    (properSmoothCurve_unit_H1_finite p hdim)

include U e hU hs hdim in
/-- All four low-degree spaces in the actual section Euler balance are
finite. No absolute cohomology-finiteness premise is supplied. -/
theorem properSmoothCurve_line_lowCohomology_finite_of_section [IsAlgClosed k] :
    letI := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 0
    letI := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
    letI := schemeModuleCohomologyModule p L 0
    letI := schemeModuleCohomologyModule p L 1
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
      (SheafOfModules.unit X.ringCatSheaf)) 0) ∧
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
      (SheafOfModules.unit X.ringCatSheaf)) 1) ∧
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 0) ∧
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 1) := by
  let := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 0
  let := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
  let := schemeModuleCohomologyModule p L 0
  let := schemeModuleCohomologyModule p L 1
  have hlocal : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ L.over V) := by
    intro x
    have hx : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact ⟨U a, ha, ⟨e a⟩⟩
  have hOlocal : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅
        (SheafOfModules.unit X.ringCatSheaf).over V) :=
    fun x => ⟨⊤, by trivial, ⟨Iso.refl _⟩⟩
  exact ⟨properCurve_lineH0_finite_of_lineCharts
      (SheafOfModules.unit X.ringCatSheaf) p hOlocal hdim,
    properSmoothCurve_unit_H1_finite p hdim,
    properCurve_lineH0_finite_of_lineCharts L p hlocal hdim,
    properSmoothCurve_lineH1_finite_of_section p L s U e hU hs hdim⟩

end Normalizer
