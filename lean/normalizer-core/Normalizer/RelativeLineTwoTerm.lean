import Normalizer.RelativeLineCohomology
import Normalizer.TwoTermFibreCohomology

/-! Applying a local two-term cohomology calculation to a relative degree-one line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {B X : Scheme.{u}} (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
  (J : X.Modules) (hJ : schemeLineCharts J)
  (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)

include hJ dimC in
/-- The degree of a line on an actual geometric fibre is its two cohomology
dimensions' alternating sum minus one plus the genus. -/
theorem schemeGeometricFibreLineDegree_eq_dimensions (b : B) :
    schemeGeometricFibreLineDegree π J b =
      (schemeGeometricFibreCohomologyDimension π J 0 b : ℤ) -
      schemeGeometricFibreCohomologyDimension π J 1 b - (1 - (schemeGeometricFibreGenus π b : ℤ)) := by
  let C := schemeGeometricFibreAt π b
  let q := schemeGeometricFibreMap π b
  let F := schemeGeometricFibreModule π J b
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral (f := π) (schemeGeometricPointAt B b)
    (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) (.of_hasPullback _ _)
  let := schemeModuleCohomologyModule q O 0
  let := schemeModuleCohomologyModule q O 1
  let := schemeModuleCohomologyModule q F 0
  let := schemeModuleCohomologyModule q F 1
  obtain ⟨f₀,f₁,fv⟩ := properSmoothCurve_line_finiteCurveCohomology q (dimC b) F
    (schemePullback_lineCharts _ J hJ)
  obtain ⟨o₀,o₁,ov⟩ := properSmoothCurve_unit_finiteCurveCohomology q (dimC b)
  change schemeModuleCohomologyEuler q F - schemeModuleCohomologyEuler q O = _
  rw [schemeModuleCohomologyEuler_eq_zero_sub_one q F f₀ f₁ fv,
    schemeModuleCohomologyEuler_eq_zero_sub_one q O o₀ o₁ ov, properScheme_structureH0_finrank q]
  rfl

include hJ dimC in
/-- A local two-term matrix model for the specified line suffices for degree
constancy in a fixed-genus family. -/
theorem properSmoothFamily_lineDegree_locallyConstant_of_twoTerm
    {g : ℕ} (genus : ∀ b : B, schemeGeometricFibreGenus π b = g)
    (model : schemeHasTwoTermFibreModel B (schemeGeometricFibreCohomologyDimension π J 0)
      (schemeGeometricFibreCohomologyDimension π J 1)) :
    IsLocallyConstant (schemeGeometricFibreLineDegree π J) := by
  have eq : schemeGeometricFibreLineDegree π J = fun b =>
      (schemeGeometricFibreCohomologyDimension π J 0 b : ℤ) - schemeGeometricFibreCohomologyDimension π J 1 b -
        (1 - (g : ℤ)) := by
    funext b
    rw [schemeGeometricFibreLineDegree_eq_dimensions π J hJ dimC b, genus]
  rw [eq]
  exact (schemeTwoTermFibreModel_semicontinuity model).2.2.sub (IsLocallyConstant.const (1 - (g : ℤ)))

include hJ dimC in
/-- A generically effective degree-one line on a positive fixed-genus family
has H⁰ of dimension one and H¹ of dimension g−1 on every geometric fibre,
as soon as local matrices compute its two actual cohomology dimensions. -/
theorem properSmoothFamily_degreeOneCohomology_of_twoTerm [IsIntegral B]
    {g : ℕ} (hg : 0 < g) (genus : ∀ b : B, schemeGeometricFibreGenus π b = g)
    (model : schemeHasTwoTermFibreModel B (schemeGeometricFibreCohomologyDimension π J 0)
      (schemeGeometricFibreCohomologyDimension π J 1))
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0)
    (b : B) :
    schemeGeometricFibreCohomologyDimension π J 0 b = 1 ∧
      schemeGeometricFibreCohomologyDimension π J 1 b + 1 = g := by
  have h := properSmoothFamily_effectiveDegreeOneLine_geometricFibreCohomology π J hJ dimC
    (fun y => by rw [genus]; exact hg) (schemeTwoTermFibreModel_semicontinuity model).1
    (properSmoothFamily_lineDegree_locallyConstant_of_twoTerm π J hJ dimC genus model) degree effective b
  exact ⟨h.1,h.2.trans (genus b)⟩

end Normalizer
