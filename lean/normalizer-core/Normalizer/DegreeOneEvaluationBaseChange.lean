import Normalizer.GeometricFibreLineFrame
import Normalizer.FibreEvaluationComparison
import Normalizer.LineMorphismZeroPullback
import Normalizer.RelativeHodgeSection

/-! The degree-one evaluation divisor from the actual base-change morphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {X B : Scheme.{u}}
local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- A nonzero map from a trivialized line to a degree-one line on a smooth
proper integral curve cuts out a single reduced rational point. -/
theorem properSmoothCurve_lineMorphismZero_isIso [IsIntegral X] [IsNoetherian X]
    {k : Type u} [Field k] [IsAlgClosed k] (q : X ⟶ Spec (.of k)) [IsProper q] [Smooth q]
    (dimC : topologicalKrullDim X ≤ 1) {A J : X.Modules} (α : A ⟶ J)
    (hA : schemeLineCharts A) (hJ : schemeLineCharts J) (e : O ≅ A)
    (nonzero : α ≠ 0) (degree : schemeCohomologicalLineDegree q J = 1) :
    IsIso ((schemeLineMorphismZeroIdeal α hA hJ).subschemeι ≫ q) := by
  let H := moduleHomSheaf A J rc
  let s := schemeLineMorphismSection α
  have hs : s ≠ 0 := by
    change (schemeRelativeHomGlobalSectionsEquiv (𝟙 X) A J).symm α ≠ 0
    exact (map_ne_zero_iff _ (AddEquiv.injective _)).mpr nonzero
  obtain ⟨_,U,hU,⟨f⟩⟩ := exists_finite_lineCharts H (schemeLineCharts_internalHom A J hA hJ)
  rw [schemeLineMorphismZeroIdeal_eq_on_charts α hA hJ U f hU]
  exact properSmoothCurve_degreeOne_sectionZero_isIso q dimC H s hs U f hU
    ((schemeLineHom_degree_of_sourceFrame q A J e).trans degree)

/-- A relative degree-one line whose direct image is a line has a canonical
section of the family as soon as the actual H⁰ comparison is nonzero on
each geometric fibre. The proof computes the fibre ideal by pullback. -/
theorem properSmoothFamily_evaluationSection_of_fibreBaseChange [IsReduced B] [IsNoetherian X]
    (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π] (J : X.Modules)
    (hJ : schemeLineCharts J) (hP : schemeLineCharts ((Scheme.Modules.pushforward π).obj J))
    (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (degree : ∀ b : B, schemeGeometricFibreLineDegree π J b = 1)
    (baseChange : ∀ b : B, schemeH0BaseChangeMap π J (schemeGeometricPointAt B b) ≠ 0) :
    let D := schemeRelativeEvaluationZeroIdeal π J hJ hP
    ∃ (σ : B ⟶ X) (e : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      e.hom ≫ D.subschemeι = σ ∧ e.inv = D.subschemeι ≫ π := by
  apply properFamily_section_of_geometricFibre_isIso
  intro b
  let t := schemeGeometricPointAt B b
  let i := Limits.pullback.fst π t
  let C := schemeGeometricFibreAt π b
  let q := schemeGeometricFibreMap π b
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral (f := π) t i q (.of_hasPullback _ _)
  have := properScheme_isNoetherian_overField q
  obtain ⟨e⟩ := schemeGeometricFibre_baseLine_exists_frame π _ hP b
  apply relativeDivisor_fibre_isIso_of_comap
  rw [schemeRelativeEvaluationZeroIdeal_eq_lineMorphismZeroIdeal, schemeLineMorphismZeroIdeal_comap]
  exact properSmoothCurve_lineMorphismZero_isIso q (dimC b) _ _ _ e
    ((schemePullback_relativeEvaluation_ne_zero_iff π J t).2 (baseChange b)) (degree b)

end Normalizer
