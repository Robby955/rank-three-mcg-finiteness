import Normalizer.DegreeOneEvaluationBaseChange
import Normalizer.NaturalDirectImageModel
import Normalizer.GeometricH0BaseChangeIso
import Normalizer.DirectImageFinitePresentation

/-! The degree-one marking from a natural affine cohomology complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {X B : Scheme.{u}} (π : X ⟶ B) (J : X.Modules)

/-- A finite matrix over each affine chart describes the actual direct-image
sheaf there and the cohomology of every geometric fibre on that chart.
The degree-zero comparison commutes with specialization of section germs. -/
def schemeHasNaturalAffineCohomologyModel : Prop :=
  ∀ x : B, ∃ U : B.affineOpens, x ∈ U.1 ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B,U.1)),
    ∃ e : ((Scheme.Modules.pushforward π).obj J).restrict U.2.fromSpec ≅ tilde (ModuleCat.of Γ(B,U.1) A.mulVecLin.ker),
      ∀ b : U.1, schemeNaturalDirectImageAt π J A b (schemeAffineMatrixKernelStalkEquiv _ U A e b)

/-- In a natural affine model for a generically effective degree-one line,
the direct image is a line and the canonical H⁰ base-change morphism is
an isomorphism over the algebraic closure of each residue field. -/
theorem properSmoothFamily_degreeOneDirectImage_of_naturalModel [IsIntegral B] [IsLocallyNoetherian B]
    [IsNoetherian X] [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (hJ : schemeLineCharts J) (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    {g : ℕ} (hg : 0 < g) (genus : ∀ b : B, schemeGeometricFibreGenus π b = g)
    (model : schemeHasNaturalAffineCohomologyModel π J)
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0) :
    schemeLineCharts ((Scheme.Modules.pushforward π).obj J) ∧
      ∀ b : B, schemeGeometricFibreLineDegree π J b = 1 ∧
        schemeGeometricFibreCohomologyDimension π J 0 b = 1 ∧
        schemeGeometricFibreCohomologyDimension π J 1 b + 1 = g ∧
        IsIso (schemeH0BaseChangeMap π J (schemeGeometricPointAt B b)) := by
  have : ((Scheme.Modules.pushforward π).obj J).IsFinitePresentation := by
    apply schemeSheaf_isFinitePresentation_of_affineMatrixKernelCharts
    intro x
    obtain ⟨U,hx,m,n,A,c,_⟩ := model x
    exact ⟨U,hx,m,n,A,⟨c⟩⟩
  have stalks : schemeHasDirectImageTwoTermModel π J := by
    apply schemeNaturalDirectImageCharts_model
    intro x
    obtain ⟨U,hx,m,n,A,_,c⟩ := model x
    exact ⟨U.1,hx,m,n,A,fun b => ⟨_,c b⟩⟩
  have numeric := schemeDirectImageTwoTermModel_fibreDimensions π J stalks
  have one (b : B) := (properSmoothFamily_degreeOneCohomology_of_twoTerm π J hJ dimC hg genus numeric degree effective b).1
  have dconst := properSmoothFamily_lineDegree_locallyConstant_of_twoTerm π J hJ dimC genus numeric
  have hP := schemeDirectImageTwoTermModel_lineCharts π J stalks one
  refine ⟨hP,fun b => ?_⟩
  obtain ⟨U,hb,m,n,A,_,c⟩ := model b
  exact ⟨(dconst.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ b) (Set.mem_univ _)).trans degree,
    one b,(properSmoothFamily_degreeOneCohomology_of_twoTerm π J hJ dimC hg genus numeric degree effective b).2,
    schemeGeometricH0BaseChangeMap_isIso π J hP b (one b)
      (schemeNaturalDirectImageChart_exists_nonzero_specialization π J A (fun y => ⟨_,c y⟩) (fun y => one y) ⟨b,hb⟩)⟩

/-- A natural affine cohomology model makes a generically effective degree-one
line determine a section over the whole base. Finite presentation and rank one
of the direct image, nonvanishing of evaluation on every geometric fibre, and
the scheme structure of the relative divisor all follow. -/
theorem properSmoothFamily_degreeOneSection_of_naturalModel [IsIntegral B] [IsLocallyNoetherian B]
    [IsNoetherian X] [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (hJ : schemeLineCharts J) (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    {g : ℕ} (hg : 0 < g) (genus : ∀ b : B, schemeGeometricFibreGenus π b = g)
    (model : schemeHasNaturalAffineCohomologyModel π J)
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0) :
    ∃ hP : schemeLineCharts ((Scheme.Modules.pushforward π).obj J),
      let D := schemeRelativeEvaluationZeroIdeal π J hJ hP
      ∃ (σ : B ⟶ X) (e : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
        e.hom ≫ D.subschemeι = σ ∧ e.inv = D.subschemeι ≫ π := by
  obtain ⟨hP,h⟩ := properSmoothFamily_degreeOneDirectImage_of_naturalModel π J hJ dimC hg genus model degree effective
  refine ⟨hP,properSmoothFamily_evaluationSection_of_fibreBaseChange π J hJ hP dimC (fun b => (h b).1) ?_⟩
  intro b
  have := (h b).2.2.2
  apply (schemePullback_relativeEvaluation_ne_zero_iff π J _).1
  exact schemeGeometricFibre_relativeEvaluation_ne_zero_of_epi π J b (by rw [(h b).2.1]; exact Nat.zero_lt_one)

end Normalizer
