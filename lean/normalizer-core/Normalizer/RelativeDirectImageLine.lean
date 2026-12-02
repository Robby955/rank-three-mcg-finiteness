import Normalizer.RelativeLineTwoTerm
import Normalizer.CorankOneFamilyModel
import Normalizer.RankOneSheafCharts
import Normalizer.RelativeDegreeOneSection

/-! Rank-one direct images in a proper family of curves, using local two-term
comparisons at the base stalks and on the geometric fibres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
variable {B X : Scheme.{u}} (π : X ⟶ B) (J : X.Modules)

/-- A local differential specialized all the way to a geometric point. -/
def schemeGeometricFibreMatrix {U : B.Opens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B, U)) (b : U) :
    Matrix (Fin m) (Fin n) (AlgebraicClosure (B.residueField b)) :=
  (schemeFibreMatrix A b).map (algebraMap _ _)

/-- The local comparison data needed from a relative cohomology complex.
The same differential computes the direct-image stalk and, after geometric
specialization, the two actual fibre cohomology groups. -/
def schemeHasDirectImageTwoTermModel : Prop :=
  ∀ x : B, ∃ U : B.Opens, x ∈ U ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B, U)),
    ∀ b : U,
      let R := B.presheaf.stalk b
      let K := AlgebraicClosure (B.residueField b)
      let D := schemeGeometricFibreMatrix A b
      let H := schemeModuleCohomologyGraded (schemeGeometricFibreMap π b) (schemeGeometricFibreModule π J b)
      Nonempty (((Scheme.Modules.pushforward π).obj J).presheaf.stalk b ≃ₗ[R] (schemeStalkMatrix A b).mulVecLin.ker) ∧
        Nonempty (H 0 ≃ₗ[K] D.mulVecLin.ker) ∧ Nonempty (H 1 ≃ₗ[K] ((Fin m → K) ⧸ D.mulVecLin.range))

private theorem fibre_dimensions_of_comparison {U : B.Opens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B, U)) (b : U)
    (h : let K := AlgebraicClosure (B.residueField b)
         let D := schemeGeometricFibreMatrix A b
         let H := schemeModuleCohomologyGraded (schemeGeometricFibreMap π b) (schemeGeometricFibreModule π J b)
         Nonempty (H 0 ≃ₗ[K] D.mulVecLin.ker) ∧ Nonempty (H 1 ≃ₗ[K] ((Fin m → K) ⧸ D.mulVecLin.range))) :
    schemeGeometricFibreCohomologyDimension π J 0 b = twoTermKernelDimension (schemeFibreMatrix A b) ∧
    schemeGeometricFibreCohomologyDimension π J 1 b = twoTermCokernelDimension (schemeFibreMatrix A b) := by
  obtain ⟨⟨e⟩,⟨f⟩⟩ := h
  have same := twoTermMatrix_dimensions_map (algebraMap (B.residueField b) (AlgebraicClosure (B.residueField b))) (schemeFibreMatrix A b)
  exact ⟨e.finrank_eq.trans same.1, f.finrank_eq.trans same.2⟩

/-- Comparisons on geometric fibres give a numerical two-term model over
the ordinary residue fields of the base. -/
theorem schemeDirectImageTwoTermModel_fibreDimensions (model : schemeHasDirectImageTwoTermModel π J) :
    schemeHasTwoTermFibreModel B (schemeGeometricFibreCohomologyDimension π J 0)
      (schemeGeometricFibreCohomologyDimension π J 1) := by
  intro x
  obtain ⟨U,hx,m,n,A,hA⟩ := model x
  exact ⟨U,hx,m,n,A,fun b => fibre_dimensions_of_comparison π J A b (hA b).2⟩

/-- A finitely presented direct image is an actual line bundle if the local
cohomology comparison computes one section on each geometric fibre. -/
theorem schemeDirectImageTwoTermModel_lineCharts [IsIntegral B]
    [((Scheme.Modules.pushforward π).obj J).IsFinitePresentation]
    (model : schemeHasDirectImageTwoTermModel π J)
    (one : ∀ b : B, schemeGeometricFibreCohomologyDimension π J 0 b = 1) :
    schemeLineCharts ((Scheme.Modules.pushforward π).obj J) := by
  apply schemeLineCharts_of_stalkLineEquiv
  intro x
  obtain ⟨U,hx,m,n,A,hA⟩ := model x
  let b : U := ⟨x,hx⟩
  have hk (y : U) : twoTermKernelDimension (schemeFibreMatrix A y) = 1 :=
    (fibre_dimensions_of_comparison π J A y (hA y).2).1.symm.trans (one y)
  obtain ⟨e⟩ := schemeStalkMatrix_kernelLineEquiv A b hk
  exact ⟨e.trans (hA b).1.some.symm⟩

/-- For a generically effective degree-one line, local cohomology comparisons
give a rank-one direct image. Compatibility of the counit's zero ideal with
the fibre evaluations then identifies that zero scheme with the whole base. -/
theorem properSmoothFamily_relativeEvaluationSection_of_twoTerm [IsIntegral B] [IsNoetherian X]
    [IsProper π] [Smooth π] [GeometricallyIntegral π] [((Scheme.Modules.pushforward π).obj J).IsFinitePresentation]
    (hJ : schemeLineCharts J) (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    {g : ℕ} (hg : 0 < g) (genus : ∀ b : B, schemeGeometricFibreGenus π b = g)
    (model : schemeHasDirectImageTwoTermModel π J)
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0)
    (baseChange : ∀ (hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J))
      (b : B) (V : (schemeGeometricFibreAt π b).affineOpens),
      ((schemeRelativeEvaluationZeroIdeal π J hJ hpush).comap
        (Limits.pullback.fst π (schemeGeometricPointAt B b))).ideal V =
        schemeCompleteLinearSystemBaseIdealOn (schemeGeometricFibreModule π J b) V.1) :
    ∃ hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J),
      let D := schemeRelativeEvaluationZeroIdeal π J hJ hpush
      ∃ (σ : B ⟶ X) (e : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
        e.hom ≫ D.subschemeι = σ ∧ e.inv = D.subschemeι ≫ π := by
  have numeric := schemeDirectImageTwoTermModel_fibreDimensions π J model
  have hpush := schemeDirectImageTwoTermModel_lineCharts π J model (fun b =>
    (properSmoothFamily_degreeOneCohomology_of_twoTerm π J hJ dimC hg genus numeric degree effective b).1)
  exact ⟨hpush,properSmoothFamily_relativeEvaluationZero_section π J hJ hpush dimC
    (fun b => (genus b).symm ▸ hg) (schemeTwoTermFibreModel_semicontinuity numeric).1
    (properSmoothFamily_lineDegree_locallyConstant_of_twoTerm π J hJ dimC genus numeric)
    degree effective (baseChange hpush)⟩

end Normalizer
