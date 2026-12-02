import Normalizer.AcyclicCohomologyMatrix
import Normalizer.DegreeOneNaturalEvaluation
import Normalizer.H0SpecializationNaturality
import Normalizer.ConstantMatrixH0
import Normalizer.MatrixKernelOfSheafPresentation

/-! Constructing the cohomology comparisons from a fibrewise acyclic presentation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Matrix
universe u
variable {X B : Scheme.{u}} (π : X ⟶ B) (S : ShortComplex X.Modules)

private theorem specialization_in_presentation (b : B)
    (z : ((Scheme.Modules.pushforward π).obj S.X₁).presheaf.stalk b) :
    let q := schemeGeometricFibreMap π b
    let F := Scheme.Modules.pullback (Limits.pullback.fst π (schemeGeometricPointAt B b))
    schemeModuleCohomologyMap q (F.map S.f) 0
      ((schemeModuleCohomologyEquiv₀ q (F.obj S.X₁)).symm (schemeGeometricH0Specialization π S.X₁ b z)) =
      (schemeModuleCohomologyEquiv₀ q (F.obj S.X₂)).symm
        (schemeGeometricH0Specialization π S.X₂ b (schemeModuleStalkMap ((Scheme.Modules.pushforward π).map S.f) b z)) := by
  let q := schemeGeometricFibreMap π b
  let F := Scheme.Modules.pullback (Limits.pullback.fst π (schemeGeometricPointAt B b))
  apply (schemeModuleCohomologyEquiv₀ q (F.obj S.X₂)).injective
  rw [schemeModuleCohomologyEquiv₀_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (schemeGeometricH0Specialization_naturality π S.f b z).symm

/-- Section coordinates for the two terms following the kernel in a presentation,
including the differential and specialization of germs in those coordinates. -/
def schemePresentationFibreCoordinates {U : B.affineOpens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B,U.1))
    (e : ((Scheme.Modules.pushforward π).obj S.X₁).restrict (U.2.isoSpec.inv ≫ U.1.ι) ≅
      tilde (ModuleCat.of Γ(B,U.1) A.mulVecLin.ker)) (b : U.1) : Prop :=
  let K := AlgebraicClosure (B.residueField b)
  let q := schemeGeometricFibreMap π b
  let F := Scheme.Modules.pullback (Limits.pullback.fst π (schemeGeometricPointAt B b))
  let T := S.map F
  ∃ (v : (schemeModuleCohomologyGraded q T.X₂ 0) ≃ₗ[K] (Fin n → K))
    (w : (schemeModuleCohomologyGraded q T.X₃ 0) ≃ₗ[K] (Fin m → K)),
    (∀ a, w (schemeModuleCohomologyMap q T.g 0 a) = schemeGeometricFibreMatrix A b *ᵥ v a) ∧
    ∀ z j, v ((schemeModuleCohomologyEquiv₀ q T.X₂).symm
      (schemeGeometricH0Specialization π S.X₂ b (schemeModuleStalkMap ((Scheme.Modules.pushforward π).map S.f) b z))) j =
        algebraMap (B.residueField b) K (B.residue b ((schemeAffineMatrixKernelStalkEquiv _ U A e b z).val j))

/-- Fibre data for an acyclic presentation on an affine chart: exactness,
vanishing for the middle term, and compatible section coordinates. -/
def schemeAcyclicPresentationFibreData {U : B.affineOpens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B,U.1))
    (e : ((Scheme.Modules.pushforward π).obj S.X₁).restrict (U.2.isoSpec.inv ≫ U.1.ι) ≅
      tilde (ModuleCat.of Γ(B,U.1) A.mulVecLin.ker)) : Prop :=
  ∀ b : U.1,
    let F := Scheme.Modules.pullback (Limits.pullback.fst π (schemeGeometricPointAt B b))
    let T := S.map F
    T.ShortExact ∧ Subsingleton (schemeModuleCohomologyGraded (schemeGeometricFibreMap π b) T.X₂ 1) ∧
      schemePresentationFibreCoordinates π S A e b

/-- A matrix for the map on sections of the middle and last terms of a
presentation yields the local model for the first term. Exactness and vanishing
are tested on the actual geometric fibres. Compatibility is needed only for
coordinates in the middle term. -/
theorem schemeNaturalDirectImageAt_of_acyclicPresentation {U : B.affineOpens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B,U.1))
    (e : ((Scheme.Modules.pushforward π).obj S.X₁).restrict (U.2.isoSpec.inv ≫ U.1.ι) ≅
      tilde (ModuleCat.of Γ(B,U.1) A.mulVecLin.ker))
    (fibres : schemeAcyclicPresentationFibreData π S A e) :
    ∀ b : U.1, schemeNaturalDirectImageAt π S.X₁ A b (schemeAffineMatrixKernelStalkEquiv _ U A e b) := by
  intro b
  let F := Scheme.Modules.pullback (Limits.pullback.fst π (schemeGeometricPointAt B b))
  let q := schemeGeometricFibreMap π b
  obtain ⟨hT,vanish,v,w,matrix,compat⟩ := fibres b
  obtain ⟨k,coord,h₁⟩ := schemeShortExact_cohomologyMatrix q (S.map F) hT
    (schemeGeometricFibreMatrix A b) v w matrix vanish
  refine ⟨k,h₁,fun z j => ?_⟩
  let u := (schemeModuleCohomologyEquiv₀ q (F.obj S.X₁)).symm (schemeGeometricH0Specialization π S.X₁ b z)
  exact (congrFun (coord u) j).trans
    ((congrArg (fun y => v y j) (specialization_in_presentation π S b z)).trans (compat z j))

/-- Produce the affine cohomology model from a short exact presentation.
Only the direct images of its middle and last sheaves need free charts.
Left exactness gives the chart for the first direct image and the fibre
sequence gives its kernel and cokernel comparisons. -/
theorem schemeHasNaturalAffineCohomologyModel_of_acyclicPresentation (hS : S.ShortExact)
    (charts : ∀ x : B, ∃ U : B.affineOpens, x ∈ U.1 ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B,U.1))
      (v : ((Scheme.Modules.pushforward π).obj S.X₂).restrict U.2.fromSpec ≅
        tilde (ModuleCat.of Γ(B,U.1) (Fin n → Γ(B,U.1))))
      (w : ((Scheme.Modules.pushforward π).obj S.X₃).restrict U.2.fromSpec ≅
        tilde (ModuleCat.of Γ(B,U.1) (Fin m → Γ(B,U.1))))
      (comm : (Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec).map S.g ≫ w.hom =
        v.hom ≫ tilde.map (ModuleCat.ofHom A.mulVecLin)),
      schemeAcyclicPresentationFibreData π S A (schemeDirectImageAffineMatrixKernelIsoOfShortExact π S hS U A v w comm)) :
    schemeHasNaturalAffineCohomologyModel π S.X₁ := by
  intro x
  obtain ⟨U,hx,m,n,A,v,w,comm,fibres⟩ := charts x
  let e := schemeDirectImageAffineMatrixKernelIsoOfShortExact π S hS U A v w comm
  exact ⟨U,hx,m,n,A,e,schemeNaturalDirectImageAt_of_acyclicPresentation π S A e fibres⟩

end Normalizer
