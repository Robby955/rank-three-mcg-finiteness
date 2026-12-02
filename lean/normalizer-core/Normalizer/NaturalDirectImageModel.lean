import Normalizer.GeometricH0Specialization
import Normalizer.RelativeDirectImageLine

/-! The specialization of actual global sections through a local two-term complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {X B : Scheme.{u}} (π : X ⟶ B) (J : X.Modules)

/-- The fibre comparisons for a fixed identification of the direct-image
stalk with the kernel. The degree-zero square uses the actual specialization
of section germs. -/
def schemeNaturalDirectImageAt {U : B.Opens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B,U)) (b : U)
    (e : ((Scheme.Modules.pushforward π).obj J).presheaf.stalk b ≃ₗ[B.presheaf.stalk b]
      (schemeStalkMatrix A b).mulVecLin.ker) : Prop :=
  let K := AlgebraicClosure (B.residueField b)
  let D := schemeGeometricFibreMatrix A b
  let F := schemeGeometricFibreModule π J b
  let q := schemeGeometricFibreMap π b
  let H := schemeModuleCohomologyGraded q F
  ∃ f : H 0 ≃ₗ[K] D.mulVecLin.ker, Nonempty (H 1 ≃ₗ[K] ((Fin m → K) ⧸ D.mulVecLin.range)) ∧
    ∀ z j, (f ((schemeModuleCohomologyEquiv₀ q F).symm (schemeGeometricH0Specialization π J b z))).val j =
      algebraMap (B.residueField b) K (B.residue b ((e z).val j))

/-- A local differential describes the actual direct-image stalks and both
geometric cohomology spaces, compatibly with the specialization of germs. -/
def schemeNaturalDirectImageChart {U : B.Opens} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Γ(B,U)) : Prop :=
  ∀ b : U, ∃ e : ((Scheme.Modules.pushforward π).obj J).presheaf.stalk b ≃ₗ[B.presheaf.stalk b]
    (schemeStalkMatrix A b).mulVecLin.ker, schemeNaturalDirectImageAt π J A b e

/-- Local natural comparisons give the numerical and stalk comparisons for
the same differential. -/
theorem schemeNaturalDirectImageCharts_model
    (model : ∀ x : B, ∃ U : B.Opens, x ∈ U ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B,U)),
      schemeNaturalDirectImageChart π J A) : schemeHasDirectImageTwoTermModel π J := by
  intro x
  obtain ⟨U,hx,m,n,A,hA⟩ := model x
  refine ⟨U,hx,m,n,A,fun b => ?_⟩
  obtain ⟨e,f,h₁,_⟩ := hA b
  exact ⟨⟨e⟩,⟨f⟩,h₁⟩

/-- A normalized integral kernel vector gives a germ whose actual geometric
specialization is nonzero. This derives nonvanishing of the relative
evaluation comparison on the given fibre from naturality of the chart. -/
theorem schemeNaturalDirectImageChart_exists_nonzero_specialization [IsIntegral B]
    {U : B.Opens} {m n : ℕ} (A : Matrix (Fin m) (Fin n) Γ(B,U))
    (hA : schemeNaturalDirectImageChart π J A)
    (one : ∀ y : U, schemeGeometricFibreCohomologyDimension π J 0 y = 1) (b : U) :
    ∃ z, schemeGeometricH0Specialization π J b z ≠ 0 := by
  have hk (y : U) : twoTermKernelDimension (schemeFibreMatrix A y) = 1 := by
    obtain ⟨_,f,_,_⟩ := hA y
    have ext := twoTermMatrix_dimensions_map (algebraMap (B.residueField y)
      (AlgebraicClosure (B.residueField y))) (schemeFibreMatrix A y)
    exact (f.finrank_eq.trans ext.1).symm.trans (one y)
  have hη := (genericPoint_specializes b.val).mem_open U.isOpen b.property
  obtain ⟨j,g,hj,hg,_⟩ := schemeStalkMatrix_hasKernelGenerator.{u,u} A b hη (hk b)
    (by rw [hk]; exact Nat.zero_lt_one)
  obtain ⟨e,f,_,comm⟩ := hA b
  let v : (schemeStalkMatrix A b).mulVecLin.ker := ⟨g,hg⟩
  refine ⟨e.symm v,fun hz => ?_⟩
  have he := comm (e.symm v) j
  rw [hz, map_zero, map_zero, e.apply_symm_apply] at he
  change (0 : AlgebraicClosure (B.residueField b)) = algebraMap _ _ (B.residue b (g j)) at he
  simp [hj] at he

/-- At kernel rank one, the actual base-change comparison cannot vanish
at a point of a natural two-term chart. -/
theorem schemeNaturalDirectImageChart_baseChange_ne_zero [IsIntegral B]
    {U : B.Opens} {m n : ℕ} (A : Matrix (Fin m) (Fin n) Γ(B,U))
    (hA : schemeNaturalDirectImageChart π J A)
    (one : ∀ y : U, schemeGeometricFibreCohomologyDimension π J 0 y = 1) (b : U) :
    schemeH0BaseChangeMap π J (schemeGeometricPointAt B b) ≠ 0 := by
  obtain ⟨z,hz⟩ := schemeNaturalDirectImageChart_exists_nonzero_specialization π J A hA one b
  intro zero
  exact hz (DFunLike.congr_fun (schemeGeometricH0Specialization_eq_zero_of_baseChange_zero π J b zero) z)

end Normalizer
