import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-! Upper semicontinuity and local constancy of the Euler characteristic for
fibre dimensions computed by local two-term complexes of finite free modules. -/

noncomputable section

namespace Normalizer

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Topology
universe u

/-- A matrix over a field admits a nonzero square minor of size equal to its rank. -/
theorem matrix_exists_fullRank_minor {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    ∃ (r : Fin A.rank → Fin m) (c : Fin A.rank → Fin n), (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨I, s, hs, hspan, hli⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective s hs
  have hI : Fintype.card I = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let ec := (Fintype.equivFinOfCardEq hI).symm
  let c := s ∘ ec
  let C := A.submatrix id c
  have hC : C.rank = A.rank := by
    rw [← C.rank_transpose]
    simpa using (show LinearIndependent K C.transpose.row from hli.comp ec ec.injective).rank_matrix
  obtain ⟨J, t, ht, hspan', hli'⟩ := exists_linearIndependent' K C.row
  let := Fintype.ofInjective t ht
  have hJ : Fintype.card J = A.rank := by
    rw [← hC, C.rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  let er := (Fintype.equivFinOfCardEq hJ).symm
  exact ⟨t ∘ er, c, Matrix.nonsingular_iff_det_ne_zero.mp
    (.of_linearIndependent_row (hli'.comp er er.injective))⟩

variable {B : Scheme.{u}} {U : B.Opens} {m n : ℕ}

/-- Extending the coefficient field preserves the rank of a rectangular matrix. -/
theorem matrix_rank_map_field {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A : Matrix (Fin m) (Fin n) K) : (A.map f).rank = A.rank := by
  have hdet {p : ℕ} (r : Fin p → Fin m) (c : Fin p → Fin n) :
      ((A.map f).submatrix r c).det ≠ 0 ↔ (A.submatrix r c).det ≠ 0 := by
    change (f.mapMatrix (A.submatrix r c)).det ≠ 0 ↔ _
    rw [← f.map_det, map_ne_zero_iff f f.injective]
  apply le_antisymm
  · obtain ⟨r, c, h⟩ := matrix_exists_fullRank_minor (A.map f)
    have hr := Matrix.rank_of_det_ne_zero ((hdet r c).mp h)
    simpa [hr] using A.rank_submatrix_le r c
  · obtain ⟨r, c, h⟩ := matrix_exists_fullRank_minor A
    have hr := Matrix.rank_of_det_ne_zero ((hdet r c).mpr h)
    simpa [hr] using (A.map f).rank_submatrix_le r c

/-- Specialization of a matrix of regular functions to the residue field at a point. -/
def schemeFibreMatrix (A : Matrix (Fin m) (Fin n) Γ(B, U)) (x : U) :
    Matrix (Fin m) (Fin n) (B.residueField x) :=
  A.map (B.evaluation U x x.property)

/-- The rank at a point remains a lower bound throughout a basic open neighborhood. -/
theorem schemeFibreMatrix_rank_near (A : Matrix (Fin m) (Fin n) Γ(B, U))
    (x : U) : ∃ V : B.Opens, (x : B) ∈ V ∧ V ≤ U ∧
      ∀ (y : U), (y : B) ∈ V → (schemeFibreMatrix A x).rank ≤ (schemeFibreMatrix A y).rank := by
  obtain ⟨r, c, h⟩ := matrix_exists_fullRank_minor (schemeFibreMatrix A x)
  let f := (A.submatrix r c).det
  have heval (y : U) :
      B.evaluation U y y.property f = ((schemeFibreMatrix A y).submatrix r c).det :=
    (B.evaluation U y y.property).hom.map_det _
  refine ⟨B.basicOpen f, (B.evaluation_ne_zero_iff_mem_basicOpen x x.property f).1 ?_,
    B.basicOpen_le f, ?_⟩
  · rwa [heval]
  · intro y hy
    have hy' := (B.evaluation_ne_zero_iff_mem_basicOpen _ y.property f).2 hy
    rw [heval] at hy'
    have hr := Matrix.rank_of_det_ne_zero hy'
    simpa [hr] using (Matrix.rank_submatrix_le (schemeFibreMatrix A y) r c)

/-- The two cohomology dimensions of a two-term complex of finite vector spaces. -/
def twoTermKernelDimension {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K) : ℕ :=
  Module.finrank K (LinearMap.ker A.mulVecLin)

/-- Dimension of the degree-one cohomology, the cokernel of the matrix. -/
def twoTermCokernelDimension {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K) : ℕ :=
  Module.finrank K ((Fin m → K) ⧸ LinearMap.range A.mulVecLin)

theorem twoTermMatrix_dimensions {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K) :
    A.rank + twoTermKernelDimension A = n ∧ twoTermCokernelDimension A + A.rank = m := by
  constructor
  · simpa [Matrix.rank, twoTermKernelDimension] using A.mulVecLin.finrank_range_add_finrank_ker
  · simpa [Matrix.rank, twoTermCokernelDimension] using
      (LinearMap.range A.mulVecLin).finrank_quotient_add_finrank

/-- Both cohomology dimensions of a two-term matrix complex survive extension
of its coefficient field, including extension to an algebraic closure. -/
theorem twoTermMatrix_dimensions_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : Matrix (Fin m) (Fin n) K) :
    twoTermKernelDimension (A.map f) = twoTermKernelDimension A ∧
      twoTermCokernelDimension (A.map f) = twoTermCokernelDimension A := by
  have h := twoTermMatrix_dimensions A
  have h' := twoTermMatrix_dimensions (A.map f)
  rw [matrix_rank_map_field] at h'
  omega

/-- A local two-term presentation computing the specified fibre dimensions.
The comparison with the family's fibre cohomology is part of the hypothesis. -/
def schemeHasTwoTermFibreModel (B : Scheme.{u}) (h₀ h₁ : B → ℕ) : Prop :=
  ∀ x : B, ∃ (U : B.Opens), x ∈ U ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B, U)),
    ∀ y : U, h₀ y = twoTermKernelDimension (schemeFibreMatrix A y) ∧
      h₁ y = twoTermCokernelDimension (schemeFibreMatrix A y)

/-- Both fibre dimensions are upper semicontinuous, and their signed difference
is locally constant, whenever they are computed by local two-term matrices. -/
theorem schemeTwoTermFibreModel_semicontinuity {h₀ h₁ : B → ℕ}
    (h : schemeHasTwoTermFibreModel B h₀ h₁) :
    UpperSemicontinuous h₀ ∧ UpperSemicontinuous h₁ ∧
      IsLocallyConstant (fun x => (h₀ x : ℤ) - h₁ x) := by
  have localBound (x : B) : ∀ᶠ y in 𝓝 x,
      h₀ y ≤ h₀ x ∧ h₁ y ≤ h₁ x ∧ (h₀ y : ℤ) - h₁ y = (h₀ x : ℤ) - h₁ x := by
    obtain ⟨U, hx, m, n, A, hcomp⟩ := h x
    let x' : U := ⟨x, hx⟩
    obtain ⟨V, hxV, hVU, hrank⟩ := schemeFibreMatrix_rank_near A x'
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    let y' : U := ⟨y, hVU hy⟩
    have hd (z : U) : (schemeFibreMatrix A z).rank + h₀ z = n ∧
        h₁ z + (schemeFibreMatrix A z).rank = m := by
      rw [(hcomp z).1, (hcomp z).2]
      exact twoTermMatrix_dimensions _
    have hd₁ := hd x'
    have hd₂ := hd y'
    have hr := hrank y' hy
    change _ + h₀ x = n ∧ h₁ x + _ = m at hd₁
    change _ + h₀ y = n ∧ h₁ y + _ = m at hd₂
    omega
  refine ⟨fun x t ht => (localBound x).mono (fun _ hy => lt_of_le_of_lt hy.1 ht),
    fun x t ht => (localBound x).mono (fun _ hy => lt_of_le_of_lt hy.2.1 ht), ?_⟩
  exact (IsLocallyConstant.iff_eventually_eq _).2 fun x => (localBound x).mono fun _ hy => hy.2.2

end Normalizer
