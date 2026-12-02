import Normalizer.TopExteriorCoordinate
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Completing a corank-one family over a local ring and identifying its determinant quotient. -/

noncomputable section
namespace Normalizer
open Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Wedge a variable vector with the prescribed ordered family. -/
def corankOneWedge (v : Fin n → M) : M →ₗ[R] ⋀[R]^(n+1) M where
  toFun m := exteriorPower.ιMulti R (n+1) (Fin.cons m v)
  map_add' := (exteriorPower.ιMulti R (n+1)).map_vecCons_add v
  map_smul' := (exteriorPower.ιMulti R (n+1)).map_vecCons_smul v

theorem corankOneWedge_self (v : Fin n → M) (i : Fin n) : corankOneWedge (R := R) v (v i) = 0 :=
  (exteriorPower.ιMulti R (n+1)).map_eq_zero_of_eq _ (i := 0) (j := i.succ)
    (by simp) (Fin.succ_ne_zero i).symm

/-- In a completed basis, wedging with the last n vectors reads the first coordinate. -/
theorem corankOneWedge_basis (b : Basis (Fin (n+1)) R M) (m : M) :
    corankOneWedge (fun i => b i.succ) m =
      b.repr m 0 • exteriorPower.ιMulti R (n+1) b := by
  conv_lhs => rw [← b.sum_repr m]
  rw [map_sum, Fin.sum_univ_succ]
  simp only [map_smul, corankOneWedge_self, smul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  change exteriorPower.ιMulti R (n+1) (Fin.cons (b 0) (fun i => b i.succ)) = _
  exact congrArg _ (Fin.cons_self_tail (b : Fin (n+1) → M))

theorem corankOneWedge_surjective (b : Basis (Fin (n+1)) R M) :
    Function.Surjective (corankOneWedge (R := R) (fun i => b i.succ)) := by
  intro w
  refine ⟨topExteriorCoordinate b w • b 0, ?_⟩
  rw [corankOneWedge_basis]
  simpa using topExteriorCoordinate_expansion b w

theorem corankOneWedge_ker (b : Basis (Fin (n+1)) R M) :
    (corankOneWedge (fun i => b i.succ)).ker =
      Submodule.span R (Set.range fun i : Fin n => b i.succ) := by
  apply le_antisymm
  · intro m hm
    change corankOneWedge _ m = 0 at hm
    rw [corankOneWedge_basis] at hm
    have hz := congrArg (topExteriorCoordinate b) hm
    simp only [map_smul, topExteriorCoordinate_basis, smul_eq_mul, mul_one, map_zero] at hz
    rw [← b.sum_repr m, Fin.sum_univ_succ, hz, zero_smul, zero_add]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact corankOneWedge_self _ i

/-- Independent residual columns in a free module of rank n+1 lift to a basis
whose last n entries are the given vectors themselves. -/
theorem exists_basis_with_tail_of_residue_independent [IsLocalRing R]
    (b : Basis (Fin (n+1)) R M) (v : Fin n → M)
    (hv : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i j => IsLocalRing.residue R (b.repr (v i) j))) :
    ∃ c : Basis (Fin (n+1)) R M, ∀ i : Fin n, c i.succ = v i := by
  classical
  let K := IsLocalRing.ResidueField R
  let w : Fin n → Fin (n+1) → K := fun i j => IsLocalRing.residue R (b.repr (v i) j)
  obtain ⟨z, hz⟩ := exists_linearIndependent_cons_of_lt_finrank (v := w) hv
    (by change n < Module.finrank K (Fin (n+1) → K); rw [Module.finrank_pi, Fintype.card_fin]; omega)
  choose a ha using fun j => IsLocalRing.residue_surjective (R := R) (z j)
  let t := b.equivFun.symm a
  let vs : Fin (n+1) → M := Fin.cons t v
  let A := frameCoordinateMatrix b vs
  have hcol : (A.map (IsLocalRing.residue R)).col = Fin.cons z w := by
    funext i j
    refine Fin.cases ?_ (fun l => ?_) i
    · change IsLocalRing.residue R (b.equivFun t j) = z j
      dsimp only [t]
      rw [LinearEquiv.apply_symm_apply]
      exact ha j
    · rfl
  rw [← hcol] at hz
  have hmat := Matrix.linearIndependent_cols_iff_isUnit.mp hz
  have hdet : IsUnit A.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hmat).ne_zero
  let f := determinantFrameEquiv b vs hdet
  refine ⟨(Pi.basisFun R (Fin (n+1))).map f, fun i => ?_⟩
  simp [f, determinantFrameEquiv_apply, Pi.basisFun_apply, Pi.single_apply, vs]

end Normalizer
