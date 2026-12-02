import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Kernel base change for a finite matrix of constant corank one over a local domain. -/
noncomputable section

namespace Normalizer

open Matrix
universe u v w
variable {R : Type u} [CommRing R] {m n : ℕ}

private def withCoordinateRow (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    Matrix (Option (Fin m)) (Fin n) R := fun i => i.elim (Pi.single j 1) (A ·)

private theorem withCoordinateRow_map {S : Type*} [CommRing S] (ρ : R →+* S)
    (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    (withCoordinateRow A j).map ρ = withCoordinateRow (A.map ρ) j := by
  ext i a
  cases i with
  | none => by_cases h : j = a <;> simp [withCoordinateRow, h, eq_comm]
  | some i => rfl

private theorem withCoordinateRow_mulVec (A : Matrix (Fin m) (Fin n) R) (j : Fin n)
    (y : Fin n → R) (hy : A *ᵥ y = 0) :
    withCoordinateRow A j *ᵥ y = y j • Pi.single none 1 := by
  funext i
  cases i with
  | none => simp [withCoordinateRow, Matrix.mulVec]
  | some i => simpa [withCoordinateRow, Matrix.mulVec] using congrFun hy i

private theorem residue_pivot [IsLocalRing R] (A : Matrix (Fin m) (Fin n) R)
    (hd : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1) :
    ∃ j : Fin n, ((withCoordinateRow A j).map (IsLocalRing.residue R)).mulVecLin.ker = ⊥ := by
  let k := IsLocalRing.ResidueField R
  let C := A.map (IsLocalRing.residue R)
  obtain ⟨z,hz,hgen⟩ := finrank_eq_one_iff'.mp hd
  obtain ⟨j,hj⟩ : ∃ j : Fin n, z.val j ≠ 0 := by
    by_contra! h
    exact hz (Subtype.ext (funext h))
  refine ⟨j, le_antisymm ?_ bot_le⟩
  intro y hy
  change (withCoordinateRow A j).map (IsLocalRing.residue R) *ᵥ y = 0 at hy
  rw [withCoordinateRow_map] at hy
  have hCy : C *ᵥ y = 0 := funext fun i => congrFun hy (some i)
  have hyj : y j = 0 := by simpa [withCoordinateRow, Matrix.mulVec] using congrFun hy none
  obtain ⟨a,ha⟩ := hgen ⟨y,hCy⟩
  have hp : a * z.val j = y j := congrArg (fun x : C.mulVecLin.ker => x.val j) ha
  have ha0 : a = 0 := (mul_eq_zero.mp (hp.trans hyj)).resolve_right hj
  rw [ha0, zero_smul] at ha
  exact (congrArg Subtype.val ha).symm

private theorem withCoordinateRow_leftInverse [IsLocalRing R] (A : Matrix (Fin m) (Fin n) R)
    (hd : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1) :
    ∃ (j : Fin n) (L : Matrix (Fin n) (Option (Fin m)) R), L * withCoordinateRow A j = 1 := by
  classical
  obtain ⟨j,hj⟩ := residue_pivot A hd
  let ρ := IsLocalRing.residue R
  let P := withCoordinateRow A j
  obtain ⟨l,hl⟩ := (P.map ρ).mulVecLin.exists_leftInverse_of_injective hj
  let M := LinearMap.toMatrix' l
  have hM : M * P.map ρ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hl
  choose T hT using fun (i : Fin n) (a : Option (Fin m)) => IsLocalRing.residue_surjective (M i a)
  let D : Matrix (Fin n) (Option (Fin m)) R := Matrix.of T
  have hD : D.map ρ = M := Matrix.ext hT
  have hu : IsUnit (D * P).det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (D * P).det ≠ 0
    rw [ρ.map_det]
    change ((D * P).map ρ).det ≠ 0
    rw [Matrix.map_mul, hD, hM, Matrix.det_one]
    exact one_ne_zero
  exact ⟨j, (D * P)⁻¹ * D, by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]⟩

private theorem kernel_eq_pivot_smul {S : Type*} [CommRing S] (ρ : R →+* S)
    (A : Matrix (Fin m) (Fin n) R) (j : Fin n) (L : Matrix (Fin n) (Option (Fin m)) R)
    (hL : L * withCoordinateRow A j = 1) (y : Fin n → S) (hy : A.map ρ *ᵥ y = 0) :
    y = y j • (ρ ∘ L.col none) := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) R => M.map ρ) hL
  rw [Matrix.map_mul, withCoordinateRow_map, Matrix.map_one _ (map_zero ρ) (map_one ρ)] at he
  calc
    y = (1 : Matrix (Fin n) (Fin n) S) *ᵥ y := (Matrix.one_mulVec _).symm
    _ = (L.map ρ) *ᵥ (withCoordinateRow (A.map ρ) j *ᵥ y) := by rw [Matrix.mulVec_mulVec, he]
    _ = y j • (ρ ∘ L.col none) := by rw [withCoordinateRow_mulVec _ _ _ hy, Matrix.mulVec_smul, Matrix.mulVec_single_one]; rfl

private theorem mapped_mulVec_zero {S : Type*} [CommRing S] (ρ : R →+* S)
    (A : Matrix (Fin m) (Fin n) R) (v : Fin n → R) (h : A *ᵥ v = 0) :
    A.map ρ *ᵥ (ρ ∘ v) = 0 := by
  funext i
  rw [← ρ.map_mulVec, h]
  exact map_zero ρ

private theorem kernel_certificate [IsLocalRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin m) (Fin n) R)
    (hk : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1)
    (hK : Nontrivial (A.map (algebraMap R K)).mulVecLin.ker) :
    ∃ (j : Fin n) (L : Matrix (Fin n) (Option (Fin m)) R), L * withCoordinateRow A j = 1 ∧
      L.col none j = 1 ∧ A *ᵥ L.col none = 0 := by
  obtain ⟨j,L,hL⟩ := withCoordinateRow_leftInverse A hk
  let g := L.col none
  let α := algebraMap R K
  obtain ⟨z,hz⟩ := exists_ne (0 : (A.map α).mulVecLin.ker)
  have he := kernel_eq_pivot_smul α A j L hL z.val z.property
  have hj : z.val j ≠ 0 := by
    intro h
    rw [h, zero_smul] at he
    exact hz (Subtype.ext he)
  have hgK : α (g j) = 1 := by
    have e : z.val j * α (g j) = z.val j * 1 := (congrFun he j).symm.trans (mul_one _).symm
    exact mul_left_cancel₀ hj e
  have hg : g j = 1 := (IsFractionRing.injective R K) (hgK.trans (map_one α).symm)
  have hAg : A *ᵥ g = 0 := by
    have h := z.property
    change A.map α *ᵥ z.val = 0 at h
    rw [he, Matrix.mulVec_smul] at h
    have hzero : A.map α *ᵥ (α ∘ g) = 0 := (smul_eq_zero.mp h).resolve_left hj
    funext i
    apply IsFractionRing.injective R K
    rw [α.map_mulVec, hzero]
    exact (map_zero α).symm
  exact ⟨j,L,hL,hg,hAg⟩

/-- If the residue kernel is one-dimensional and the fraction-field kernel is
nonzero, the local kernel has a generator with a specified coordinate equal
to one. Over every commutative base change, every kernel vector is uniquely
its pivot coordinate times that same specialized generator. -/
theorem matrix_corankOne_kernel_baseChange [IsLocalRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin m) (Fin n) R)
    (hk : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1)
    (hK : Nontrivial (A.map (algebraMap R K)).mulVecLin.ker) :
    ∃ (j : Fin n) (g : Fin n → R), g j = 1 ∧ A *ᵥ g = 0 ∧
      ∀ (S : Type w) [CommRing S] (ρ : R →+* S) (y : Fin n → S),
        A.map ρ *ᵥ y = 0 ↔ y = y j • (ρ ∘ g) := by
  obtain ⟨j,L,hL,hg,hAg⟩ := kernel_certificate K A hk hK
  let g := L.col none
  refine ⟨j,g,hg,hAg,?_⟩
  intro S _ ρ y
  constructor
  · exact kernel_eq_pivot_smul ρ A j L hL y
  · intro h
    calc
      A.map ρ *ᵥ y = A.map ρ *ᵥ (y j • (ρ ∘ g)) := congrArg _ h
      _ = 0 := by rw [Matrix.mulVec_smul, mapped_mulVec_zero ρ A g hAg, smul_zero]

/-- A normalized generator gives an explicit linear isomorphism from the
coefficient ring to the kernel. Its inverse is the specified coordinate. -/
def matrixKernelEquivOfNormalizedGenerator (A : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (g : Fin n → R) (hj : g j = 1) (hg : A *ᵥ g = 0)
    (span : ∀ y : (Fin n → R), A *ᵥ y = 0 → y = y j • g) :
    R ≃ₗ[R] A.mulVecLin.ker where
  toFun a := ⟨a • g, by change A *ᵥ (a • g) = 0; rw [Matrix.mulVec_smul, hg, smul_zero]⟩
  invFun z := z.val j
  left_inv a := by change a * g j = a; simp [hj]
  right_inv z := Subtype.ext (span z.val z.property).symm
  map_add' a b := Subtype.ext (add_smul a b g)
  map_smul' a b := Subtype.ext (mul_smul a b g)

/-- Under the two fibre dimension hypotheses there is one local generator
that identifies the kernel after every commutative base change with the new
coefficient ring, taking 1 to the specialization of that same generator. -/
theorem matrix_corankOne_kernel_equiv_of_fibreDimensions [IsLocalRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin m) (Fin n) R)
    (hk : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1)
    (hK : Module.finrank K (A.map (algebraMap R K)).mulVecLin.ker = 1) :
    ∃ (j : Fin n) (g : Fin n → R), g j = 1 ∧ A *ᵥ g = 0 ∧
      ∀ (S : Type w) [CommRing S] (ρ : R →+* S),
        ∃ e : S ≃ₗ[S] (A.map ρ).mulVecLin.ker, ∀ a : S, (e a).val = a • (ρ ∘ g) := by
  have hn : Nontrivial (A.map (algebraMap R K)).mulVecLin.ker :=
    Module.finrank_pos_iff.mp (hK.symm ▸ Nat.zero_lt_one)
  obtain ⟨j,g,hj,hg,hbase⟩ := matrix_corankOne_kernel_baseChange.{u,v,w} K A hk hn
  refine ⟨j,g,hj,hg,?_⟩
  intro S _ ρ
  exact ⟨matrixKernelEquivOfNormalizedGenerator (A.map ρ) j (ρ ∘ g)
    (by simp [hj]) (mapped_mulVec_zero ρ A g hg) (fun y => (hbase S ρ y).mp), fun _ => rfl⟩

/-- Coordinatewise specialization of actual matrix-kernel vectors. -/
def matrixKernelSpecialize {S : Type*} [CommRing S] (ρ : R →+* S)
    (A : Matrix (Fin m) (Fin n) R) (x : A.mulVecLin.ker) : (A.map ρ).mulVecLin.ker :=
  ⟨ρ ∘ x.val, mapped_mulVec_zero ρ A x.val x.property⟩

/-- Every residue-field solution lifts to an actual solution over the
local ring by lifting its single pivot coordinate. -/
theorem matrix_corankOne_residueKernel_surjective [IsLocalRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin m) (Fin n) R)
    (hk : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1)
    (hK : Module.finrank K (A.map (algebraMap R K)).mulVecLin.ker = 1) :
    Function.Surjective (matrixKernelSpecialize (IsLocalRing.residue R) A) := by
  let k := IsLocalRing.ResidueField R
  let ρ := IsLocalRing.residue R
  have hn : Nontrivial (A.map (algebraMap R K)).mulVecLin.ker :=
    Module.finrank_pos_iff.mp (hK.symm ▸ Nat.zero_lt_one)
  obtain ⟨j,g,_,hg,hbase⟩ := matrix_corankOne_kernel_baseChange K A hk hn
  intro z
  obtain ⟨a,ha⟩ := IsLocalRing.residue_surjective (z.val j)
  refine ⟨⟨a • g, by change A *ᵥ (a • g) = 0; rw [Matrix.mulVec_smul, hg, smul_zero]⟩, Subtype.ext ?_⟩
  have hz := (hbase k ρ z.val).mp z.property
  calc
    ρ ∘ (a • g) = z.val j • (ρ ∘ g) := by funext i; exact (ρ.map_mul a (g i)).trans (congrArg (· * ρ (g i)) ha)
    _ = z.val := hz.symm

/-- The kernel over the original local ring is a free module of rank one. -/
theorem matrix_corankOne_kernel_freeRankOne [IsLocalRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin m) (Fin n) R)
    (hk : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1)
    (hK : Module.finrank K (A.map (algebraMap R K)).mulVecLin.ker = 1) :
    Nonempty (R ≃ₗ[R] A.mulVecLin.ker) := by
  obtain ⟨j,g,hj,hg,hbase⟩ := matrix_corankOne_kernel_baseChange K A hk
    (Module.finrank_pos_iff.mp (hK.symm ▸ Nat.zero_lt_one))
  exact ⟨matrixKernelEquivOfNormalizedGenerator A j g hj hg (fun y => (hbase R (RingHom.id R) y).mp)⟩

open scoped TensorProduct

/-- For every commutative algebra, scalar extension of the actual local
kernel is the kernel of the scalar-extended matrix. On a pure tensor the
isomorphism is the canonical coordinatewise specialization multiplied by
its scalar. -/
theorem matrix_corankOne_kernel_tensorBaseChange [IsLocalRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix (Fin m) (Fin n) R)
    (hk : Module.finrank (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R)).mulVecLin.ker = 1)
    (hK : Module.finrank K (A.map (algebraMap R K)).mulVecLin.ker = 1)
    (S : Type w) [CommRing S] [Algebra R S] :
    ∃ e : (S ⊗[R] A.mulVecLin.ker) ≃ₗ[S] (A.map (algebraMap R S)).mulVecLin.ker,
      ∀ (a : S) (x : A.mulVecLin.ker), (e (a ⊗ₜ[R] x)).val = a • ((algebraMap R S) ∘ x.val) := by
  obtain ⟨j,L,hL,hj,hg⟩ := kernel_certificate K A hk
    (Module.finrank_pos_iff.mp (hK.symm ▸ Nat.zero_lt_one))
  let g := L.col none
  let α := algebraMap R S
  have spanR (y : Fin n → R) (hy : A *ᵥ y = 0) : y = y j • g :=
    kernel_eq_pivot_smul (RingHom.id R) A j L hL y hy
  let r := matrixKernelEquivOfNormalizedGenerator A j g hj hg spanR
  let t := matrixKernelEquivOfNormalizedGenerator (A.map α) j (α ∘ g)
    (by change α (g j) = 1; rw [show g j = 1 from hj, map_one]) (mapped_mulVec_zero α A g hg)
    (kernel_eq_pivot_smul α A j L hL)
  refine ⟨((r.symm.baseChange R S _ _).trans (TensorProduct.AlgebraTensorModule.rid R S S)).trans t, ?_⟩
  intro a x
  change (x.val j • a) • (α ∘ g) = a • (α ∘ x.val)
  rw [Algebra.smul_def (x.val j) a]
  funext i
  have hx : x.val i = x.val j * g i := congrFun (spanR x.val x.property) i
  change (α (x.val j) * a) * α (g i) = a * α (x.val i)
  rw [hx, map_mul]
  ac_rfl

end Normalizer
