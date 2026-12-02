import Normalizer.StalkLocalFreeness
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Localization.Integer

/-! Intersection of a generic line with a finite free lattice over a factorial domain.
Primitivity here means that the coordinates have no common nonunit divisor. -/
noncomputable section
namespace Normalizer
open scoped nonZeroDivisors AlgebraicGeometry
variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable {ι : Type*}

private theorem integral_scalar_of_primitive [UniqueFactorizationMonoid R]
    (w z : ι → R) (primitive : ∀ r : R, (∀ i, r ∣ w i) → IsUnit r) (c : K)
    (h : ∀ i, algebraMap R K (z i) = c * algebraMap R K (w i)) : IsLocalization.IsInteger R c := by
  apply IsFractionRing.isInteger_of_isUnit_den
  apply primitive
  intro i
  have he : (IsFractionRing.den R c : R) * z i = IsFractionRing.num R c * w i := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, h i, ← IsFractionRing.num_mul_den_eq_num_iff_eq.mpr (rfl : c = c)]
    ring
  exact (IsFractionRing.num_den_reduced R c).symm.dvd_of_dvd_mul_left ⟨z i, he.symm⟩

/-- An integral vector lies on the prescribed generic line exactly when it is an integral
multiple of one primitive generator. This also applies when its coordinate ideal is proper. -/
theorem factorial_fractionLine_exists_generator [UniqueFactorizationMonoid R] [Finite ι]
    (v : ι → K) (hv : v ≠ 0) :
    ∃ w : ι → R, w ≠ 0 ∧ (∀ r : R, (∀ i, r ∣ w i) → IsUnit r) ∧
      ∀ z : ι → R, (∃ a : K, ∀ i, algebraMap R K (z i) = a * v i) ↔ ∃ a : R, z = a • w := by
  classical
  let := Fintype.ofFinite ι
  let := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid R))
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
  choose m hm using hb
  simp only [Algebra.smul_def] at hm
  have hb' : algebraMap R K b.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hmi : m i ≠ 0 := by
    intro h
    exact mul_ne_zero hb' hi (by rw [← hm, h, map_zero])
  let d := Finset.univ.gcd m
  obtain ⟨w, hw, hg⟩ := Finset.extract_gcd m (show Finset.univ.Nonempty from ⟨i, Finset.mem_univ _⟩)
  have hfac (j) : m j = d * w j := hw j (Finset.mem_univ _)
  have hne : d ≠ 0 := fun hd => hmi (by rw [hfac, hd, zero_mul])
  have hwn : w ≠ 0 := fun h => hmi (by rw [hfac, h, Pi.zero_apply, mul_zero])
  have primitive (r : R) (hr : ∀ j, r ∣ w j) : IsUnit r := by
    apply isUnit_of_dvd_one
    rw [← hg]
    exact Finset.dvd_gcd (fun j _ => hr j)
  let c := algebraMap R K d / algebraMap R K b.val
  have hd' : algebraMap R K d ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective R K).ne_iff.mpr hne
  have hc : c ≠ 0 := div_ne_zero hd' hb'
  have hvw (j) : v j = c * algebraMap R K (w j) := by
    change v j = (algebraMap R K d / algebraMap R K b.val) * algebraMap R K (w j)
    rw [div_mul_eq_mul_div, eq_div_iff hb', mul_comm (v j), ← hm, hfac, map_mul]
  refine ⟨w, hwn, primitive, ?_⟩
  intro z
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨r, hr⟩ := integral_scalar_of_primitive R K w z primitive (a * c) (fun j => by
      rw [ha j, hvw, mul_assoc])
    refine ⟨r, funext fun j => (IsFractionRing.injective R K) ?_⟩
    change algebraMap R K (z j) = algebraMap R K (r * w j)
    rw [map_mul, hr, ha j, hvw, mul_assoc]
  · rintro ⟨a, rfl⟩
    refine ⟨algebraMap R K a / c, fun j => ?_⟩
    change algebraMap R K (a * w j) = _
    rw [map_mul, hvw, ← mul_assoc, div_mul_cancel₀ _ hc]

/-- The intersection of the coordinate lattice with a line of the fraction-field vector space. -/
def fractionLineLattice (v : ι → K) : Submodule R (ι → R) where
  carrier := { z | ∃ a : K, ∀ i, algebraMap R K (z i) = a * v i }
  zero_mem' := ⟨0, fun i => by simp⟩
  add_mem' := by
    rintro z y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun i => by simp [ha, hb, add_mul]⟩
  smul_mem' := by
    rintro r z ⟨a, ha⟩
    exact ⟨algebraMap R K r * a, fun i => by simp [ha, mul_assoc]⟩

/-- Torsion-freeness of the quotient holds over every domain, independently of
whether the intersection is free or a direct summand. -/
theorem fractionLineLattice_quotient_isTorsionFree (v : ι → K) :
    Module.IsTorsionFree R ((ι → R) ⧸ fractionLineLattice R K v) := by
  let S := fractionLineLattice R K v
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r q hq
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨m, rfl⟩ := S.mkQ_surjective q
  apply (Submodule.Quotient.mk_eq_zero S).mpr
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero S).mp (show S.mkQ (r • m) = 0 by simpa using hq)
  have hr' : algebraMap R K r ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective R K).ne_iff.mpr hr
  refine ⟨a / algebraMap R K r, fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hr', mul_comm]
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using ha i

/-- The integral intersection of a nonzero generic line over a factorial domain
is isomorphic to the free rank-one module. Its quotient is torsion-free. -/
theorem factorial_fractionLineLattice [UniqueFactorizationMonoid R] [Finite ι] (v : ι → K)
    (hv : v ≠ 0) :
    Nonempty (R ≃ₗ[R] fractionLineLattice R K v) ∧
      Module.IsTorsionFree R ((ι → R) ⧸ fractionLineLattice R K v) := by
  obtain ⟨w, hw, _, h⟩ := factorial_fractionLine_exists_generator R K v hv
  let S := fractionLineLattice R K v
  have hmem (a : R) : a • w ∈ S := (h _).mpr ⟨a, rfl⟩
  let f := (LinearMap.toSpanSingleton R (ι → R) w).codRestrict S hmem
  refine ⟨⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩, fractionLineLattice_quotient_isTorsionFree R K v⟩
  · intro a b hab
    exact smul_left_injective R hw (congrArg Subtype.val hab)
  · intro z
    obtain ⟨a, ha⟩ := (h z.val).mp z.property
    exact ⟨a, Subtype.ext ha.symm⟩


/-- Along the codimension-one part of a regular integral scheme, both the
generic line lattice and its quotient are free. -/
theorem regularLocal_fractionLineLattice_of_dim_le_one [IsRegularLocalRing R] [Finite ι]
    (hdim : ringKrullDim R ≤ 1) (v : ι → K) (hv : v ≠ 0) :
    Nonempty (R ≃ₗ[R] fractionLineLattice R K v) ∧
      Module.Free R ((ι → R) ⧸ fractionLineLattice R K v) := by
  have := principalIdealRing_of_regularLocal_dim_le_one R hdim
  obtain ⟨e, hfree⟩ := factorial_fractionLineLattice R K v hv
  exact ⟨e, Module.free_of_finite_type_torsion_free'⟩

/-- A factorial affine chart suffices for the factoriality of the actual
scheme stalk at each of its points. -/
theorem schemeStalk_factorial_of_affineChart {X : AlgebraicGeometry.Scheme} {U : X.Opens}
    (hU : AlgebraicGeometry.IsAffineOpen U) [UniqueFactorizationMonoid Γ(X, U)]
    (x : X) (hx : x ∈ U) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact UniqueFactorizationMonoid.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _

end Normalizer
