import Normalizer.InjectiveSupportedLocalization
import Normalizer.FractionResidual

/-! Finite compatible fractions in an injective module over a Noetherian
ring have one simultaneous representative. No unit-ideal hypothesis on
the denominators is imposed. -/
noncomputable section
namespace Normalizer
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
variable [IsNoetherianRing R] [Module.Injective R M]

/-- Simultaneous extension of compatible fractions indexed by a finite set.
The induction preserves all earlier fractions using a supported correction. -/
theorem injective_finset_fraction_patching {ι : Type u}
    (f : ι → R) (m : ι → M) (n : ℕ) (s : Finset ι)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, ∃ N : ℕ,
      (f i * f j) ^ N • ((f j) ^ n • m i - (f i) ^ n • m j) = 0) :
    ∃ x : M, ∀ i ∈ s, ∃ N : ℕ, (f i) ^ N • ((f i) ^ n • x - m i) = 0 := by
  classical
  revert hcompat
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    intro hcompat
    obtain ⟨x, hx⟩ := ih (fun j hj k hk =>
      hcompat j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    let w := m i - (f i) ^ n • x
    have hkill (j : s) : ∃ a b : ℕ, (f j) ^ b • ((f i) ^ a • w) = 0 := by
      obtain ⟨a, ha⟩ := hcompat i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem j.property)
      obtain ⟨b, hb⟩ := hx j j.property
      exact ⟨a, a + b + n, compatible_fraction_residual (f i) (f j)
        (m i) (m j) x n a b ha hb⟩
    choose p q hpq using hkill
    let K := ⨆ j : s, p j
    let w' := (f i) ^ K • w
    let J : Ideal R := Ideal.span (Set.range (fun j : s => (f j) ^ q j))
    have hgen (j : s) : (f j) ^ q j • w' = 0 := by
      have hle : p j ≤ K := le_ciSup (Finite.bddAbove_range _) j
      have he : K = (K - p j) + p j := (Nat.sub_add_cancel hle).symm
      change (f j) ^ q j • ((f i) ^ K • w) = 0
      rw [he, pow_add, mul_smul, smul_comm ((f j) ^ q j) ((f i) ^ (K - p j)),
        hpq j, smul_zero]
    have hJ : J ≤ (LinearMap.toSpanSingleton R M w').ker := by
      apply Ideal.span_le.mpr
      rintro r ⟨j, rfl⟩
      exact hgen j
    obtain ⟨y, hyJ, N, hy⟩ := injective_supported_denominator_clearing
      J (f i) w' (n + K) (fun r hr => hJ hr)
    have hyi : (f i) ^ (N + K) • ((f i) ^ n • y - w) = 0 := by
      change (f i) ^ N • ((f i) ^ (n + K) • y - (f i) ^ K • w) = 0 at hy
      rw [pow_add, mul_smul, smul_comm ((f i) ^ n) ((f i) ^ K)] at hy
      rw [pow_add, mul_smul, smul_sub]
      exact hy
    refine ⟨x + y, fun j hj => ?_⟩
    obtain hji | hj := Finset.mem_insert.mp hj
    · subst j
      refine ⟨N + K, ?_⟩
      have he : (f i) ^ n • (x + y) - m i = (f i) ^ n • y - w := by
        dsimp only [w]
        rw [smul_add]
        abel
      rwa [he]
    · obtain ⟨b, hb⟩ := hx j hj
      have hy0 : (f j) ^ q ⟨j, hj⟩ • y = 0 :=
        hyJ _ (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
      refine ⟨b + q ⟨j, hj⟩, ?_⟩
      have he : (f j) ^ n • (x + y) - m j =
          ((f j) ^ n • x - m j) + (f j) ^ n • y := by
        rw [smul_add]
        abel
      have hleft : (f j) ^ (b + q ⟨j, hj⟩) • ((f j) ^ n • x - m j) = 0 := by
        rw [pow_add, mul_smul, smul_comm, hb, smul_zero]
      have hright : (f j) ^ (b + q ⟨j, hj⟩) • ((f j) ^ n • y) = 0 := by
        rw [pow_add, mul_smul, smul_comm ((f j) ^ q ⟨j, hj⟩) ((f j) ^ n),
          hy0, smul_zero, smul_zero]
      rw [he, smul_add, hleft, hright, add_zero]

/-- Compatible fractions over any finite family have a common global
representative in an injective module over a Noetherian ring. -/
theorem injective_finite_fraction_patching {ι : Type u} [Finite ι]
    (f : ι → R) (n : ℕ) (m : ι → M)
    (hcompat : ∀ i j, ∃ N : ℕ,
      (f i * f j) ^ N • ((f j) ^ n • m i - (f i) ^ n • m j) = 0) :
    ∃ x : M, ∀ i, ∃ N : ℕ, (f i) ^ N • ((f i) ^ n • x - m i) = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := injective_finset_fraction_patching f m n Finset.univ
    (fun i _ j _ => hcompat i j)
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩

end Normalizer
