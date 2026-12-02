import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Supported denominator clearing in an injective module. The annihilator
condition is preserved, so this can correct one principal-open section
without disturbing sections on other opens. It is not itself flasqueness. -/
noncomputable section
namespace Normalizer
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- Noetherianness stabilizes the annihilators of successive multiples
of one element, without a finiteness assumption on its ambient module. -/
theorem annihilator_smul_pow_stabilizes [IsNoetherianRing R] (a : R) (m : M) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ r : R,
      r • (a ^ (N + n) • m) = 0 ↔ r • (a ^ N • m) = 0 := by
  let K : ℕ →o Submodule R R :=
    { toFun := fun n => (LinearMap.toSpanSingleton R M (a ^ n • m)).ker
      monotone' := by
        intro p q hp r hr
        change r • (a ^ p • m) = 0 at hr
        change r • (a ^ q • m) = 0
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [pow_add, mul_smul, smul_comm (a ^ p) (a ^ d),
          smul_comm r (a ^ d), hr, smul_zero] }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) K
  refine ⟨N, fun n r => ?_⟩
  change r ∈ K (N + n) ↔ r ∈ K N
  rw [hN (N + n) (Nat.le_add_right N n)]

/-- In an injective module over a Noetherian ring, a fraction of an element
annihilated by `J` has a representative still annihilated by `J`.
The equality is stated by clearing a power of the denominator. -/
theorem injective_supported_denominator_clearing [IsNoetherianRing R]
    [Module.Injective R M] (J : Ideal R) (a : R) (m : M) (n : ℕ)
    (hm : ∀ r ∈ J, r • m = 0) :
    ∃ x : M, (∀ r ∈ J, r • x = 0) ∧
      ∃ N : ℕ, a ^ N • (a ^ n • x - m) = 0 := by
  obtain ⟨N, hN⟩ := annihilator_smul_pow_stabilizes a m
  have hwell (r : R) (hr : r • a ^ (N + n) = 0) :
      r • (a ^ N • m) = 0 := by
    apply (hN n r).mp
    change r * a ^ (N + n) = 0 at hr
    rw [smul_smul, hr, zero_smul]
  let f : R →ₗ.[R] M := LinearPMap.mkSpanSingleton' (a ^ (N + n)) (a ^ N • m) hwell
  let g : R →ₗ.[R] M := { domain := J, toFun := 0 }
  have hagree (x : f.domain) (y : g.domain) (hxy : (x : R) = y) : f x = g y := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    have hj : r • a ^ (N + n) ∈ J := by rw [hr, hxy]; exact y.property
    have hz : r • (a ^ N • m) = 0 := by
      apply (hN n r).mp
      simpa only [smul_smul, smul_eq_mul] using hm _ hj
    have hx : x = ⟨r • a ^ (N + n), by rw [hr]; exact x.property⟩ :=
      Subtype.ext hr.symm
    rw [hx]
    simpa only [f, LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, g,
      LinearPMap.mk_apply, LinearMap.zero_apply] using hz
  let h := f.sup g hagree
  obtain ⟨b, hb⟩ := Module.Injective.out h.domain.subtype Subtype.val_injective h.toFun
  have heval (r : R) : b r = r • b 1 := by
    simpa only [smul_eq_mul, mul_one] using b.map_smul r 1
  refine ⟨b 1, ?_, N, ?_⟩
  · intro r hr
    have hrh : r ∈ h.domain := (le_sup_right : g.domain ≤ f.domain ⊔ g.domain) hr
    have hg : g ⟨r, hr⟩ = h ⟨r, hrh⟩ :=
      (f.right_le_sup g hagree).2 rfl
    have hbr : b r = h ⟨r, hrh⟩ := hb ⟨r, hrh⟩
    rw [← heval, hbr, ← hg]
    rfl
  · have ha : a ^ (N + n) ∈ f.domain := Submodule.mem_span_singleton_self _
    have hah : a ^ (N + n) ∈ h.domain :=
      (le_sup_left : f.domain ≤ f.domain ⊔ g.domain) ha
    have hf : f ⟨a ^ (N + n), ha⟩ = h ⟨a ^ (N + n), hah⟩ :=
      (f.left_le_sup g hagree).2 rfl
    have haeq : a ^ (N + n) • b 1 = a ^ N • m := by
      have hba : b (a ^ (N + n)) = h ⟨a ^ (N + n), hah⟩ := hb ⟨a ^ (N + n), hah⟩
      rw [← heval, hba, ← hf]
      exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
    rw [smul_sub, ← mul_smul, ← pow_add, haeq, sub_self]

end Normalizer
