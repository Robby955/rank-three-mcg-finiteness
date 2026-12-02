import Mathlib.Tactic.Module

/-! A compatible-fraction residual identity for finite affine patching. -/

namespace Normalizer

/-- Pairwise fraction compatibility and an existing localized lift force the
remaining fraction residual to be killed by the displayed power. -/
theorem compatible_fraction_residual
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g : R) (mi mj x : M) (n a b : ℕ)
    (hpair : (f * g) ^ a • (g ^ n • mi - f ^ n • mj) = 0)
    (hold : g ^ b • (g ^ n • x - mj) = 0) :
    g ^ (a + b + n) • (f ^ a • (mi - f ^ n • x)) = 0 := by
  calc
    g ^ (a + b + n) • (f ^ a • (mi - f ^ n • x)) =
        g ^ b • ((f * g) ^ a • (g ^ n • mi - f ^ n • mj)) -
          (f ^ (a + n) * g ^ a) • (g ^ b • (g ^ n • x - mj)) := by
      simp only [smul_sub, smul_smul, mul_pow, pow_add]
      module
    _ = 0 := by rw [hpair, hold]; simp

end Normalizer
