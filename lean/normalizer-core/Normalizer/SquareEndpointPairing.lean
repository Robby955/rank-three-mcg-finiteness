import Normalizer.CurveBundleDegree
import Mathlib.Tactic.Linarith

/-! The equality case of the section estimate for the rank of a parabolic
pairing. The two geometric inequalities on the HN quotient are the ordinary
Clifford estimate and the quotient-slope bound of Landesman and Litt,
*Geometric local systems on very general curves and isomonodromy*,
Lemmas 6.2.1, 6.3.4 and Proposition 6.3.6. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))

/-- Dimension of the global sections with their scalars from the structure morphism. -/
def squareEndpointH0 (F : X.Modules) : ℕ :=
  letI := schemeGlobalSectionsModuleOfMorphism p F
  Module.finrank k Γ(F, ⊤)

/-- Rank of the linear map on global sections induced by a sheaf morphism. -/
def squareEndpointSectionRank {F L : X.Modules} (f : F ⟶ L) : ℕ :=
  letI := schemeGlobalSectionsModuleOfMorphism p F
  letI := schemeGlobalSectionsModuleOfMorphism p L
  Module.finrank k (schemeGlobalSectionsMap p f).range

/-- Riemann--Roch in Euler-degree notation, retaining the nonnegative H¹
term as an inequality for the actual global sections. -/
theorem squareEndpoint_degree_le_sections (F : X.Modules) (g : ℕ)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (finite : schemeFiniteCurveCohomology p F) :
    schemeCurveBundleDegree p F + (1 - (g : ℤ)) * schemeGenericBundleRank F ≤ squareEndpointH0 p F := by
  let _ := schemeModuleCohomologyModule p F 0
  let _ := schemeModuleCohomologyModule p F 1
  let _ := schemeGlobalSectionsModuleOfMorphism p F
  obtain ⟨h₀,h₁,higher⟩ := finite
  have e := schemeModuleCohomologyEuler_eq_zero_sub_one p F h₀ h₁ higher
  rw [(schemeModuleCohomologyEquiv₀ p F).finrank_eq] at e
  rw [schemeCurveBundleDegree, genus, mul_comm _ (1 - (g : ℤ)), sub_add_cancel, e]
  exact sub_le_self _ (Int.natCast_nonneg _)

/-- The quotient by the positive-slope HN piece has ranks m and b for the
ambient and generated bundles. RR, the section deficit, the lower quotient
slope and Clifford's inequality imply that endpoint equality kills the
discarded rank h and leaves a corank-one generated subbundle. -/
theorem squareEndpoint_forced_ranks {g d a h m b s qSections uSections degQ degU : ℤ}
    (genus : 2 ≤ g) (proper : a < d) (high : 0 ≤ h)
    (ambientRank : m + h = d) (subRank : b + h = a)
    (deficit : qSections = uSections + s)
    (rr : degQ + (1-g)*m ≤ qSections)
    (lower : (2*g-2)*m ≤ degQ)
    (clifford : 2*uSections ≤ degU + 2*b)
    (upper : degU ≤ (2*g-2)*b)
    (endpoint : d + s ≤ g) : h = 0 ∧ a + 1 = d ∧ d + s = g := by
  have bound : g*(d-a) ≤ d-h+s := by
    rw [← ambientRank, ← subRank]
    nlinarith only [rr,lower,clifford,upper,deficit]
  have one : 1 ≤ d-a := by omega
  have twice : d-a ≤ 1 := by
    by_contra! contra
    have pos := mul_le_mul_of_nonneg_left (show 2 ≤ d-a by omega) (show 0 ≤ g by omega)
    omega
  have corank : d-a = 1 := by omega
  rw [corank,mul_one] at bound
  omega

/-- Once the HN piece vanishes, the full section count forces zero total
parabolic weight and equality of the ordinary slopes, expressed without
division by the ranks. -/
theorem squareEndpoint_forced_degrees {g d a s fSections aSections degF degA : ℤ}
    (corank : a+1 = d) (endpoint : d+s = g)
    (deficit : fSections = aSections+s)
    (rr : degF+(1-g)*d ≤ fSections) (weights : (2*g-2)*d ≤ degF)
    (clifford : 2*aSections ≤ degA+2*a) (upper : degA ≤ (2*g-2)*a) :
    degF = (2*g-2)*d ∧ degA = (2*g-2)*a := by
  subst d
  subst g
  constructor <;> nlinarith only [rr, weights, clifford, upper, deficit]

/-- Nonnegative weights with positive multiplicities all vanish when
the degree computation forces their total to vanish. -/
theorem squareEndpoint_weights_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) (mult : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 < mult i) (total : ∑ i, (mult i : ℝ)*w i = 0) :
    ∀ i, w i = 0 := by
  have terms := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i))).mp total
  intro i
  exact (mul_eq_zero.mp (terms i (Finset.mem_univ _))).resolve_left (Nat.cast_ne_zero.mpr (hm i).ne')

end Normalizer
