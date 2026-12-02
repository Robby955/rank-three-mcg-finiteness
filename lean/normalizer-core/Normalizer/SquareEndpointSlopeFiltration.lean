import Normalizer.SquareEndpointBundle
import Normalizer.SheafPullbackExtensions
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Data.Finset.Max

/-! The maximal-slope construction on saturated subbundles of a curve
bundle. The degree of each saturation is its Euler degree. An upper bound
on all these degrees follows from the injection on global sections and
Riemann--Roch. No filtration or maximal-slope subspace is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits

private theorem maxInteger {α : Type*} [Nonempty α] (v : α → ℤ) (M : ℤ) (bound : ∀ a, v a ≤ M) :
    ∃ a, ∀ b, v b ≤ v a := by
  have h : BddAbove (Set.range v) := ⟨M, by rintro _ ⟨b,rfl⟩; exact bound b⟩
  obtain ⟨_, ⟨⟨a,rfl⟩,hi⟩⟩ := h.exists_isGreatest_of_nonempty (Set.range_nonempty _)
  exact ⟨a, fun b => hi (Set.mem_range_self b)⟩

/-- Choose the highest degree at each possible rank, then the largest rank
among the maximizers of the slope. This works for arbitrarily many subobjects. -/
private theorem chooseSlope {α : Type*} [Nonempty α] (r : α → ℕ) (d : α → ℤ)
    (R : ℕ) (D : ℤ) (boundedRank : ∀ x, r x ≤ R) (boundedDegree : ∀ x, d x ≤ D) :
    ∃ a, ∀ b, (d b : ℚ) / r b ≤ (d a : ℚ) / r a ∧
      ((d b : ℚ) / r b = (d a : ℚ) / r a → r b ≤ r a) := by
  classical
  let I := Set.range r
  have fi : I.Finite := (Set.finite_Iic R).subset (by rintro _ ⟨x,rfl⟩; exact boundedRank x)
  let : Fintype I := fi.fintype
  let : Nonempty I := (Set.range_nonempty r).to_subtype
  have best (i : I) : ∃ a : α, r a = i ∧ ∀ b, r b = i → d b ≤ d a := by
    let J := {a : α // r a = i}
    let : Nonempty J := by obtain ⟨x,hx⟩ := i.property; exact ⟨x,hx⟩
    obtain ⟨a,ha⟩ := maxInteger (fun x : J => d x.1) D (fun x => boundedDegree x.1)
    exact ⟨a.1,a.2,fun b hb => ha ⟨b,hb⟩⟩
  choose win hw hmax using best
  let s (a : α) := (d a : ℚ) / r a
  have leWin (b : α) (i : I) (hb : r b = i) : s b ≤ s (win i) := by
    simp only [s, hw, hb]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmax i b hb) (Nat.cast_nonneg _)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i : I => s (win i)) Finset.univ_nonempty
  have hm (b : α) : s b ≤ s (win i) :=
    (leWin b ⟨r b, Set.mem_range_self _⟩ rfl).trans (hi _ (Finset.mem_univ _))
  let J := {a : α // s a = s (win i)}
  let : Nonempty J := ⟨⟨win i,rfl⟩⟩
  obtain ⟨a,ha⟩ := maxInteger (fun b : J => (r b.1 : ℤ)) R (fun b => by exact_mod_cast boundedRank b.1)
  exact ⟨a.1,fun b => ⟨(hm b).trans_eq a.2.symm, fun h => by
    exact_mod_cast ha ⟨b, h.trans a.2⟩⟩⟩

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (E : X.Modules)
local notation "η" => genericPoint X
local notation "K" => X.functionField
local notation "Space" => Submodule K (E.presheaf.stalk η)
private abbrev saturation (W : Space) : X.Modules := (schemeGenericSubspaceClosure E W).toSheafOfModules
local notation "sat" => saturation E
private abbrev saturationDegree (W : Space) : ℤ := schemeCurveBundleDegree p (sat W)
local notation "degree" => saturationDegree p E
local notation "r" => Module.finrank K

/-- The actual inclusion of the two saturated sheaves for nested generic subspaces. -/
def schemeEndpointSaturationInclusion {U V : Space} (h : U ≤ V) : sat U ⟶ sat V :=
  schemeGenericSubspaceClosure_lift E V (schemeGenericSubspaceClosure E U).ι
    ((schemeGenericSubspaceClosure_generic_range E U).le.trans h)

instance {U V : Space} (h : U ≤ V) : Mono (schemeEndpointSaturationInclusion E h) := by
  have fac : schemeEndpointSaturationInclusion E h ≫ (schemeGenericSubspaceClosure E V).ι =
      (schemeGenericSubspaceClosure E U).ι := schemeGenericSubspaceClosure_lift_ι ..
  have : Mono (X := (sat U : X.Modules)) (schemeGenericSubspaceClosure E U).ι :=
    inferInstanceAs (Mono (schemeGenericSubspaceClosure E U).ι)
  exact mono_of_mono_fac fac

/-- Slope of an interval in the saturated-subspace lattice. For a proper
inclusion the denominator is positive. -/
def schemeEndpointIntervalSlope (U V : Space) : ℚ :=
  ((degree V : ℚ) - degree U) / ((r V : ℚ) - r U)

/-- The successive terms are actual generic-subspace saturations. The slope
of each interval dominates the slopes of all its nonzero subintervals with
the same left endpoint. Successive factor slopes strictly decrease. -/
inductive SchemeEndpointSlopeFiltration (p : X ⟶ Spec (.of k)) (F : X.Modules) : Submodule X.functionField (F.presheaf.stalk (genericPoint X)) →
    Submodule X.functionField (F.presheaf.stalk (genericPoint X)) → WithTop ℚ → Prop
  | nil (U : Submodule X.functionField (F.presheaf.stalk (genericPoint X))) (b : WithTop ℚ) : SchemeEndpointSlopeFiltration p F U U b
  | step {U V W : Submodule X.functionField (F.presheaf.stalk (genericPoint X))} {b : WithTop ℚ} (strict : U < W) (le : W ≤ V)
      (semistable : ∀ T, U < T → T ≤ W → schemeEndpointIntervalSlope p F U T ≤ schemeEndpointIntervalSlope p F U W)
      (decreasing : (schemeEndpointIntervalSlope p F U W : WithTop ℚ) < b)
      (tail : SchemeEndpointSlopeFiltration p F W V (schemeEndpointIntervalSlope p F U W)) :
      SchemeEndpointSlopeFiltration p F U V b

/-- The saturated subbundle has the dimension of its defining generic subspace. -/
theorem schemeEndpoint_saturation_rank (W : Space) : schemeGenericBundleRank (sat W) = r W := by
  let i : sat W ⟶ E := (schemeGenericSubspaceClosure E W).ι
  have : Mono i := inferInstanceAs (Mono (schemeGenericSubspaceClosure E W).ι)
  have hr := LinearMap.finrank_range_of_inj (schemeModuleStalkMap_injective i η)
  rw [schemeGenericSubspaceClosure_generic_range] at hr
  exact hr.symm

variable [Module.Finite X.functionField (E.presheaf.stalk (genericPoint X))]

/-- The numerical slope used to choose each factor is the degree divided
by the rank of its actual sheaf cokernel. -/
theorem schemeEndpoint_interval_quotient {U V : Space} (le : U ≤ V)
    (finiteU : schemeFiniteCurveCohomology p (sat U)) (finiteV : schemeFiniteCurveCohomology p (sat V)) :
    let Q := cokernel (schemeEndpointSaturationInclusion E le)
    schemeGenericBundleRank Q = r V - r U ∧
      schemeCurveBundleDegree p Q = degree V - degree U ∧
      schemeEndpointIntervalSlope p E U V = (schemeCurveBundleDegree p Q : ℚ) / schemeGenericBundleRank Q := by
  let i := schemeEndpointSaturationInclusion E le
  let S := ShortComplex.cokernelSequence i
  have ex : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel i
      mono_f := inferInstanceAs (Mono (schemeEndpointSaturationInclusion E le))
      epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  let j : sat V ⟶ E := (schemeGenericSubspaceClosure E V).ι
  have : Mono j := inferInstanceAs (Mono (schemeGenericSubspaceClosure E V).ι)
  have finite : Module.Finite K ((sat V).presheaf.stalk η) :=
    Module.Finite.of_injective _ (schemeModuleStalkMap_injective j η)
  have rr : schemeGenericBundleRank (sat U) + schemeGenericBundleRank (cokernel i) =
      schemeGenericBundleRank (sat V) := schemeGenericBundleRank_shortExact S ex finite
  have dd : degree V = degree U + schemeCurveBundleDegree p (cokernel i) :=
    schemeCurveBundleDegree_shortExact p S ex finiteU finiteV finite
  rw [schemeEndpoint_saturation_rank, schemeEndpoint_saturation_rank] at rr
  have qr : schemeGenericBundleRank (cokernel i) = r V - r U := by omega
  have qd : schemeCurveBundleDegree p (cokernel i) = degree V - degree U := by omega
  refine ⟨qr,qd,?_⟩
  change _ = (schemeCurveBundleDegree p (cokernel i) : ℚ) / schemeGenericBundleRank (cokernel i)
  rw [qr, qd, Int.cast_sub, Nat.cast_sub (Submodule.finrank_mono le)]
  rfl

private theorem maximalPiece (U V : Space) (lt : U < V) (D : ℤ)
    (bound : ∀ W : Space, degree W ≤ D) :
    ∃ W, U < W ∧ W ≤ V ∧ ∀ T, U < T → T ≤ V →
      schemeEndpointIntervalSlope p E U T ≤ schemeEndpointIntervalSlope p E U W ∧
      (schemeEndpointIntervalSlope p E U T = schemeEndpointIntervalSlope p E U W → r T ≤ r W) := by
  let J := {W : Space // U < W ∧ W ≤ V}
  let : Nonempty J := ⟨⟨V,lt,le_rfl⟩⟩
  let n (w : J) := r w.1 - r U
  let a (w : J) := degree w.1 - degree U
  obtain ⟨w,hw⟩ := chooseSlope n a (r V) (D - degree U)
    (fun w => (Nat.sub_le ..).trans (Submodule.finrank_mono w.2.2))
    (fun w => sub_le_sub_right (bound _) _)
  have ratio (x : J) : (a x : ℚ) / n x = schemeEndpointIntervalSlope p E U x.1 := by
    simp only [schemeEndpointIntervalSlope, a, n, Int.cast_sub,
      Nat.cast_sub (Submodule.finrank_mono x.2.1.le)]
  refine ⟨w.1, w.2.1, w.2.2, ?_⟩
  intro T hT hV
  let t : J := ⟨T,hT,hV⟩
  obtain ⟨le,eq⟩ := hw t
  rw [ratio t,ratio w] at le eq
  refine ⟨le, fun h => ?_⟩
  have ne := eq h
  change r T - r U ≤ r w.1 - r U at ne
  have := Submodule.finrank_mono w.2.1.le
  omega

private theorem buildFlag (U V : Space) (le : U ≤ V) (D : ℤ)
    (bound : ∀ W : Space, degree W ≤ D) (b : WithTop ℚ)
    (below : ∀ T, U < T → T ≤ V → (schemeEndpointIntervalSlope p E U T : WithTop ℚ) < b) :
    SchemeEndpointSlopeFiltration p E U V b := by
  classical
  generalize measureEq : r V - r U = m
  induction m using Nat.strong_induction_on generalizing U b with
  | h m ih =>
    by_cases eq : U = V
    · subst V
      exact .nil _ _
    obtain ⟨W,uw,wv,best⟩ := maximalPiece p E U V (lt_of_le_of_ne le eq) D bound
    refine .step uw wv (fun T h h' => (best T h (h'.trans wv)).1) (below W uw wv) ?_
    have drop : r V - r W < m := by
      have := Submodule.finrank_lt_finrank_of_lt uw
      have := Submodule.finrank_mono wv
      omega
    apply ih _ drop W wv _ _ rfl
    intro T wt tv
    have rt := Submodule.finrank_lt_finrank_of_lt wt
    have rw' := Submodule.finrank_lt_finrank_of_lt uw
    obtain ⟨le',tie⟩ := best T (uw.trans wt) tv
    have strict := lt_of_le_of_ne le' (fun eq => rt.not_ge (tie eq))
    simp only [WithTop.coe_lt_coe]
    unfold schemeEndpointIntervalSlope at strict ⊢
    have h1 : 0 < (r W : ℚ) - r U := sub_pos.mpr (by exact_mod_cast rw')
    have h2 : 0 < (r T : ℚ) - r W := sub_pos.mpr (by exact_mod_cast rt)
    have h3 : 0 < (r T : ℚ) - r U := by linarith only [h1,h2]
    apply (div_lt_div_iff₀ h2 h1).mpr
    have hcross := (div_lt_div_iff₀ h3 h1).mp strict
    linarith only [hcross]

/-- Any interval of saturated generic subspaces has a decreasing
semistable filtration when its saturations have finite curve cohomology.
The integer degree bound used in the construction is proved from H⁰(E). -/
theorem schemeEndpoint_exists_slopeFiltration (g : ℕ) (hg : 1 ≤ g)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (finiteE : schemeFiniteCurveCohomology p E)
    (finiteSat : ∀ W : Space, schemeFiniteCurveCohomology p (sat W)) (U V : Space) (le : U ≤ V) :
    SchemeEndpointSlopeFiltration p E U V ⊤ := by
  let := schemeModuleCohomologyModule p E 0
  let := schemeGlobalSectionsModuleOfMorphism p E
  let := finiteE.1
  have finE : Module.Finite k Γ(E,⊤) := Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p E)
  refine buildFlag p E U V le ((squareEndpointH0 p E : ℤ) + ((g : ℤ)-1)*schemeGenericBundleRank E) ?_ ⊤
    (fun _ _ _ => WithTop.coe_lt_top _)
  · intro W
    let := schemeGlobalSectionsModuleOfMorphism p (sat W)
    let i : sat W ⟶ E := (schemeGenericSubspaceClosure E W).ι
    have : Mono i := inferInstanceAs (Mono (schemeGenericSubspaceClosure E W).ι)
    have hr := LinearMap.finrank_range_of_inj (schemeModuleStalkMap_injective i η)
    rw [schemeGenericSubspaceClosure_generic_range] at hr
    have hd := squareEndpoint_degree_le_sections p (sat W) g genus (finiteSat W)
    have hs : squareEndpointH0 p (sat W) ≤ squareEndpointH0 p E :=
      LinearMap.finrank_le_finrank_of_injective (f := schemeGlobalSectionsMap p i)
        (schemeModuleSections_injective_of_mono i)
    have hrank : schemeGenericBundleRank (sat W) ≤ schemeGenericBundleRank E := by
      change Module.finrank K _ ≤ Module.finrank K _
      exact hr.symm.le.trans (Submodule.finrank_le W)
    have mul := mul_le_mul_of_nonneg_left (show (schemeGenericBundleRank (sat W) : ℤ) ≤
      schemeGenericBundleRank E by exact_mod_cast hrank) (show 0 ≤ (g : ℤ) - 1 by omega)
    linarith only [hd, (by exact_mod_cast hs : (squareEndpointH0 p (sat W) : ℤ) ≤ squareEndpointH0 p E), mul]

end Normalizer
