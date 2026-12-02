import Normalizer.SquareEndpointPairing
import Normalizer.SquareEndpointTruncation

/-! The two ordinary Harder–Narasimhan truncations in Landesman and Litt,
*Geometric local systems on very general curves and isomonodromy*,
Proposition 6.3.6. A finite flag of scheme modules expresses the filtration by
short exact sequences. Vanishing and the section and degree estimates are
deduced from the corresponding statements on the graded factors. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Abelian

universe u
variable {X : Scheme.{u}}
local notation "H(" A "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) A) n
attribute [local instance] schemeModulesToAbelianSheaves_additive
  schemeModulesToAbelianSheaves_preservesFiniteLimits

/-- A finite flag beginning at a zero scheme module, with each graded factor
satisfying the given predicate. The endpoint of a step is its middle sheaf. -/
inductive SchemeSquareEndpointFlag (P : X.Modules → Prop) : X.Modules → Prop
  | nil {M : X.Modules} (zero : IsZero M) : SchemeSquareEndpointFlag P M
  | step (S : ShortComplex X.Modules) (ex : S.ShortExact)
      (previous : SchemeSquareEndpointFlag P S.X₁) (factor : P S.X₃) :
      SchemeSquareEndpointFlag P S.X₂

private theorem h_vanish_extension (S : ShortComplex X.Modules) (ex : S.ShortExact) (n : ℕ)
    (left : Subsingleton (H(S.X₁,n))) (right : Subsingleton (H(S.X₃,n))) :
    Subsingleton (H(S.X₂,n)) := by
  have surj : Function.Surjective (Sheaf.H.map ((schemeModulesToAbelianSheaves X).map S.f) n) :=
    fun x => Ext.covariant_sequence_exact₂ _ (schemeModulesToAbelianSheaves_shortExact S ex)
      x (right.elim _ _)
  exact surj.subsingleton

/-- Acyclicity in one fixed degree passes from all graded factors to the
filtered sheaf. In degree one this supplies the high-slope truncation. -/
theorem SchemeSquareEndpointFlag.vanishing {P : X.Modules → Prop} {M : X.Modules}
    (flag : SchemeSquareEndpointFlag P M) (n : ℕ)
    (factors : ∀ G, P G → Subsingleton (H(G,n))) : Subsingleton (H(M,n)) := by
  induction flag with
  | nil zero => exact Sheaf.subsingleton_H_of_isZero ((schemeModulesToAbelianSheaves X).map_isZero zero) n
  | step S ex _ graded ih => exact h_vanish_extension S ex n ih (factors _ graded)

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))

/-- Finite-dimensional cohomology in degrees zero and one, together with
vanishing in higher degrees, is closed under extensions of scheme modules. -/
theorem schemeSquareEndpoint_finiteCohomology_extension (S : ShortComplex X.Modules) (ex : S.ShortExact)
    (a : schemeFiniteCurveCohomology p S.X₁) (c : schemeFiniteCurveCohomology p S.X₃) :
    schemeFiniteCurveCohomology p S.X₂ := by
  have finiteAt (n : ℕ)
      (left : letI := schemeModuleCohomologyModule p S.X₁ n; Module.Finite k (H(S.X₁,n)))
      (right : letI := schemeModuleCohomologyModule p S.X₃ n; Module.Finite k (H(S.X₃,n))) :
      let := schemeModuleCohomologyModule p S.X₂ n; Module.Finite k (H(S.X₂,n)) := by
    let := schemeModuleCohomologyModule p S.X₁ n
    let := schemeModuleCohomologyModule p S.X₂ n
    let := schemeModuleCohomologyModule p S.X₃ n
    let f := schemeModuleCohomologyMap p S.f n
    let g := schemeModuleCohomologyMap p S.g n
    have eqr : g.ker = f.range := Function.Exact.linearMap_ker_eq
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₂' _ (schemeModulesToAbelianSheaves_shortExact S ex) n))
    refine ⟨(⊤ : Submodule k (H(S.X₂,n))).fg_of_fg_map_of_fg_inf_ker g (IsNoetherian.noetherian _) ?_⟩
    rw [top_inf_eq, eqr]
    exact Submodule.fg_range f
  exact ⟨finiteAt 0 a.1 c.1, finiteAt 1 a.2.1 c.2.1,
    fun n hn => h_vanish_extension S ex n (a.2.2 n hn) (c.2.2 n hn)⟩

private theorem finite_cohomology_zero {M : X.Modules} (z : IsZero M) :
    schemeFiniteCurveCohomology p M := by
  have van (n : ℕ) := Sheaf.subsingleton_H_of_isZero ((schemeModulesToAbelianSheaves X).map_isZero z) n
  let := schemeModuleCohomologyModule p M 0
  let := schemeModuleCohomologyModule p M 1
  exact ⟨inferInstance, inferInstance, fun n _ => van n⟩

/-- Finiteness of curve cohomology, including vanishing in degree at least
two, is inherited from the graded factors. -/
theorem SchemeSquareEndpointFlag.finiteCohomology {P : X.Modules → Prop} {M : X.Modules}
    (flag : SchemeSquareEndpointFlag P M) (factors : ∀ G, P G → schemeFiniteCurveCohomology p G) :
    schemeFiniteCurveCohomology p M := by
  induction flag with
  | nil zero => exact finite_cohomology_zero p zero
  | step S ex _ graded ih => exact schemeSquareEndpoint_finiteCohomology_extension p S ex ih (factors _ graded)

/-- Sections of the middle sheaf of a short exact sequence have dimension at most
the sum of the dimensions for the outer sheaves. -/
theorem schemeSquareEndpoint_h0_le_add (S : ShortComplex X.Modules) (ex : S.ShortExact)
    (a : schemeFiniteCurveCohomology p S.X₁) (b : schemeFiniteCurveCohomology p S.X₂)
    (c : schemeFiniteCurveCohomology p S.X₃) :
    squareEndpointH0 p S.X₂ ≤ squareEndpointH0 p S.X₁ + squareEndpointH0 p S.X₃ := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := a.1
  let := b.1
  let := c.1
  let f := schemeModuleCohomologyMap p S.f 0
  let g := schemeModuleCohomologyMap p S.g 0
  have eqr : g.ker = f.range := Function.Exact.linearMap_ker_eq
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₂' _ (schemeModulesToAbelianSheaves_shortExact S ex) 0))
  have rank := g.finrank_range_add_finrank_ker
  rw [eqr] at rank
  have hA := f.finrank_range_le
  have hC := Submodule.finrank_le g.range
  let := schemeGlobalSectionsModuleOfMorphism p S.X₁
  let := schemeGlobalSectionsModuleOfMorphism p S.X₂
  let := schemeGlobalSectionsModuleOfMorphism p S.X₃
  change Module.finrank k _ ≤ Module.finrank k _ + Module.finrank k _
  rw [← (schemeModuleCohomologyEquiv₀ p S.X₂).finrank_eq,
    ← (schemeModuleCohomologyEquiv₀ p S.X₁).finrank_eq, ← (schemeModuleCohomologyEquiv₀ p S.X₃).finrank_eq]
  omega

variable [IsIntegral X]
local notation "η" => genericPoint X
local notation "rk" => schemeGenericBundleRank (X := X)
local notation "deg" => schemeCurveBundleDegree p

/-- The two numerical bounds on a low-slope factor, with the finiteness
needed for its ordinary section, degree and rank computations. -/
structure SchemeSquareEndpointLowBounds (g : ℕ) (M : X.Modules) : Prop where
  finiteCohomology : schemeFiniteCurveCohomology p M
  finiteRank : Module.Finite X.functionField (M.presheaf.stalk η)
  upper : deg M ≤ (2*(g : ℤ)-2)*rk M
  clifford : 2*(squareEndpointH0 p M : ℤ) ≤ deg M + 2*rk M

private theorem finite_generic_extension (S : ShortComplex X.Modules) (ex : S.ShortExact)
    (a : Module.Finite X.functionField (S.X₁.presheaf.stalk η))
    (c : Module.Finite X.functionField (S.X₃.presheaf.stalk η)) :
    Module.Finite X.functionField (S.X₂.presheaf.stalk η) := by
  have : Mono S.f := ex.mono_f
  let e : cokernel S.f ≅ S.X₃ := (cokernelIsCokernel S.f).coconePointUniqueUpToIso ex.gIsCokernel
  let : Module.Finite X.functionField ((cokernel S.f).presheaf.stalk η) :=
    Module.Finite.equiv (schemeModuleStalkIso e η).symm
  exact Module.Finite.of_exact (LinearMap.exact_iff.mpr (sheaf_cokernel_stalk_ker_eq_range S.f η))
    (sheaf_cokernel_stalk_surjective S.f η)

private theorem lowBounds_zero (g : ℕ) {M : X.Modules} (z : IsZero M) : SchemeSquareEndpointLowBounds p g M := by
  let := schemeModuleCohomologyModule p M 0
  let := schemeModuleCohomologyModule p M 1
  let := schemeGlobalSectionsModuleOfMorphism p M
  have van (n : ℕ) := Sheaf.subsingleton_H_of_isZero ((schemeModulesToAbelianSheaves X).map_isZero z) n
  have stalk : Subsingleton (M.presheaf.stalk η) :=
    AddCommGrpCat.subsingleton_of_isZero ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} η).map_isZero z)
  have finite := finite_cohomology_zero p z
  have rank : rk M = 0 := Module.finrank_eq_zero_of_subsingleton ..
  have h₀ : squareEndpointH0 p M = 0 := (schemeModuleCohomologyEquiv₀ p M).finrank_eq.symm.trans
    (Module.finrank_eq_zero_of_subsingleton ..)
  have euler := schemeModuleCohomologyEuler_eq_zero_sub_one p M finite.1 finite.2.1 finite.2.2
  have degree : deg M = 0 := by
    simp [schemeCurveBundleDegree, rank, euler, Module.finrank_eq_zero_of_subsingleton]
  exact ⟨finite, inferInstance, by simp [degree, rank], by simp [degree, rank, h₀]⟩

/-- The doubled Clifford inequality and upper degree bound pass through an
arbitrary extension. The section bound uses exactness at the middle H⁰. -/
theorem SchemeSquareEndpointLowBounds.extension {g : ℕ} (S : ShortComplex X.Modules)
    (ex : S.ShortExact) (a : SchemeSquareEndpointLowBounds p g S.X₁)
    (c : SchemeSquareEndpointLowBounds p g S.X₃) : SchemeSquareEndpointLowBounds p g S.X₂ := by
  have fin := schemeSquareEndpoint_finiteCohomology_extension p S ex a.finiteCohomology c.finiteCohomology
  have finRank := finite_generic_extension S ex a.finiteRank c.finiteRank
  have rank := schemeGenericBundleRank_shortExact S ex finRank
  have degree := schemeCurveBundleDegree_shortExact p S ex a.finiteCohomology fin finRank
  have sections : (squareEndpointH0 p S.X₂ : ℤ) ≤ squareEndpointH0 p S.X₁ + squareEndpointH0 p S.X₃ := by
    exact_mod_cast schemeSquareEndpoint_h0_le_add p S ex a.finiteCohomology fin c.finiteCohomology
  refine ⟨fin, finRank, ?_, ?_⟩
  · rw [degree, ← rank, Nat.cast_add, mul_add]
    exact add_le_add a.upper c.upper
  · rw [degree, ← rank, Nat.cast_add]
    linarith only [sections, a.clifford, c.clifford]

/-- On a finite low-slope HN flag it suffices to verify the Clifford and
slope estimates on each graded factor. This includes the empty flag. -/
theorem SchemeSquareEndpointFlag.lowBounds {P : X.Modules → Prop} {M : X.Modules}
    (flag : SchemeSquareEndpointFlag P M) (g : ℕ)
    (factors : ∀ G, P G → SchemeSquareEndpointLowBounds p g G) : SchemeSquareEndpointLowBounds p g M := by
  induction flag with
  | nil zero => exact lowBounds_zero p g zero
  | step S ex _ graded ih => exact SchemeSquareEndpointLowBounds.extension p S ex ih (factors _ graded)

end Normalizer
