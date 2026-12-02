import Normalizer.SheafExtensionCohomology
import Normalizer.SectionDegreeFormula
import Normalizer.ProperLineSectionsFinite
import Normalizer.ProperSmoothCurveVanishing
import Normalizer.CurveMapExistence

/-! Cohomology and degree across an inclusion with an acyclic quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Abelian
attribute [local instance] schemeModulesToAbelianSheaves_additive
  schemeModulesToAbelianSheaves_preservesFiniteLimits
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
local notation "H(" A "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) A) n

/-- Finiteness and vanishing needed to compute Euler characteristic in degrees zero and one. -/
def schemeFiniteCurveCohomology (A : X.Modules) : Prop :=
  (letI := schemeModuleCohomologyModule p A 0; Module.Finite k (H(A,0))) ∧
  (letI := schemeModuleCohomologyModule p A 1; Module.Finite k (H(A,1))) ∧
  ∀ n : ℕ, 2 ≤ n → Subsingleton (H(A,n))

/-- Finite-dimensional degree-zero cohomology and vanishing in every positive degree. -/
def schemeFiniteAcyclicCohomology (T : X.Modules) : Prop :=
  (letI := schemeModuleCohomologyModule p T 0; Module.Finite k (H(T,0))) ∧
  ∀ n : ℕ, Subsingleton (H(T,n+1))

variable (S : ShortComplex X.Modules) (hS : S.ShortExact)
local notation "δ" => schemeModuleShortExactCohomologyδLinear p S hS

include hS in
private theorem cohomology_exact_middle (n : ℕ) :
    letI := schemeModuleCohomologyModule p S.X₁ n
    letI := schemeModuleCohomologyModule p S.X₂ n
    letI := schemeModuleCohomologyModule p S.X₃ n
    (schemeModuleCohomologyMap p S.g n).ker = (schemeModuleCohomologyMap p S.f n).range := by
  let := schemeModuleCohomologyModule p S.X₁ n
  let := schemeModuleCohomologyModule p S.X₂ n
  let := schemeModuleCohomologyModule p S.X₃ n
  ext x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₂ _ (schemeModulesToAbelianSheaves_shortExact S hS) x hx
  · rintro ⟨z, rfl⟩
    change (z.comp (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map S.f)) (add_zero n)).comp
      (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map S.g)) (add_zero n) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    have := schemeModulesToAbelianSheaves_additive X
    exact (congrArg (fun q => z.comp (Ext.mk₀ q) (add_zero n))
      (S.map (schemeModulesToAbelianSheaves X)).zero).trans (by simp)

include hS in
private theorem cohomology_exact_after_boundary :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p S.X₂ 1
    (schemeModuleCohomologyMap p S.f 1).ker = (δ).range := by
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  ext x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₁ _ (schemeModulesToAbelianSheaves_shortExact S hS) x hx rfl
  · rintro ⟨z, rfl⟩
    change (z.comp (schemeModulesToAbelianSheaves_shortExact S hS).extClass (zero_add 1)).comp
      (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map S.f)) (add_zero 1) = 0
    rw [Ext.comp_assoc_of_third_deg_zero]
    exact (congrArg (fun q => z.comp q (zero_add 1))
      (schemeModulesToAbelianSheaves_shortExact S hS).extClass_comp).trans (by simp)

include hS in
private theorem cohomology_injective_zero :
    Function.Injective (schemeModuleCohomologyMap p S.f 0) := by
  have : Mono ((schemeModulesToAbelianSheaves X).map S.f) := (schemeModulesToAbelianSheaves_shortExact S hS).mono_f
  exact Ext.postcomp_mk₀_injective_of_mono _ ((schemeModulesToAbelianSheaves X).map S.f)

include hS in
private theorem cohomology_surjective_of_quotient (n : ℕ) (ht : Subsingleton (H(S.X₃,n))) :
    Function.Surjective (schemeModuleCohomologyMap p S.f n) := fun x =>
  Ext.covariant_sequence_exact₂ _ (schemeModulesToAbelianSheaves_shortExact S hS) x (ht.elim _ _)

include hS in
private theorem cohomology_injective_of_quotient (n : ℕ) (ht : Subsingleton (H(S.X₃,n))) :
    Function.Injective (schemeModuleCohomologyMap p S.f (n+1)) := by
  let := schemeModuleCohomologyModule p S.X₁ (n+1)
  let := schemeModuleCohomologyModule p S.X₂ (n+1)
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ (schemeModulesToAbelianSheaves_shortExact S hS) x hx
    (n₀ := n) rfl
  rw [ht.elim y 0, Ext.zero_comp] at hy
  exact hy.symm

private theorem finite_of_ker_eq_range {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] [Module.Finite k A] [Module.Finite k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (he : g.ker = f.range) : Module.Finite k B := by
  refine ⟨(⊤ : Submodule k B).fg_of_fg_map_of_fg_inf_ker g (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, he]
  exact Submodule.fg_range f

include hS in
/-- An acyclic quotient with finite H⁰ preserves finiteness and curve vanishing in
both directions, including when neither line has a global section. -/
theorem schemeFiniteCurveCohomology_iff_of_acyclic_quotient
    (ht : schemeFiniteAcyclicCohomology p S.X₃) :
    schemeFiniteCurveCohomology p S.X₁ ↔ schemeFiniteCurveCohomology p S.X₂ := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  have := ht.1
  constructor
  · rintro ⟨h₀, h₁, hv⟩
    refine ⟨finite_of_ker_eq_range _ _ (cohomology_exact_middle p S hS 0),
      Module.Finite.of_surjective _ (cohomology_surjective_of_quotient p S hS 1 (ht.2 0)), ?_⟩
    intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have := hv (i+1) hn
    exact (cohomology_surjective_of_quotient p S hS _ (ht.2 i)).subsingleton
  · rintro ⟨h₀, h₁, hv⟩
    refine ⟨Module.Finite.of_injective _ (cohomology_injective_zero p S hS),
      finite_of_ker_eq_range _ _ (cohomology_exact_after_boundary p S hS), ?_⟩
    intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have := hv (j+1+1) hn
    exact (cohomology_injective_of_quotient p S hS _ (ht.2 j)).subsingleton

include hS in
/-- The increment of the actual Euler characteristic is the finite quotient's H⁰ dimension. -/
theorem schemeEuler_difference_of_acyclic_quotient
    (hA : schemeFiniteCurveCohomology p S.X₁) (ht : schemeFiniteAcyclicCohomology p S.X₃) :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    schemeModuleCohomologyEuler p S.X₂ - schemeModuleCohomologyEuler p S.X₁ =
      (Module.finrank k (H(S.X₃,0)) : ℤ) := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  obtain ⟨a₀, a₁, av⟩ := hA
  obtain ⟨b₀, b₁, bv⟩ := (schemeFiniteCurveCohomology_iff_of_acyclic_quotient p S hS ht).mp ⟨a₀,a₁,av⟩
  have := ht.1
  have r₀ := (schemeModuleCohomologyMap p S.g 0).finrank_range_add_finrank_ker
  have rd := (δ).finrank_range_add_finrank_ker
  have r₁ := (schemeModuleCohomologyMap p S.f 1).finrank_range_add_finrank_ker
  rw [cohomology_exact_middle p S hS, LinearMap.finrank_range_of_inj (cohomology_injective_zero p S hS)] at r₀
  rw [schemeModuleShortExactCohomologyδ_ker_eq_range] at rd
  rw [cohomology_exact_after_boundary p S hS, LinearMap.range_eq_top.mpr
    (cohomology_surjective_of_quotient p S hS 1 (ht.2 0)), finrank_top] at r₁
  rw [schemeModuleCohomologyEuler_eq_zero_sub_one p S.X₁ a₀ a₁ av,
    schemeModuleCohomologyEuler_eq_zero_sub_one p S.X₂ b₀ b₁ bv]
  omega

include hS in
/-- Equality in the H⁰ dimension bound of a short exact sequence forces every
global cohomology class of the quotient to lift. -/
theorem schemeH0_surjective_of_finrank_add
    (hB : letI := schemeModuleCohomologyModule p S.X₂ 0; Module.Finite k (H(S.X₂,0)))
    (hC : letI := schemeModuleCohomologyModule p S.X₃ 0; Module.Finite k (H(S.X₃,0)))
    (hd : letI := schemeModuleCohomologyModule p S.X₁ 0
          letI := schemeModuleCohomologyModule p S.X₂ 0
          letI := schemeModuleCohomologyModule p S.X₃ 0
          Module.finrank k (H(S.X₂,0)) = Module.finrank k (H(S.X₁,0)) + Module.finrank k (H(S.X₃,0))) :
    Function.Surjective (schemeModuleCohomologyMap p S.g 0) := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  have eqn := (schemeModuleCohomologyMap p S.g 0).finrank_range_add_finrank_ker
  rw [cohomology_exact_middle p S hS, LinearMap.finrank_range_of_inj (cohomology_injective_zero p S hS)] at eqn
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

/-- A sheaf isomorphism induces a linear equivalence for the base-field action on cohomology. -/
def schemeModuleCohomologyIsoLinear {A B : X.Modules} (e : A ≅ B) (n : ℕ) :
    letI := schemeModuleCohomologyModule p A n
    letI := schemeModuleCohomologyModule p B n
    H(A,n) ≃ₗ[k] H(B,n) := by
  letI := schemeModuleCohomologyModule p A n
  letI := schemeModuleCohomologyModule p B n
  let iso := (schemeModulesToAbelianSheaves X).mapIso e
  exact { schemeModuleCohomologyMap p e.hom n with
    invFun := schemeModuleCohomologyMap p e.inv n
    left_inv := fun x => by
      change Sheaf.H.map iso.inv n (Sheaf.H.map iso.hom n x) = x
      rw [← Sheaf.H.map_comp_apply, iso.hom_inv_id, Sheaf.H.map_id_apply]
    right_inv := fun y => by
      change Sheaf.H.map iso.hom n (Sheaf.H.map iso.inv n y) = y
      rw [← Sheaf.H.map_comp_apply, iso.inv_hom_id, Sheaf.H.map_id_apply] }

/-- Finite acyclic cohomology transports through a sheaf isomorphism. -/
theorem schemeFiniteAcyclicCohomology_of_iso {A B : X.Modules} (e : A ≅ B)
    (h : schemeFiniteAcyclicCohomology p A) : schemeFiniteAcyclicCohomology p B := by
  let := schemeModuleCohomologyModule p A 0
  let := schemeModuleCohomologyModule p B 0
  have := h.1
  refine ⟨Module.Finite.equiv (schemeModuleCohomologyIsoLinear p e 0), fun n => ?_⟩
  have := h.2 n
  exact (schemeModuleCohomologyIsoLinear p e.symm (n+1)).injective.subsingleton

/-- The structure sheaf supplies the base case for passing between lines by finite modifications. -/
theorem properSmoothCurve_unit_finiteCurveCohomology [IsIntegral X] [IsAlgClosed k] [IsProper p]
    [Smooth p] (hdim : topologicalKrullDim X ≤ 1) :
    schemeFiniteCurveCohomology p (SheafOfModules.unit X.ringCatSheaf) :=
  ⟨properCurve_lineH0_finite_of_lineCharts _ p (fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩) hdim,
    properSmoothCurve_unit_H1_finite p hdim, properSmoothCurve_higherCohomology_subsingleton p hdim⟩

end Normalizer
