import Normalizer.SectionZeroExact
import Normalizer.SectionCohomologyDimension
import Normalizer.ModulePushforwardSections

/-! Actual scalar-divisor cohomology on a proper integral curve.
The sequence is the specified dual evaluation L∨ → O_X → i_*O_D.
No kernel bound, cohomology finiteness, or degree-length comparison is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Abelian
attribute [local instance] schemeModulesToAbelianSheaves_additive
  schemeModulesToAbelianSheaves_preservesFiniteLimits
universe u v

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type v} [Finite ι] (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0)

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "M" => schemeDualSheaf L
local notation "I" => schemeSectionZeroIdeal (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "R" => closedSubschemeStructureSheaf I
local notation "T" => schemeModulesToAbelianSheaves X
local notation "S" => schemeSectionDualZeroComplex L U e hU s
local notation "H⁰(" N ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) N) 0
local notation "H¹(" N ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) N) 1
local notation "f" => schemeModuleCohomologyMap p (schemeSectionDualEvaluation L s) 1
local notation "g" => schemeModuleCohomologyMap p (closedSubschemeStructureMap I) 0

include hs in
/-- The original scalar-divisor sequence stays short exact as abelian sheaves. -/
theorem schemeSectionScalarAbelianComplex_shortExact :
    ((S).map T).ShortExact :=
  schemeModulesToAbelianSheaves_shortExact S
    (schemeSectionDualZeroComplex_shortExact L U e hU s hs)

/-- Connecting map of the actual scalar-divisor extension, linear for the
original structure-morphism actions on actual sheaf cohomology. -/
def schemeSectionScalarCohomologyδLinear :
    letI := schemeModuleCohomologyModule p R 0
    letI := schemeModuleCohomologyModule p M 1
    H⁰(R) →ₗ[k] H¹(M) := by
  letI := schemeModuleCohomologyModule p R 0
  letI := schemeModuleCohomologyModule p M 1
  let hS := schemeSectionScalarAbelianComplex_shortExact L s U e hU hs
  exact {
    __ := hS.extClass.postcomp
      ((constantSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))) (by rfl)
    map_smul' := fun a x => by
      change (x.comp (Ext.mk₀ (schemeModuleScalarEnd p _ a)) (add_zero 0)).comp
        hS.extClass (zero_add 1) =
        (x.comp hS.extClass (zero_add 1)).comp
          (Ext.mk₀ (schemeModuleScalarEnd p _ a)) (add_zero 1)
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
      exact congrArg (fun z => x.comp z (zero_add 1))
        (schemeModuleShortExact_extClass_scalar p S
          (schemeSectionDualZeroComplex_shortExact L U e hU s hs) a).symm }

local notation "d" => schemeSectionScalarCohomologyδLinear p L s U e hU hs

/-- Exactness identifies the kernel of actual dual evaluation on H¹. -/
theorem schemeSectionScalarH1_ker_eq_rangeδ :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 1
    letI := schemeModuleCohomologyModule p R 0
    (f).ker = (d).range := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p R 0
  ext x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₁ _
      (schemeSectionScalarAbelianComplex_shortExact L s U e hU hs) x hx rfl
  · rintro ⟨z, rfl⟩
    change (z.comp (schemeSectionScalarAbelianComplex_shortExact L s U e hU hs).extClass
      (zero_add 1)).comp (Ext.mk₀ ((T).map (schemeSectionDualEvaluation L s)))
        (add_zero 1) = 0
    rw [Ext.comp_assoc_of_third_deg_zero]
    exact (congrArg (fun q => z.comp q (zero_add 1))
      (schemeSectionScalarAbelianComplex_shortExact L s U e hU hs).extClass_comp).trans
        (by simp only [Ext.comp_zero])

/-- The kernel of the actual connecting map consists of restricted functions. -/
theorem schemeSectionScalarδ_ker_eq_range :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 0
    letI := schemeModuleCohomologyModule p R 0
    (d).ker = (g).range := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p R 0
  ext x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₃ _
      (schemeSectionScalarAbelianComplex_shortExact L s U e hU hs) x rfl hx
  · rintro ⟨z, rfl⟩
    change (z.comp (Ext.mk₀ ((T).map (closedSubschemeStructureMap I)))
      (add_zero 0)).comp
        (schemeSectionScalarAbelianComplex_shortExact L s U e hU hs).extClass
          (zero_add 1) = 0
    rw [Ext.comp_assoc_of_second_deg_zero]
    exact (congrArg (fun q => z.comp q (zero_add 1))
      (schemeSectionScalarAbelianComplex_shortExact L s U e hU hs).comp_extClass).trans
        (by simp only [Ext.comp_zero])

/-- H⁰ of the actual pushed-forward structure sheaf is the actual function
space of D, linearly for the given structure maps. -/
def schemeSectionScalarH0FunctionsEquiv :
    letI := schemeModuleCohomologyModule p R 0
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    H⁰(R) ≃ₗ[k] Γ(D, ⊤) := by
  letI := schemeModuleCohomologyModule p R 0
  letI := schemeGlobalSectionsModuleOfMorphism p R
  letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
  exact (schemeModuleCohomologyEquiv₀ p R).trans
    (schemeModulePushforwardGlobalSectionsEquiv iD p
      (SheafOfModules.unit (D).ringCatSheaf))

omit [IsIntegral X] in
/-- This comparison sends the actual quotient map to restriction of functions. -/
theorem schemeSectionScalarH0FunctionsEquiv_map
    (x : H⁰(O)) :
    letI := schemeModuleCohomologyModule p O 0
    letI := schemeModuleCohomologyModule p R 0
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    schemeSectionScalarH0FunctionsEquiv p L s U e hU (g x) =
      (iD).appTop (schemeModuleCohomologyEquiv₀ p O x) := by
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p R 0
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  exact (Sheaf.H.equiv₀_naturality isTerminalTop
    ((T).map (closedSubschemeStructureMap I)) x).symm

include hs in
/-- The empty-zero-scheme case has zero kernel; no added constant term is valid. -/
theorem schemeSectionScalarH1_injective_of_empty [IsEmpty D] :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 1
    Function.Injective f := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p R 0
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  let := schemeGlobalFunctions_subsingleton_of_isEmpty (Y := D)
  let : Subsingleton (H⁰(R)) :=
    (schemeSectionScalarH0FunctionsEquiv p L s U e hU).injective.subsingleton
  apply LinearMap.ker_eq_bot.mp
  rw [schemeSectionScalarH1_ker_eq_rangeδ p L s U e hU hs]
  have hd : d = 0 := by
    ext x
    simpa only [Subsingleton.elim x 0, LinearMap.zero_apply] using (d).map_zero
  rw [hd, LinearMap.range_zero]

section Finite
variable [IsProper p] (hdim : topologicalKrullDim X ≤ 1)

include hs hdim in
/-- Finiteness is derived from the specified section's actual finite zero scheme. -/
theorem schemeSectionScalarH0_finite :
    letI := schemeModuleCohomologyModule p R 0
    Module.Finite k (H⁰(R)) := by
  let := schemeModuleCohomologyModule p R 0
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  have := schemeSectionZeroScheme_isFinite_of_ne_zero L s U hU e hs p hdim
  have := finiteScheme_globalFunctions_finite (iD ≫ p)
  exact Module.Finite.equiv
    (schemeSectionScalarH0FunctionsEquiv p L s U e hU).symm

include U e hU hs hdim in
/-- The kernel is finite even when neither entire H¹ space is known finite. -/
theorem schemeSectionScalarH1_kernel_finite :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 1
    Module.Finite k (f).ker := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p R 0
  have := schemeSectionScalarH0_finite p L s U e hU hs hdim
  rw [schemeSectionScalarH1_ker_eq_rangeδ p L s U e hU hs]
  exact Module.Finite.range d

variable [IsAlgClosed k]

/-- Proper integral constants restrict injectively to a nonempty zero scheme.
The actual quotient map, rather than an abstract injection, is used. -/
theorem properCurve_sectionScalarH0_injective [Nonempty D] :
    letI := schemeModuleCohomologyModule p O 0
    letI := schemeModuleCohomologyModule p R 0
    Function.Injective g := by
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p R 0
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  let := schemeGlobalFunctions_nontrivial (Y := D)
  intro x y hxy
  apply (schemeModuleCohomologyEquiv₀ p O).injective
  obtain ⟨a, ha⟩ := (schemeConstantMap_bijective p).surjective
    (schemeModuleCohomologyEquiv₀ p O x)
  obtain ⟨b, hb⟩ := (schemeConstantMap_bijective p).surjective
    (schemeModuleCohomologyEquiv₀ p O y)
  have hxy' := congrArg (schemeSectionScalarH0FunctionsEquiv p L s U e hU) hxy
  rw [schemeSectionScalarH0FunctionsEquiv_map,
    schemeSectionScalarH0FunctionsEquiv_map, ← ha, ← hb] at hxy'
  have hab : a = b := (schemeConstantMap (iD ≫ p)).injective hxy'
  exact ha.symm.trans ((congrArg (schemeConstantMap p) hab).trans hb)

include hs hdim in
/-- Exact dimension loss for the actual scalar-divisor H¹ map. Nonemptiness
is essential: an empty divisor would make the added constant term incorrect. -/
theorem properCurve_sectionScalarH1_kernel_finrank [Nonempty D] :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 1
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    Module.finrank k (f).ker + 1 = Module.finrank k Γ(D, ⊤) := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p R 0
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  have := schemeSectionScalarH0_finite p L s U e hU hs hdim
  have hδ := (d).finrank_range_add_finrank_ker
  rw [← schemeSectionScalarH1_ker_eq_rangeδ p L s U e hU hs,
    schemeSectionScalarδ_ker_eq_range p L s U e hU hs] at hδ
  have hg : Module.finrank k (g).range = 1 := by
    rw [LinearMap.finrank_range_of_inj
      (properCurve_sectionScalarH0_injective p L s U e hU)]
    exact properScheme_structureH0_finrank p
  rw [hg] at hδ
  exact hδ.trans (schemeSectionScalarH0FunctionsEquiv p L s U e hU).finrank_eq

include hs hdim in
/-- A zero scheme of function dimension one makes the actual H¹ map injective. -/
theorem properCurve_sectionScalarH1_injective_of_length_one [Nonempty D]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 1) :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 1
    Function.Injective f := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  have := schemeSectionScalarH1_kernel_finite p L s U e hU hs hdim
  have h := properCurve_sectionScalarH1_kernel_finrank p L s U e hU hs hdim
  have hz : Module.finrank k (f).ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp ((Submodule.finrank_eq_zero).mp hz)

include hs hdim in
/-- A length-two zero scheme, including a nonreduced one, gives exact loss one. -/
theorem properCurve_sectionScalarH1_kernel_finrank_of_length_two [Nonempty D]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 2) :
    letI := schemeModuleCohomologyModule p M 1
    letI := schemeModuleCohomologyModule p O 1
    Module.finrank k (f).ker = 1 := by
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  let := schemeGlobalFunctionsAlgebra (iD ≫ p)
  have h := properCurve_sectionScalarH1_kernel_finrank p L s U e hU hs hdim
  omega

end Finite
end Normalizer
