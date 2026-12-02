import Normalizer.ScalarDivisorCohomology

/-! Connecting maps and extension-block naturality for actual module sheaves.
The maps are induced by the specified sheaf morphisms and extension classes.
No cohomological annihilation identity is supplied as a premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Abelian
attribute [local instance] schemeModulesToAbelianSheaves_additive
  schemeModulesToAbelianSheaves_preservesFiniteLimits
universe u v
variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k))

local notation "H⁰(" N ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) N) 0
local notation "H¹(" N ")" => Sheaf.H (CategoryTheory.Functor.obj (schemeModulesToAbelianSheaves X) N) 1

/-- Actual induced cohomology maps preserve the zero sheaf morphism. -/
theorem schemeModuleCohomologyMap_zero (L M : X.Modules) (n : ℕ) :
    letI := schemeModuleCohomologyModule p L n
    letI := schemeModuleCohomologyModule p M n
    schemeModuleCohomologyMap p (0 : L ⟶ M) n = 0 := by
  let := schemeModuleCohomologyModule p L n
  let := schemeModuleCohomologyModule p M n
  ext x
  change ((Sheaf.functorH _ n).map ((schemeModulesToAbelianSheaves X).map 0)).hom x = 0
  rw [Functor.map_zero, Functor.map_zero]
  rfl

/-- Composition of actual sheaf morphisms gives composition of the induced
linear cohomology maps, for the original structure-field actions. -/
theorem schemeModuleCohomologyMap_comp {L M N : X.Modules}
    (f : L ⟶ M) (g : M ⟶ N) (n : ℕ) :
    letI := schemeModuleCohomologyModule p L n
    letI := schemeModuleCohomologyModule p M n
    letI := schemeModuleCohomologyModule p N n
    schemeModuleCohomologyMap p (f ≫ g) n =
      (schemeModuleCohomologyMap p g n).comp (schemeModuleCohomologyMap p f n) := by
  let := schemeModuleCohomologyModule p L n
  let := schemeModuleCohomologyModule p M n
  let := schemeModuleCohomologyModule p N n
  ext x
  change Sheaf.H.map ((schemeModulesToAbelianSheaves X).map (f ≫ g)) n x = _
  rw [Functor.map_comp, Sheaf.H.map_comp_apply]
  rfl

/-- The actual extension-class connecting map of a short exact sequence of
module sheaves, linear for the specified scheme structure morphism. -/
def schemeModuleShortExactCohomologyδLinear
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    H⁰(S.X₃) →ₗ[k] H¹(S.X₁) := by
  letI := schemeModuleCohomologyModule p S.X₃ 0
  letI := schemeModuleCohomologyModule p S.X₁ 1
  let h := schemeModulesToAbelianSheaves_shortExact S hS
  exact {
    __ := h.extClass.postcomp
      ((constantSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))) (by rfl)
    map_smul' := fun a x => by
      change (x.comp (Ext.mk₀ (schemeModuleScalarEnd p _ a)) (add_zero 0)).comp
        h.extClass (zero_add 1) =
        (x.comp h.extClass (zero_add 1)).comp
          (Ext.mk₀ (schemeModuleScalarEnd p _ a)) (add_zero 1)
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
      exact congrArg (fun z => x.comp z (zero_add 1))
        (schemeModuleShortExact_extClass_scalar p S hS a).symm }

/-- A genuine morphism of actual sheaf extensions gives the connecting-map
naturality square; no choice of resolutions or naturality hypothesis is needed. -/
theorem schemeModuleShortExactCohomologyδ_naturality
    {S T : ShortComplex X.Modules} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p T.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p T.X₁ 1
    (schemeModuleCohomologyMap p φ.τ₁ 1).comp
        (schemeModuleShortExactCohomologyδLinear p S hS) =
      (schemeModuleShortExactCohomologyδLinear p T hT).comp
        (schemeModuleCohomologyMap p φ.τ₃ 0) := by
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p T.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p T.X₁ 1
  ext x
  change (x.comp (schemeModulesToAbelianSheaves_shortExact S hS).extClass
    (zero_add 1)).comp (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map φ.τ₁))
      (add_zero 1) =
    (x.comp (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map φ.τ₃))
      (add_zero 0)).comp (schemeModulesToAbelianSheaves_shortExact T hT).extClass
        (zero_add 1)
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun z => x.comp z (zero_add 1))
    (ShortComplex.ShortExact.extClass_naturality
      (schemeModulesToAbelianSheaves_shortExact S hS)
      (schemeModulesToAbelianSheaves_shortExact T hT)
      ((schemeModulesToAbelianSheaves X).mapShortComplex.map φ))

/-- The actual connecting-map kernel is the image of actual middle sections. -/
theorem schemeModuleShortExactCohomologyδ_ker_eq_range
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    letI := schemeModuleCohomologyModule p S.X₂ 0
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    (schemeModuleShortExactCohomologyδLinear p S hS).ker =
      (schemeModuleCohomologyMap p S.g 0).range := by
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  ext x
  constructor
  · intro hx
    exact Ext.covariant_sequence_exact₃ _
      (schemeModulesToAbelianSheaves_shortExact S hS) x rfl hx
  · rintro ⟨z, rfl⟩
    change (z.comp (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map S.g))
      (add_zero 0)).comp (schemeModulesToAbelianSheaves_shortExact S hS).extClass
        (zero_add 1) = 0
    rw [Ext.comp_assoc_of_second_deg_zero]
    exact (congrArg (fun q => z.comp q (zero_add 1))
      (schemeModulesToAbelianSheaves_shortExact S hS).comp_extClass).trans
        (by simp only [Ext.comp_zero])

/-- Vanishing of actual middle H⁰, rather than a supplied injective map,
makes the extension boundary injective. -/
theorem schemeModuleShortExactCohomologyδ_injective
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Subsingleton H⁰(S.X₂)] :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    Function.Injective (schemeModuleShortExactCohomologyδLinear p S hS) := by
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  apply LinearMap.ker_eq_bot.mp
  rw [schemeModuleShortExactCohomologyδ_ker_eq_range p S hS]
  exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)

/-- The actual H⁰/global-section comparison transports middle-section
vanishing to injectivity of the extension-class boundary. -/
theorem schemeModuleShortExactCohomologyδ_injective_of_sections
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Subsingleton Γ(S.X₂, ⊤)] :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    Function.Injective (schemeModuleShortExactCohomologyδLinear p S hS) := by
  let : Subsingleton H⁰(S.X₂) :=
    (schemeModuleCohomologyEquiv₀ p S.X₂).injective.subsingleton
  exact schemeModuleShortExactCohomologyδ_injective p S hS

/-- A zero left component of an actual sheaf-extension morphism annihilates
the target boundary after the actual right-component map. -/
theorem schemeModuleConnecting_zero_of_zero_left
    {S T : ShortComplex X.Modules} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (hleft : φ.τ₁ = 0) :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p T.X₃ 0
    letI := schemeModuleCohomologyModule p T.X₁ 1
    (schemeModuleShortExactCohomologyδLinear p T hT).comp
      (schemeModuleCohomologyMap p φ.τ₃ 0) = 0 := by
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p T.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p T.X₁ 1
  rw [← schemeModuleShortExactCohomologyδ_naturality p hS hT φ,
    hleft, schemeModuleCohomologyMap_zero, LinearMap.zero_comp]

/-- The manuscript's block-annihilation identity follows from genuine
sheaf-extension diagrams and a sheaf-level factorization. -/
theorem schemeModuleExtensionBlock_annihilated
    {S₀ S T : ShortComplex X.Modules}
    (hS₀ : S₀.ShortExact) (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S₀ ⟶ T) (ψ : S ⟶ T) (A : S₀.X₃ ⟶ S.X₃)
    (hleft : φ.τ₁ = 0) (hfactor : φ.τ₃ = A ≫ ψ.τ₃) :
    letI := schemeModuleCohomologyModule p S₀.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p T.X₁ 1
    (schemeModuleCohomologyMap p ψ.τ₁ 1).comp
      ((schemeModuleShortExactCohomologyδLinear p S hS).comp
        (schemeModuleCohomologyMap p A 0)) = 0 := by
  let := schemeModuleCohomologyModule p S₀.X₃ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p T.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p T.X₁ 1
  rw [← LinearMap.comp_assoc,
    schemeModuleShortExactCohomologyδ_naturality p hS hT ψ,
    LinearMap.comp_assoc, ← schemeModuleCohomologyMap_comp, ← hfactor]
  exact schemeModuleConnecting_zero_of_zero_left p hS₀ hT φ hleft

/-- The actual extension boundary sends the block's image into the kernel
of the induced left-component map, using the derived diagram identity. -/
def schemeModuleExtensionBlockRangeToKernel
    {S₀ S T : ShortComplex X.Modules}
    (hS₀ : S₀.ShortExact) (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S₀ ⟶ T) (ψ : S ⟶ T) (A : S₀.X₃ ⟶ S.X₃)
    (hleft : φ.τ₁ = 0) (hfactor : φ.τ₃ = A ≫ ψ.τ₃) :
    letI := schemeModuleCohomologyModule p S₀.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p T.X₁ 1
    (schemeModuleCohomologyMap p A 0).range →ₗ[k]
      (schemeModuleCohomologyMap p ψ.τ₁ 1).ker := by
  letI := schemeModuleCohomologyModule p S₀.X₃ 0
  letI := schemeModuleCohomologyModule p S.X₃ 0
  letI := schemeModuleCohomologyModule p S.X₁ 1
  letI := schemeModuleCohomologyModule p T.X₁ 1
  exact {
    toFun := fun x => ⟨schemeModuleShortExactCohomologyδLinear p S hS x, by
      rcases x with ⟨x, ⟨y, rfl⟩⟩
      exact DFunLike.congr_fun
        (schemeModuleExtensionBlock_annihilated p hS₀ hS hT φ ψ A hleft hfactor) y⟩
    map_add' := fun x y => by
      apply Subtype.ext
      exact map_add (schemeModuleShortExactCohomologyδLinear p S hS)
        (x : H⁰(S.X₃)) (y : H⁰(S.X₃))
    map_smul' := fun a x => by
      apply Subtype.ext
      exact map_smul (schemeModuleShortExactCohomologyδLinear p S hS)
        a (x : H⁰(S.X₃)) }

/-- Actual middle-section vanishing makes the block-image map into the
left cohomology kernel injective. -/
theorem schemeModuleExtensionBlockRangeToKernel_injective
    {S₀ S T : ShortComplex X.Modules}
    (hS₀ : S₀.ShortExact) (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S₀ ⟶ T) (ψ : S ⟶ T) (A : S₀.X₃ ⟶ S.X₃)
    (hleft : φ.τ₁ = 0) (hfactor : φ.τ₃ = A ≫ ψ.τ₃)
    [Subsingleton Γ(S.X₂, ⊤)] :
    letI := schemeModuleCohomologyModule p S₀.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p T.X₁ 1
    Function.Injective
      (schemeModuleExtensionBlockRangeToKernel p hS₀ hS hT φ ψ A hleft hfactor) := by
  let := schemeModuleCohomologyModule p S₀.X₃ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p T.X₁ 1
  intro x y hxy
  apply Subtype.ext
  apply schemeModuleShortExactCohomologyδ_injective_of_sections p S hS
  exact congrArg Subtype.val hxy

/-- Only the downstream kernel, not its ambient H¹, needs to be finite.
The block-image finiteness and dimension bound follow from the actual diagram. -/
theorem schemeModuleExtensionBlock_range_finite_bound
    {S₀ S T : ShortComplex X.Modules}
    (hS₀ : S₀.ShortExact) (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S₀ ⟶ T) (ψ : S ⟶ T) (A : S₀.X₃ ⟶ S.X₃)
    (hleft : φ.τ₁ = 0) (hfactor : φ.τ₃ = A ≫ ψ.τ₃)
    [Subsingleton Γ(S.X₂, ⊤)]
    (hfinite : letI := schemeModuleCohomologyModule p S.X₁ 1
      letI := schemeModuleCohomologyModule p T.X₁ 1
      Module.Finite k (schemeModuleCohomologyMap p ψ.τ₁ 1).ker) :
    letI := schemeModuleCohomologyModule p S₀.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p T.X₁ 1
    Module.Finite k (schemeModuleCohomologyMap p A 0).range ∧
      Module.finrank k (schemeModuleCohomologyMap p A 0).range ≤
        Module.finrank k (schemeModuleCohomologyMap p ψ.τ₁ 1).ker := by
  let := schemeModuleCohomologyModule p S₀.X₃ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p T.X₁ 1
  let : Module.Finite k (schemeModuleCohomologyMap p ψ.τ₁ 1).ker := hfinite
  let : IsNoetherian k (schemeModuleCohomologyMap p ψ.τ₁ 1).ker :=
    isNoetherian_of_isNoetherianRing_of_finite k _
  let f := schemeModuleExtensionBlockRangeToKernel p hS₀ hS hT φ ψ A hleft hfactor
  have hf : Function.Injective f :=
    schemeModuleExtensionBlockRangeToKernel_injective p hS₀ hS hT φ ψ A hleft hfactor
  exact ⟨Module.Finite.of_injective f hf, LinearMap.finrank_le_finrank_of_injective hf⟩

section Scalar
variable (L : X.Modules) (s : Γ(L, ⊤))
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

/-- The general boundary specializes to the already specified scalar-divisor
boundary with identical conventions and actual maps. -/
theorem schemeModuleShortExactCohomologyδ_scalar [IsIntegral X] :
    letI := schemeModuleCohomologyModule p (closedSubschemeStructureSheaf I) 0
    letI := schemeModuleCohomologyModule p M 1
    schemeModuleShortExactCohomologyδLinear p
      (schemeSectionDualZeroComplex L U e hU s)
      (schemeSectionDualZeroComplex_shortExact L U e hU s hs) =
        schemeSectionScalarCohomologyδLinear p L s U e hU hs := rfl

variable {P W B Z : X.Modules}
  (i : schemeDualSheaf L ⟶ P) (q : P ⟶ W) (hiq : i ≫ q = 0)
  (j : SheafOfModules.unit X.ringCatSheaf ⟶ B) (r : B ⟶ Z) (hjr : j ≫ r = 0)

local notation "S" => ShortComplex.mk i q hiq
local notation "T" => ShortComplex.mk j r hjr

variable {S₀ : ShortComplex X.Modules}
  (hS₀ : S₀.ShortExact) (hS : (ShortComplex.mk i q hiq).ShortExact)
  (hT : (ShortComplex.mk j r hjr).ShortExact)
  (φ : S₀ ⟶ ShortComplex.mk j r hjr)
  (ψ : ShortComplex.mk i q hiq ⟶ ShortComplex.mk j r hjr) (A : S₀.X₃ ⟶ W)
  (hleft : φ.τ₁ = 0) (hfactor : φ.τ₃ = A ≫ ψ.τ₃)
  (hscalar : ψ.τ₁ = schemeSectionDualEvaluation L s)
  (hdim : topologicalKrullDim X ≤ 1)

include hS₀ hS hT φ ψ hleft hfactor hscalar hs hdim in
/-- A length-one actual zero scheme forces the block map on actual H⁰ to
vanish, from the sheaf diagrams and actual middle-section vanishing. -/
theorem properCurve_sheafExtensionBlock_zero_of_length_one
    [IsIntegral X] [IsProper p] [IsAlgClosed k] [Nonempty D]
    [Subsingleton Γ(P, ⊤)]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 1) :
    letI := schemeModuleCohomologyModule p S₀.X₃ 0
    letI := schemeModuleCohomologyModule p W 0
    schemeModuleCohomologyMap p A 0 = 0 := by
  let := schemeModuleCohomologyModule p S₀.X₃ 0
  let := schemeModuleCohomologyModule p W 0
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  have hz := schemeModuleExtensionBlock_annihilated p hS₀ hS hT φ ψ A hleft hfactor
  rw [hscalar] at hz
  have he := schemeModuleShortExactCohomologyδ_injective_of_sections p S hS
  have hf := properCurve_sectionScalarH1_injective_of_length_one p L s U e hU hs hdim hlen
  ext x
  apply he
  apply hf
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using
    DFunLike.congr_fun hz x

include hS₀ hS hT φ ψ hleft hfactor hscalar hs hdim in
/-- A length-two actual zero scheme bounds the block image by one dimension.
Its finiteness is derived without assuming any entire H¹ space finite. -/
theorem properCurve_sheafExtensionBlock_range_of_length_two
    [IsIntegral X] [IsProper p] [IsAlgClosed k] [Nonempty D]
    [Subsingleton Γ(P, ⊤)]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 2) :
    letI := schemeModuleCohomologyModule p S₀.X₃ 0
    letI := schemeModuleCohomologyModule p W 0
    Module.Finite k (schemeModuleCohomologyMap p A 0).range ∧
      Module.finrank k (schemeModuleCohomologyMap p A 0).range ≤ 1 := by
  let := schemeModuleCohomologyModule p S₀.X₃ 0
  let := schemeModuleCohomologyModule p W 0
  let := schemeModuleCohomologyModule p M 1
  let := schemeModuleCohomologyModule p O 1
  have hfinite : Module.Finite k (schemeModuleCohomologyMap p ψ.τ₁ 1).ker := by
    rw [hscalar]
    exact schemeSectionScalarH1_kernel_finite p L s U e hU hs hdim
  have hb := schemeModuleExtensionBlock_range_finite_bound p
    hS₀ hS hT φ ψ A hleft hfactor hfinite
  rw [hscalar, properCurve_sectionScalarH1_kernel_finrank_of_length_two
    p L s U e hU hs hdim hlen] at hb
  exact hb

end Scalar
end Normalizer
