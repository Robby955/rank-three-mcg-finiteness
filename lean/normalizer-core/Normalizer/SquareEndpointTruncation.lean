import Normalizer.RelativeHodgeSection
import Normalizer.WeightedFibreHN
import Normalizer.RelativeLineCohomology

/-! Section deficits and generic ranks after removing a common acyclic
subsheaf in the square-endpoint pairing argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace
attribute [local instance] schemeModulesToAbelianSheaves_additive
  schemeModulesToAbelianSheaves_preservesFiniteLimits
universe u
variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
local notation "H(" A "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) A) n

/-- Vanishing of H¹ of the first term gives an additive H⁰ dimension
formula for the actual maps of a short exact sequence of scheme modules. -/
theorem schemeSquareEndpoint_h0_add (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (van : Subsingleton (H(S.X₁,1)))
    (finite : letI := schemeModuleCohomologyModule p S.X₂ 0; Module.Finite k (H(S.X₂,0))) :
    schemeCurveCohomologyDimension p S.X₁ 0 + schemeCurveCohomologyDimension p S.X₃ 0 =
      schemeCurveCohomologyDimension p S.X₂ 0 := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  have ex := schemeModulesToAbelianSheaves_shortExact S hS
  have : Mono ((schemeModulesToAbelianSheaves X).map S.f) := ex.mono_f
  have hinj : Function.Injective (schemeModuleCohomologyMap p S.f 0) :=
    Ext.postcomp_mk₀_injective_of_mono _ ((schemeModulesToAbelianSheaves X).map S.f)
  have hs : Function.Surjective (schemeModuleCohomologyMap p S.g 0) := fun x =>
    Ext.covariant_sequence_exact₃ _ ex x (n₁ := 1) rfl (van.elim _ _)
  have hker : (schemeModuleCohomologyMap p S.g 0).ker = (schemeModuleCohomologyMap p S.f 0).range :=
    Function.Exact.linearMap_ker_eq ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₂' _ ex 0))
  have r := (schemeModuleCohomologyMap p S.g 0).finrank_range_add_finrank_ker
  rw [hker, LinearMap.finrank_range_of_inj hinj, LinearMap.range_eq_top.mpr hs, finrank_top] at r
  exact (add_comm _ _).trans r

private theorem monoCokernel {N F : X.Modules} (i : N ⟶ F) [Mono i] :
    (ShortComplex.cokernelSequence i).ShortExact :=
  { exact := ShortComplex.exact_cokernel i
    mono_f := inferInstanceAs (Mono i)
    epi_g := inferInstanceAs (Epi (cokernel.π i)) }

variable [IsIntegral X] {N A F : X.Modules}

/-- On the same integral scheme, quotienting twice by the same H¹-acyclic
sheaf preserves the section deficit and subtracts its rank from both terms. -/
theorem schemeSquareEndpoint_truncation (iA : N ⟶ A) (iF : N ⟶ F) [Mono iA] [Mono iF]
    (van : Subsingleton (H(N,1))) (hA : schemeFiniteCurveCohomology p A)
    (hF : schemeFiniteCurveCohomology p F)
    (rA : Module.Finite X.functionField (A.presheaf.stalk (genericPoint X)))
    (rF : Module.Finite X.functionField (F.presheaf.stalk (genericPoint X))) :
    schemeCurveCohomologyDimension p (cokernel iF) 0 + schemeCurveCohomologyDimension p A 0 =
      schemeCurveCohomologyDimension p F 0 + schemeCurveCohomologyDimension p (cokernel iA) 0 ∧
    schemeGenericBundleRank N + schemeGenericBundleRank (cokernel iA) = schemeGenericBundleRank A ∧
    schemeGenericBundleRank N + schemeGenericBundleRank (cokernel iF) = schemeGenericBundleRank F := by
  have ha : schemeCurveCohomologyDimension p N 0 + schemeCurveCohomologyDimension p (cokernel iA) 0 =
      schemeCurveCohomologyDimension p A 0 := schemeSquareEndpoint_h0_add p (ShortComplex.cokernelSequence iA) (monoCokernel iA) van hA.1
  have hf : schemeCurveCohomologyDimension p N 0 + schemeCurveCohomologyDimension p (cokernel iF) 0 =
      schemeCurveCohomologyDimension p F 0 := schemeSquareEndpoint_h0_add p (ShortComplex.cokernelSequence iF) (monoCokernel iF) van hF.1
  exact ⟨by omega, schemeGenericBundleRank_shortExact (ShortComplex.cokernelSequence iA) (monoCokernel iA) rA,
    schemeGenericBundleRank_shortExact (ShortComplex.cokernelSequence iF) (monoCokernel iF) rF⟩

/-- An inclusion into a bundle of fixed finite rank on an integral scheme
detects the vanishing of the whole subsheaf from its generic rank. -/
theorem schemeSquareEndpoint_isZero_of_rank_zero (i : N ⟶ F) [Mono i]
    {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ F.over U))
    (rN : Module.Finite X.functionField (N.presheaf.stalk (genericPoint X)))
    (zero : schemeGenericBundleRank N = 0) : IsZero N := by
  have hs : Subsingleton (N.presheaf.stalk (genericPoint X)) := Module.finrank_zero_iff.mp zero
  have zi : i = 0 := schemeModuleHom_eq_zero_of_genericStalk_eq_zero charts i (by
    ext v
    rw [hs.elim v 0, map_zero, map_zero])
  apply (IsZero.iff_id_eq_zero N).mpr
  apply (cancel_mono i).mp
  simpa using zi

/-- After removing a zero subsheaf the two quotient degrees are exactly the
original degrees. This only uses the canonical cokernel isomorphism. -/
theorem schemeSquareEndpoint_quotient_degrees_of_isZero (iA : N ⟶ A) (iF : N ⟶ F) (hn : IsZero N) :
    schemeCurveBundleDegree p (cokernel iA) = schemeCurveBundleDegree p A ∧
    schemeCurveBundleDegree p (cokernel iF) = schemeCurveBundleDegree p F := by
  rw [hn.eq_zero_of_src iA, hn.eq_zero_of_src iF]
  exact ⟨schemeCurveBundleDegree_iso p cokernelZeroIsoTarget,
    schemeCurveBundleDegree_iso p cokernelZeroIsoTarget⟩

end Normalizer
