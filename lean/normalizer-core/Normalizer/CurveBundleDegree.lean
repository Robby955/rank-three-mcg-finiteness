import Normalizer.LineDegreeAdditivity
import Normalizer.LowSlopeEvaluation
import Normalizer.SaturatedStalkQuotient

/-! Euler degree of vector bundles and the saturated-line inequality from quotient degrees. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Abelian TopologicalSpace
attribute [local instance] schemeModulesToAbelianSheaves_additive
  schemeModulesToAbelianSheaves_preservesFiniteLimits
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
local notation "H(" A "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) A) n

section Exact
variable (S : ShortComplex X.Modules) (hS : S.ShortExact)
local notation "δ" => schemeModuleShortExactCohomologyδLinear p S hS

include hS in
private theorem middle_exact (n : ℕ) :
    letI := schemeModuleCohomologyModule p S.X₁ n
    letI := schemeModuleCohomologyModule p S.X₂ n
    letI := schemeModuleCohomologyModule p S.X₃ n
    (schemeModuleCohomologyMap p S.g n).ker = (schemeModuleCohomologyMap p S.f n).range := by
  let := schemeModuleCohomologyModule p S.X₁ n
  let := schemeModuleCohomologyModule p S.X₂ n
  let := schemeModuleCohomologyModule p S.X₃ n
  apply Function.Exact.linearMap_ker_eq
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₂' _ (schemeModulesToAbelianSheaves_shortExact S hS) n)

include hS in
private theorem boundary_exact :
    letI := schemeModuleCohomologyModule p S.X₃ 0
    letI := schemeModuleCohomologyModule p S.X₁ 1
    letI := schemeModuleCohomologyModule p S.X₂ 1
    (schemeModuleCohomologyMap p S.f 1).ker = (δ).range := by
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  apply Function.Exact.linearMap_ker_eq
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₁' _ (schemeModulesToAbelianSheaves_shortExact S hS) 0 1 rfl)

include hS in
private theorem quotient_surjective_of_next_zero (n : ℕ) (hn : Subsingleton (H(S.X₁,n+1))) :
    Function.Surjective (schemeModuleCohomologyMap p S.g n) := by
  intro x
  exact Ext.covariant_sequence_exact₃ _ (schemeModulesToAbelianSheaves_shortExact S hS)
    x (n₁ := n+1) rfl (hn.elim _ _)

include hS in
/-- A quotient inherits finite H⁰ and H¹ and vanishing in higher degrees from
the first two terms of a short exact sequence of curve sheaves. -/
theorem schemeFiniteCurveCohomology_quotient_of_shortExact
    (hA : schemeFiniteCurveCohomology p S.X₁) (hB : schemeFiniteCurveCohomology p S.X₂) :
    schemeFiniteCurveCohomology p S.X₃ := by
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  let := schemeModuleCohomologyModule p S.X₃ 1
  obtain ⟨_, a₁, av⟩ := hA
  obtain ⟨b₀, b₁, bv⟩ := hB
  refine ⟨?_, Module.Finite.of_surjective _
    (quotient_surjective_of_next_zero p S hS 1 (av _ le_rfl)), ?_⟩
  · refine ⟨(⊤ : Submodule k (H(S.X₃,0))).fg_of_fg_map_of_fg_inf_ker (δ) (IsNoetherian.noetherian _) ?_⟩
    rw [top_inf_eq, schemeModuleShortExactCohomologyδ_ker_eq_range]
    exact Submodule.fg_range _
  · intro n hn
    have := bv n hn
    exact (quotient_surjective_of_next_zero p S hS n (av _ (by omega))).subsingleton

include hS in
/-- Euler characteristic is additive in a short exact sequence whose first
two terms have finite curve cohomology. The quotient finiteness follows by exactness. -/
theorem schemeCurveEuler_add_of_shortExact
    (hA : schemeFiniteCurveCohomology p S.X₁) (hB : schemeFiniteCurveCohomology p S.X₂) :
    schemeModuleCohomologyEuler p S.X₂ =
      schemeModuleCohomologyEuler p S.X₁ + schemeModuleCohomologyEuler p S.X₃ := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  let := schemeModuleCohomologyModule p S.X₃ 1
  obtain ⟨c₀,c₁,cv⟩ := schemeFiniteCurveCohomology_quotient_of_shortExact p S hS hA hB
  obtain ⟨a₀,a₁,av⟩ := hA
  obtain ⟨b₀,b₁,bv⟩ := hB
  have : Mono ((schemeModulesToAbelianSheaves X).map S.f) := (schemeModulesToAbelianSheaves_shortExact S hS).mono_f
  have hinj : Function.Injective (schemeModuleCohomologyMap p S.f 0) :=
    Ext.postcomp_mk₀_injective_of_mono _ ((schemeModulesToAbelianSheaves X).map S.f)
  have r₀ := (schemeModuleCohomologyMap p S.g 0).finrank_range_add_finrank_ker
  have rd := (δ).finrank_range_add_finrank_ker
  have r₁ := (schemeModuleCohomologyMap p S.f 1).finrank_range_add_finrank_ker
  have r₂ := (schemeModuleCohomologyMap p S.g 1).finrank_range_add_finrank_ker
  rw [middle_exact p S hS, LinearMap.finrank_range_of_inj hinj] at r₀
  rw [schemeModuleShortExactCohomologyδ_ker_eq_range] at rd
  rw [boundary_exact p S hS] at r₁
  rw [middle_exact p S hS, LinearMap.range_eq_top.mpr
    (quotient_surjective_of_next_zero p S hS 1 (av _ le_rfl)), finrank_top] at r₂
  rw [schemeModuleCohomologyEuler_eq_zero_sub_one p S.X₁ a₀ a₁ av,
    schemeModuleCohomologyEuler_eq_zero_sub_one p S.X₂ b₀ b₁ bv,
    schemeModuleCohomologyEuler_eq_zero_sub_one p S.X₃ c₀ c₁ cv]
  omega

end Exact

variable [IsIntegral X]

/-- Rank measured on the actual scheme-module stalk over the function field. -/
def schemeGenericBundleRank (G : X.Modules) : ℕ :=
  Module.finrank X.functionField (G.presheaf.stalk (genericPoint X))

/-- Euler degree of a bundle, normalized by its intrinsic generic rank. -/
def schemeCurveBundleDegree (G : X.Modules) : ℤ :=
  schemeModuleCohomologyEuler p G - (schemeGenericBundleRank G : ℤ) *
    schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf)

/-- The two intrinsic generic ranks at the ends of a short exact sequence
sum to the middle rank when the middle generic fibre is finite-dimensional. -/
theorem schemeGenericBundleRank_shortExact (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hfin : Module.Finite X.functionField (S.X₂.presheaf.stalk (genericPoint X))) :
    schemeGenericBundleRank S.X₁ + schemeGenericBundleRank S.X₃ = schemeGenericBundleRank S.X₂ := by
  let x := genericPoint X
  have : Mono S.f := hS.mono_f
  let d : cokernel S.f ≅ S.X₃ := (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel
  have hr := (schemeModuleStalkMap (cokernel.π S.f) x).finrank_range_add_finrank_ker
  rw [sheaf_cokernel_stalk_ker_eq_range, LinearMap.finrank_range_of_inj
    (schemeModuleStalkMap_injective S.f x), LinearMap.range_eq_top.mpr
    (sheaf_cokernel_stalk_surjective S.f x), finrank_top, (schemeModuleStalkIso d x).finrank_eq] at hr
  exact (add_comm _ _).trans hr

/-- Intrinsic rank-normalized degree is additive across a short exact sequence of
sheaves with finite curve cohomology and finite-dimensional middle generic fibre. -/
theorem schemeCurveBundleDegree_shortExact (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hA : schemeFiniteCurveCohomology p S.X₁) (hB : schemeFiniteCurveCohomology p S.X₂)
    (hfin : Module.Finite X.functionField (S.X₂.presheaf.stalk (genericPoint X))) :
    schemeCurveBundleDegree p S.X₂ = schemeCurveBundleDegree p S.X₁ + schemeCurveBundleDegree p S.X₃ := by
  simp only [schemeCurveBundleDegree, ← schemeGenericBundleRank_shortExact S hS hfin,
    schemeCurveEuler_add_of_shortExact p S hS hA hB, Nat.cast_add]
  ring

/-- A genuine local line frame identifies the generic stalk with the function field. -/
theorem schemeGenericBundleRank_eq_one_of_lineCharts (L : X.Modules) (hL : schemeLineCharts L) :
    schemeGenericBundleRank L = 1 := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hL (genericPoint X)
  let c := (schemeLocalStalkEquiv e.symm (genericPoint X) hx).trans (schemeUnitStalkEquiv (genericPoint X))
  exact c.finrank_eq.trans (Module.finrank_self X.functionField)

/-- On locally trivial line bundles intrinsic degree coincides with the existing
cohomological line degree, even for a line without a global section. -/
theorem schemeCurveBundleDegree_eq_lineDegree (L : X.Modules) (hL : schemeLineCharts L) :
    schemeCurveBundleDegree p L = schemeCohomologicalLineDegree p L := by
  simp [schemeCurveBundleDegree, schemeCohomologicalLineDegree,
    schemeGenericBundleRank_eq_one_of_lineCharts L hL]

/-- The nonnegative minimum-slope consequence on corank-one quotients. The condition
quantifies over epimorphisms to finitely presented locally free sheaves of the
indicated generic rank and refers only to the quotient's intrinsic degree. -/
def schemeCorankOneQuotientDegreesNonnegative (G : X.Modules) : Prop :=
  ∀ (Q : X.Modules) (q : G ⟶ Q), Epi q → Q.IsFinitePresentation → Q.IsLocallyFree →
    schemeGenericBundleRank Q + 1 = schemeGenericBundleRank G → 0 ≤ schemeCurveBundleDegree p Q

omit [IsIntegral X] in
/-- Finite-rank bundle charts on individual neighborhoods imply finite
presentation on the scheme. -/
theorem schemeFinitePresentation_of_bundleCharts {I : Type u} [Fintype I]
    (G : X.Modules) (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U)) : G.IsFinitePresentation := by
  choose U hx e using charts
  have hU : IsOpenCover U := by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hx y⟩
  exact sheaf_isFinitePresentation_of_finiteFree_cover G U hU (fun _ => I)
    (fun x => (e x).some.symm ≪≫ schemeTrivialBundleOverIsoFree (U x))

variable [IsAlgClosed k] [IsProper p] [Smooth p]

include p in
omit [IsAlgClosed k] in
/-- On a smooth proper integral curve every quasicoherent sheaf has vanishing
cohomology in degrees at least two, by the two-affine cover. -/
theorem properSmoothCurve_quasicoherent_higherCohomology_subsingleton
    (hdim : topologicalKrullDim X ≤ 1) (G : X.Modules) [G.IsQuasicoherent] :
    ∀ n : ℕ, 2 ≤ n → Subsingleton (H(G,n)) := by
  have := properScheme_isNoetherian_overField p
  obtain ⟨U, V, hUV, hU, hV, hI⟩ := properSmoothCurve_exists_twoAffineCover p hdim
  apply schemeTwoAffine_higherCohomology_of_affine_acyclicity U V hUV hU hV hI
  intro W hW n
  have : IsAffine W.toScheme := hW
  have : IsNoetherianRing Γ(W.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.toScheme⟩
  apply quasicoherent_affine_positiveCohomology_of_injective_flasque _ (G.restrict W.ι) n
  intro I hI
  have := hI
  exact injectiveModule_tilde_isFlasque I

/-- For a degree-zero vector bundle, nonnegative degrees of its corank-one
bundle quotients imply the saturated-line bound used in the rank-seven
evaluation theorem. The quotient is proved finitely presented and locally
free from the line charts, regularity and torsion-freeness of its stalks. -/
theorem properSmoothCurve_saturatedLineDegreesNonpositive_of_quotientDegrees
    (hdim : topologicalKrullDim X ≤ 1) (G : X.Modules) [G.IsFinitePresentation]
    (h₀ : letI := schemeModuleCohomologyModule p G 0; Module.Finite k (H(G,0)))
    (h₁ : letI := schemeModuleCohomologyModule p G 1; Module.Finite k (H(G,1)))
    (hdegG : schemeCurveBundleDegree p G = 0)
    (hQdeg : schemeCorankOneQuotientDegreesNonnegative p G) :
    schemeSaturatedLineDegreesNonpositive p G := by
  intro N hN htf
  choose U hx e using fun x => hN x
  have hU : IsOpenCover U := by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hx y⟩
  have : N.toSheafOfModules.IsFinitePresentation :=
    sheaf_isFinitePresentation_of_finiteFree_cover _ U hU (fun _ => PUnit.{u+1})
      (fun x => (e x).some.symm ≪≫
        (coproductUniqueIso (fun _ : PUnit.{u+1} => SheafOfModules.unit (X.ringCatSheaf.over (U x)))).symm)
  have hQfp := sheaf_cokernel_isFinitePresentation N.ι
  have horder : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  have hQlf := sheaf_isLocallyFree_of_regular_stalks (cokernel N.ι)
    (smoothScheme_stalk_isRegularLocalRing k p) (fun x => (scheme_stalk_ringKrullDim_le x).trans horder) htf
  let S := ShortComplex.cokernelSequence N.ι
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel N.ι
                              mono_f := inferInstanceAs (Mono N.ι)
                              epi_g := inferInstanceAs (Epi (cokernel.π N.ι)) }
  have hfin := sheaf_stalk_finite_of_finitePresentation G (genericPoint X)
  have rankadd := schemeGenericBundleRank_shortExact S hS hfin
  have hrN := schemeGenericBundleRank_eq_one_of_lineCharts _ hN
  change schemeGenericBundleRank N.toSheafOfModules + schemeGenericBundleRank (cokernel N.ι) =
    schemeGenericBundleRank G at rankadd
  have hQ := hQdeg _ (cokernel.π N.ι) inferInstance hQfp hQlf (by omega)
  have hG : schemeFiniteCurveCohomology p G :=
    ⟨h₀, h₁, properSmoothCurve_quasicoherent_higherCohomology_subsingleton p hdim G⟩
  have hadd := schemeCurveBundleDegree_shortExact p S hS
    (properSmoothCurve_line_finiteCurveCohomology p hdim _ hN) hG hfin
  change schemeCurveBundleDegree p G = schemeCurveBundleDegree p N.toSheafOfModules +
    schemeCurveBundleDegree p (cokernel N.ι) at hadd
  rw [schemeCurveBundleDegree_eq_lineDegree p _ hN, hdegG] at hadd
  omega

/-- If the ambient sheaf has no global sections, the actual quotient by a
line has finite H⁰: the boundary injects it into H¹ of the line. -/
theorem properSmoothCurve_ambientLineQuotient_H0_finite
    (hdim : topologicalKrullDim X ≤ 1) (E : X.Modules) (I : E.Submodule)
    [Subsingleton Γ(E, ⊤)] (hI : schemeLineCharts I.toSheafOfModules) :
    letI := schemeModuleCohomologyModule p (ambientQuotientSheaf E I) 0
    Module.Finite k (H(ambientQuotientSheaf E I,0)) := by
  let S := ambientSubsheafExtension E I
  have : Subsingleton Γ(S.X₂, ⊤) := inferInstanceAs (Subsingleton Γ(E, ⊤))
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  have : Module.Finite k (H(S.X₁,1)) :=
    (properSmoothCurve_line_finiteCurveCohomology p hdim _ hI).2.1
  change Module.Finite k (H(S.X₃,0))
  exact Module.Finite.of_injective _ (schemeModuleShortExactCohomologyδ_injective_of_sections
    p S (ambientSubsheafExtension_shortExact E I))

/-- The ambient line quotient used in the genus-five bracket argument inherits
the saturated-line bound from its corank-one quotient degrees, with only H¹
finiteness supplied for this particular vector bundle. -/
theorem properSmoothCurve_ambientLineQuotient_saturatedLineDegreesNonpositive
    (hdim : topologicalKrullDim X ≤ 1) (E : X.Modules) (I : E.Submodule)
    [Subsingleton Γ(E, ⊤)] (hI : schemeLineCharts I.toSheafOfModules)
    [(ambientQuotientSheaf E I).IsFinitePresentation]
    (h₁ : letI := schemeModuleCohomologyModule p (ambientQuotientSheaf E I) 1
      Module.Finite k (H(ambientQuotientSheaf E I,1)))
    (hdeg : schemeCurveBundleDegree p (ambientQuotientSheaf E I) = 0)
    (hQdeg : schemeCorankOneQuotientDegreesNonnegative p (ambientQuotientSheaf E I)) :
    schemeSaturatedLineDegreesNonpositive p (ambientQuotientSheaf E I) :=
  properSmoothCurve_saturatedLineDegreesNonpositive_of_quotientDegrees p hdim _
    (properSmoothCurve_ambientLineQuotient_H0_finite p hdim E I hI) h₁ hdeg hQdeg

end Normalizer
