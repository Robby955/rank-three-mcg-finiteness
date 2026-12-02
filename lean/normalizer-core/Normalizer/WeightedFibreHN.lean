import Normalizer.RankSevenQuotientDegreeExclusion
import Normalizer.AffineLineFibreLocalization
import Normalizer.PositiveLineSplitting

/-! Construction of the line and the quotient in the weighted degree-one branch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

/-- The rank-normalized Euler degree is invariant under a bundle isomorphism. -/
theorem schemeCurveBundleDegree_iso (p : X ⟶ Spec (.of k)) {A B : X.Modules} (e : A ≅ B) :
    schemeCurveBundleDegree p A = schemeCurveBundleDegree p B := by
  have hχ := schemeCohomologicalLineDegree_iso p e
  have hr : schemeGenericBundleRank A = schemeGenericBundleRank B :=
    (schemeModuleStalkIso e (genericPoint X)).finrank_eq
  unfold schemeCohomologicalLineDegree at hχ
  unfold schemeCurveBundleDegree
  rw [hr, sub_left_inj.mp hχ]

/-- On an integral scheme, each finite free chart meets the generic point.
Its basis can therefore be reindexed by the intrinsic generic rank. -/
theorem schemeBundleCharts_of_freeStalks_of_genericRank
    (Q : X.Modules) [Q.IsFinitePresentation]
    (free : ∀ x : X, Module.Free (X.presheaf.stalk x) (Q.presheaf.stalk x))
    {ι : Type u} [Fintype ι] (hr : schemeGenericBundleRank Q = Fintype.card ι) :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ Q.over U) := by
  classical
  intro x
  have := free x
  obtain ⟨_, f, hf, hx, I, hI, ⟨frame⟩⟩ := sheafStalk_exists_finiteFree_neighborhood Q x
  let := hf
  let := hI
  let := Fintype.ofFinite I
  let U := f.opensRange
  let localFrame : (schemeTrivialBundle X I).over U ≅ Q.over U :=
    schemeTrivialBundleOverIsoFree U ≪≫ (openImmersionOverFreeIso Q f I frame).symm
  have hη : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  let b := schemeLocalFrameStalkBasis (Fintype.equivFin I) localFrame (genericPoint X) hη
  have hcard : Fintype.card ι = Fintype.card I := by
    rw [← hr]
    exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  let e := Fintype.equivOfCardEq hcard
  let changeBasis : schemeTrivialBundle X ι ≅ schemeTrivialBundle X I :=
    biproduct.whiskerEquiv (f := fun _ : ι => SheafOfModules.unit X.ringCatSheaf)
      (g := fun _ : I => SheafOfModules.unit X.ringCatSheaf) e (fun _ => Iso.refl _)
  exact ⟨U, hx, ⟨(SheafOfModules.overFunctor X.ringCatSheaf U).mapIso changeBasis ≪≫ localFrame⟩⟩

variable [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]

include p in
omit [IsAlgClosed k] [IsProper p] in
/-- A saturated line in a bundle of rank n+1 on a smooth integral curve has a
locally free quotient with genuine rank-n charts, including when n is zero. -/
theorem properSmoothCurve_saturatedLine_quotientCharts
    (dimX : topologicalKrullDim X ≤ 1) (G : X.Modules) (P : G.Submodule)
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ} (ambientIndex : ι ≃ Fin (n+1)) (quotientIndex : κ ≃ Fin n)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ G.over U))
    (line : schemeLineCharts P.toSheafOfModules)
    (tf : ∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x) ((Scheme.Modules.presheaf (cokernel P.ι)).stalk x)) :
    let Q : X.Modules := ambientQuotientSheaf G P
    Q.IsFinitePresentation ∧ Q.IsLocallyFree ∧ schemeGenericBundleRank Q = n ∧
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X κ).over U ≅ Q.over U) := by
  let Q : X.Modules := ambientQuotientSheaf G P
  let S := ambientSubsheafExtension G P
  have exactS := ambientSubsheafExtension_shortExact G P
  have := schemeFinitePresentation_of_bundleCharts G charts
  have := schemeLineCharts_isFinitePresentation _ line
  have fpQ : Q.IsFinitePresentation := sheaf_cokernel_isFinitePresentation P.ι
  have hfin := sheaf_stalk_finite_of_finitePresentation G (genericPoint X)
  have rankG : schemeGenericBundleRank G = n+1 := by
    obtain ⟨U, hη, ⟨e⟩⟩ := charts (genericPoint X)
    exact (Module.finrank_eq_card_basis (schemeLocalFrameStalkBasis ambientIndex e (genericPoint X) hη)).trans
      (Fintype.card_fin _)
  have rankQ : schemeGenericBundleRank Q = n := by
    have h := schemeGenericBundleRank_shortExact S exactS hfin
    change schemeGenericBundleRank P.toSheafOfModules + schemeGenericBundleRank Q = schemeGenericBundleRank G at h
    rw [schemeGenericBundleRank_eq_one_of_lineCharts _ line, rankG] at h
    omega
  have horder : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  have free (x : X) : Module.Free (X.presheaf.stalk x) (Q.presheaf.stalk x) := by
    have := smoothScheme_stalk_isRegularLocalRing k p x
    have := principalIdealRing_of_regularLocal_dim_le_one _ ((scheme_stalk_ringKrullDim_le x).trans horder)
    have := sheaf_stalk_finite_of_finitePresentation Q x
    have : Module.IsTorsionFree (X.presheaf.stalk x) (Q.presheaf.stalk x) := tf x
    exact Module.free_of_finite_type_torsion_free'
  have lfQ := sheaf_isLocallyFree_of_free_stalks Q free
  have chartsQ := schemeBundleCharts_of_freeStalks_of_genericRank Q free
    (show schemeGenericBundleRank Q = Fintype.card κ by rw [rankQ, Fintype.card_congr quotientIndex, Fintype.card_fin])
  exact ⟨fpQ, lfQ, rankQ, chartsQ⟩

/-- A bundle of nonzero degree with at least its rank in sections contains a
saturated line of positive degree. Otherwise evaluation of rank-many sections
gives a global trivialization. -/
theorem properSmoothCurve_exists_saturatedPositiveLine_of_sections
    (dimX : topologicalKrullDim X ≤ 1) (G : X.Modules)
    {ι : Type u} [Fintype ι] {n : ℕ} (rank : ι ≃ Fin (n + 1))
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ G.over U))
    (deg : schemeCurveBundleDegree p G ≠ 0)
    (sections : letI := schemeGlobalSectionsModuleOfMorphism p G; n + 1 ≤ Module.finrank k Γ(G, ⊤)) :
    ∃ P : G.Submodule, schemeLineCharts P.toSheafOfModules ∧
      (∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x) ((Scheme.Modules.presheaf (cokernel P.ι)).stalk x)) ∧
      0 < schemeCohomologicalLineDegree p P.toSheafOfModules := by
  classical
  by_contra h
  have bound : schemeSaturatedLineDegreesNonpositive p G :=
    fun P line tf => le_of_not_gt (fun pos => h ⟨P, line, tf, pos⟩)
  let := schemeGlobalSectionsModuleOfMorphism p G
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank sections
  have := properSmoothCurve_fullRankEvaluation_isIso_of_line_degree_bound p G rank dimX charts bound
    (s ∘ rank) (hs.comp rank rank.injective)
  let e := asIso (schemeSectionFrameMap G ι (s ∘ rank))
  exact deg ((schemeCurveBundleDegree_iso p e).symm.trans
    (schemeCurveBundleDegree_trivial p ι (properSmoothCurve_unit_finiteCurveCohomology p dimX)))

/-- For a rank-seven degree-one bundle with seven sections, the minimum-slope
inequality on bundle quotients of ranks six and five suffices to construct the
degree-one line and the rank-six quotient required in the weighted exclusion. -/
theorem properSmoothCurve_weightedDegreeOne_lineQuotient
    (dimX : topologicalKrullDim X ≤ 1) (G : X.Modules)
    {ι κ : Type u} [Fintype ι] [Fintype κ] (seven : ι ≃ Fin 7) (six : κ ≃ Fin 6)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ G.over U))
    (deg : schemeCurveBundleDegree p G = 1)
    (sections : letI := schemeGlobalSectionsModuleOfMorphism p G; 7 ≤ Module.finrank k Γ(G, ⊤))
    (nonnegative : ∀ (H : X.Modules) (q : G ⟶ H), Epi q → H.IsFinitePresentation → H.IsLocallyFree →
      (schemeGenericBundleRank H = 5 ∨ schemeGenericBundleRank H = 6) → 0 ≤ schemeCurveBundleDegree p H) :
    ∃ P : G.Submodule, schemeLineCharts P.toSheafOfModules ∧
      schemeCohomologicalLineDegree p P.toSheafOfModules = 1 ∧
      (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
        ((schemeTrivialBundle X κ).over U ≅ (ambientQuotientSheaf G P).over U)) ∧
      schemeSaturatedLineDegreesNonpositive p (ambientQuotientSheaf G P) := by
  obtain ⟨P, line, tf, pos⟩ := properSmoothCurve_exists_saturatedPositiveLine_of_sections
    p dimX G seven charts (by omega) sections
  let Q : X.Modules := ambientQuotientSheaf G P
  let S := ambientSubsheafExtension G P
  have exactS := ambientSubsheafExtension_shortExact G P
  obtain ⟨fpQ, lfQ, rankQ, chartsQ⟩ := properSmoothCurve_saturatedLine_quotientCharts
    p dimX G P seven six charts line tf
  have := schemeFinitePresentation_of_bundleCharts G charts
  have hfin := sheaf_stalk_finite_of_finitePresentation G (genericPoint X)
  have qdeg := nonnegative Q (cokernel.π P.ι) (inferInstanceAs (Epi (cokernel.π P.ι))) fpQ lfQ (Or.inr rankQ)
  let := schemeGlobalSectionsModuleOfMorphism p G
  let := schemeModuleCohomologyModule p G 0
  have : Module.Finite k Γ(G, ⊤) := Module.finite_of_finrank_pos (lt_of_lt_of_le (by decide : 0 < 7) sections)
  have cohomG : schemeFiniteCurveCohomology p G :=
    ⟨Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p G).symm, properSmoothCurve_bundle_H1_finite G p dimX charts,
      properSmoothCurve_quasicoherent_higherCohomology_subsingleton p dimX G⟩
  have cohomJ := properSmoothCurve_line_finiteCurveCohomology p dimX _ line
  have add := schemeCurveBundleDegree_shortExact p S exactS cohomJ cohomG hfin
  change schemeCurveBundleDegree p G = schemeCurveBundleDegree p P.toSheafOfModules + schemeCurveBundleDegree p Q at add
  rw [deg, schemeCurveBundleDegree_eq_lineDegree p _ line] at add
  have degQ : schemeCurveBundleDegree p Q = 0 := by omega
  have cohomQ := schemeFiniteCurveCohomology_quotient_of_shortExact p S exactS cohomJ cohomG
  refine ⟨P, line, by omega, chartsQ, ?_⟩
  apply properSmoothCurve_saturatedLineDegreesNonpositive_of_quotientDegrees p dimX Q cohomQ.1 cohomQ.2.1 degQ
  intro H q epi fp lf hr
  change schemeGenericBundleRank Q = 6 at rankQ
  rw [rankQ] at hr
  have : Epi q := epi
  have : Epi (cokernel.π P.ι ≫ q) := inferInstanceAs (Epi ((cokernel.π P.ι : G ⟶ Q) ≫ q))
  exact nonnegative H (cokernel.π P.ι ≫ q) this fp lf (Or.inl (by omega))

end Normalizer
