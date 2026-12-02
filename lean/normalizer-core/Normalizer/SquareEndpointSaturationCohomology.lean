import Normalizer.BundleCohomologyFiniteness
import Normalizer.GenericSubspaceClosure
import Normalizer.SquareEndpointHN
import Normalizer.BundlePushforwardChart
import Normalizer.WeightedFibreHN

/-! Affine localization and finite cohomology for the saturation of a generic
subspace of a vector bundle on a smooth proper integral curve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : X.Modules)
local notation "η" => genericPoint X
variable (W : Submodule X.functionField (E.presheaf.stalk (genericPoint X)))
include W
local notation "S" => schemeGenericSubspaceClosure E W
local notation "N" => (SheafOfModules.Submodule.toSheafOfModules (schemeGenericSubspaceClosure E W) : X.Modules)

/-- Sections with generic germ in a prescribed subspace localize on every
principal affine open. A lift after clearing denominators still has germ in the
subspace, since it restricts to a multiple of the given section. -/
theorem schemeGenericSubspaceClosure_localizes [E.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X,U)) :
    letI := sectionScalars N (X.basicOpen_le r)
    IsLocalizedModule.Away r (sectionRestriction N (X.basicOpen_le r)) := by
  let D := X.basicOpen r
  let h : D ≤ U := X.basicOpen_le r
  let := sectionScalars N h
  let := sectionScalars E h
  have := affineOpen_localizes E hU r h rfl
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · have unit : IsUnit (X.presheaf.map (homOfLE h).op r) := X.toRingedSpace.isUnit_res_basicOpen r
    exact (Module.End.isUnit_iff _).mpr (IsUnit.smul_bijective (β := Γ(N,D)) unit)
  · intro s
    by_cases hg : η ∈ D
    · obtain ⟨n,a,ha⟩ := IsLocalizedModule.Away.surj (sectionRestriction E h) r s.val
      have ha' : X.presheaf.map (homOfLE h).op (r ^ n) • s.val =
          E.presheaf.map (homOfLE h).op a := ha
      have hh : a ∈ (S).obj (op U) := by
        intro _
        rw [← E.presheaf.germ_res_apply (homOfLE h) η hg a, ← ha', schemeModule_germ_smul]
        exact W.smul_mem _ (s.property hg)
      exact ⟨n, ⟨a,hh⟩, Subtype.ext ha⟩
    · have emp : D = ⊥ := bot_unique fun x hx =>
        (hg ((genericPoint_specializes x).mem_open D.isOpen hx)).elim
      obtain ⟨n,hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU.isCompact r).mpr emp
      exact ⟨n, 0, by rw [hn,zero_smul,map_zero]⟩
  · intro s hs
    have zero : sectionRestriction E h s.val = sectionRestriction E h 0 :=
      (congrArg Subtype.val hs).trans (map_zero _).symm
    obtain ⟨n,hn⟩ := IsLocalizedModule.Away.exists_of_eq r zero
    exact ⟨n, Subtype.ext (hn.trans (smul_zero _))⟩

variable {ι : Type u} [Fintype ι]
variable (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
  Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))

include charts in
/-- The saturation of any generic subspace in a finite-rank vector bundle
on a locally Noetherian integral scheme is finitely presented. -/
theorem schemeGenericSubspaceClosure_finitePresentation [IsLocallyNoetherian X] :
    (N).IsFinitePresentation := by
  have := schemeFinitePresentation_of_bundleCharts E charts
  let 𝒰 := Scheme.AffineOpenCover.ofIsOpenCover (fun U : X.affineOpens => U.val)
    (iSup_affineOpens_eq_top X) (fun U => U.property)
  refine sheaf_isFinitePresentation_of_affineCover N 𝒰 ?_
  intro i
  let U : X.affineOpens := i
  let M := Scheme.Modules.restrict N U.2.fromSpec
  have : IsIso M.fromTildeΓ := (isIso_fromTildeΓ_iff_isLocalizing M).mpr fun r =>
    (affineOpen_localizes_iff N U.2 r (X.basicOpen_le r) rfl).mp
      (schemeGenericSubspaceClosure_localizes E W U.2 r)
  let e := (asIso M.fromTildeΓ).symm ≪≫ (tilde.functor _).mapIso (affineTopEquiv N U.2).toModuleIso
  have : IsNoetherianRing Γ(X,U.val) := IsLocallyNoetherian.component_noetherian U
  have := schemeBundle_affineOpen_sections_finite E charts U.2
  let T : Submodule Γ(X,U.val) Γ(E,U.val) := (S).obj (op U.val)
  let M' := ModuleCat.of Γ(X,U.val) T
  have : Module.FinitePresentation Γ(X,U.val) M' := Module.finitePresentation_of_finite _ T
  obtain ⟨P,hP⟩ := tilde_exists_finitePresentation M'
  let := hP
  exact ⟨P.ofIsIso e.inv, inferInstance⟩

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p]
  (dimX : topologicalKrullDim X ≤ 1)

omit W [IsProper p] in
include p dimX in
private theorem torsionFree_charts (B : X.Modules) [B.IsFinitePresentation]
    (torsionFree : ∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x) (B.presheaf.stalk x)) :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
      ((schemeTrivialBundle X (ULift.{u} (Fin (schemeGenericBundleRank B)))).over U ≅ B.over U) := by
  have order : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  apply schemeBundleCharts_of_freeStalks_of_genericRank B _ (by simp)
  intro x
  have := smoothScheme_stalk_isRegularLocalRing k p x
  have := principalIdealRing_of_regularLocal_dim_le_one _ ((scheme_stalk_ringKrullDim_le x).trans order)
  have := sheaf_stalk_finite_of_finitePresentation B x
  have := torsionFree x
  exact Module.free_of_finite_type_torsion_free'

include p dimX charts in
/-- On a smooth integral curve the saturation has finite free charts of its
generic rank, including the rank-zero case. -/
theorem properSmoothCurve_genericSubspaceClosure_charts :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
      ((schemeTrivialBundle X (ULift.{u} (Fin (schemeGenericBundleRank N)))).over U ≅ (N).over U) := by
  have := properScheme_isNoetherian_overField p
  have := schemeGenericSubspaceClosure_finitePresentation E W charts
  apply torsionFree_charts p dimX N
  intro x
  obtain ⟨V,hx,⟨e⟩⟩ := charts x
  have := Module.Free.of_basis (schemeLocalFrameStalkBasis (Fintype.equivFin ι) e x hx)
  exact (schemeSubmoduleStalk_injective E S x).moduleIsTorsionFree _ (schemeModuleStalkMap (S).ι x).map_smul

include p dimX charts in
/-- The sheaf quotient by a generic saturation is also a vector bundle. -/
theorem properSmoothCurve_genericSubspaceClosure_quotientCharts :
    let Q : X.Modules := cokernel (S).ι
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
      ((schemeTrivialBundle X (ULift.{u} (Fin (schemeGenericBundleRank Q)))).over U ≅ Q.over U) := by
  have := properScheme_isNoetherian_overField p
  have := schemeFinitePresentation_of_bundleCharts E charts
  have := schemeGenericSubspaceClosure_finitePresentation E W charts
  have := sheaf_cokernel_isFinitePresentation (S).ι
  exact torsionFree_charts p dimX _ (schemeGenericSubspaceClosure_quotient_torsionFree E W)

omit W in
include charts dimX in
/-- Finite cohomology for every vector bundle on a smooth proper integral
curve over an algebraically closed field. If there is a nonzero global section,
its saturation is a line and its quotient has smaller rank. -/
theorem properSmoothCurve_bundle_finiteCurveCohomology [IsAlgClosed k] :
    schemeFiniteCurveCohomology p E := by
  classical
  have inductionStep (n : ℕ) : ∀ (G : X.Modules) (I : Type u) [Fintype I], (I ≃ Fin n) →
      (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U)) →
      schemeFiniteCurveCohomology p G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G I _ index frame
      by_cases nonzero : ∃ s : Γ(G,⊤), s ≠ 0
      · obtain ⟨s,hs⟩ := nonzero
        cases n with
        | zero =>
          obtain ⟨U,hη,⟨e⟩⟩ := frame η
          let basis := schemeLocalFrameStalkBasis index e η hη
          exact (hs (schemeBundle_sections_ext_generic G frame fun _ =>
            basis.equivFun.injective (funext fun i => i.elim0))).elim
        | succ n =>
          let L := schemeSaturatedSectionImage G s
          have line := smoothCurve_saturatedSectionImage_lineCharts G s index p dimX frame hs
          let J := ULift.{u} (Fin n)
          let eJ : J ≃ Fin n := Equiv.ulift
          obtain ⟨_,_,_,quotient⟩ := properSmoothCurve_saturatedLine_quotientCharts p dimX G L
            index eJ frame line (schemeSaturatedSectionImage_quotient_torsionFree G s)
          exact schemeSquareEndpoint_finiteCohomology_extension p (ambientSubsheafExtension G L)
            (ambientSubsheafExtension_shortExact G L)
            (properSmoothCurve_line_finiteCurveCohomology p dimX _ line)
            (ih n (Nat.lt_succ_self _) _ J eJ quotient)
      · have zero (s : Γ(G,⊤)) : s = 0 := not_ne_iff.mp fun h => nonzero ⟨s,h⟩
        have : Subsingleton Γ(G,⊤) := ⟨fun s t => (zero s).trans (zero t).symm⟩
        let := schemeGlobalSectionsModuleOfMorphism p G
        let := schemeModuleCohomologyModule p G 0
        have := schemeFinitePresentation_of_bundleCharts G frame
        exact ⟨Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p G).symm,
          properSmoothCurve_bundle_H1_finite G p dimX frame,
          properSmoothCurve_quasicoherent_higherCohomology_subsingleton p dimX G⟩
  exact inductionStep (Fintype.card ι) E ι (Fintype.equivFin ι) charts

include charts dimX in
/-- All generic saturations on the curve have finite-dimensional cohomology
in degrees zero and one and vanishing cohomology in higher degrees. -/
theorem properSmoothCurve_genericSubspaceClosure_finiteCohomology [IsAlgClosed k] :
    schemeFiniteCurveCohomology p N :=
  properSmoothCurve_bundle_finiteCurveCohomology N
    (properSmoothCurve_genericSubspaceClosure_charts E W charts p dimX) p dimX

end Normalizer
