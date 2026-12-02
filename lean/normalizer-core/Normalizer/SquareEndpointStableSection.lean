import Normalizer.SquareEndpointSectionPairing
import Normalizer.SquareEndpointQuotientDual
import Normalizer.SquareEndpointCanonicalEstimate
import Normalizer.SquareEndpointCanonicalInvariants

/-! The strict section estimate for a parabolically stable vector bundle
with its ordinary canonical dual and its actual contraction morphism.
For Ω = ω(D), the corresponding weak inequality is Proposition 5.2.3 of
Landesman and Litt, “Canonical representations of surface groups,”
Ann. of Math. 199 (2024), 823–897. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
universe u
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "H(" A "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) A) n

/-- The Serre pairing in degree one identifies morphisms into the canonical
line with the dual of first cohomology, by finite-dimensional biduality. -/
def schemeEndpoint_homDualOfSerre (B ω : X.Modules)
    (finite : schemeFiniteCurveCohomology p (moduleHomSheaf B ω rc))
    (serre : SchemeEndpointSerrePairings p B (moduleHomSheaf B ω rc)) :
    letI := schemeModuleCohomologyModule p B 1
    (B ⟶ ω) ≃ Module.Dual k (H(B,1)) := by
  let D := moduleHomSheaf B ω rc
  let := schemeModuleCohomologyModule p B 1
  let := schemeModuleCohomologyModule p D 0
  let := schemeGlobalSectionsModuleOfMorphism p D
  have := finite.1
  let a : (B ⟶ ω) ≃ Γ(D,⊤) := (schemeRelativeHomGlobalSectionsEquiv (𝟙 X) B ω).symm.toEquiv
  exact a.trans ((schemeModuleCohomologyEquiv₀ p D).symm.toEquiv.trans
    ((Module.evalEquiv k (H(D,0))).toEquiv.trans serre.one.some.dualMap.toEquiv))

/-- For a parabolically stable bundle of parabolic degree zero and rank at least two,
the contraction of a nonzero differential has section rank strictly greater than
the genus minus the rank of the bundle. The coefficient line Ω may carry poles. -/
theorem schemeEndpoint_stable_section_strict (dimX : topologicalKrullDim X ≤ 1)
    (E ω Ω : X.Modules) (line : schemeLineCharts ω) (logLine : schemeLineCharts Ω)
    {I : Type u} [Fintype I] (frame : SchemeEndpointBundleCharts E I)
    {α : Type*} [Fintype α] {mark : α → X} (flags : SchemeEndpointParabolicFlags E mark)
    (stable : SchemeEndpointParabolicallyStable p flags) (rank : 2 ≤ schemeGenericBundleRank E)
    (g : ℕ) (hg : 2 ≤ g)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (generated : schemeEndpointGeneratedBySections ω)
    (serre : ∀ (B : X.Modules) {J : Type u} [Fintype J], SchemeEndpointBundleCharts B J →
      SchemeEndpointSerrePairings p B (moduleHomSheaf B ω rc))
    (v : Γ(moduleTensorSheaf E Ω rc,⊤)) (hv : v ≠ 0) :
    letI := schemeGlobalSectionsModuleOfMorphism p (moduleTensorSheaf (schemeDualSheaf E) ω rc)
    letI := schemeGlobalSectionsModuleOfMorphism p (moduleTensorSheaf ω Ω rc)
    g < schemeGenericBundleRank E +
      Module.finrank k (schemeLogDifferentialContractionLinear p Ω E ω logLine line v).range := by
  classical
  let F : X.Modules := moduleTensorSheaf (schemeDualSheaf E) ω rc
  let f := schemeSquareEndpointSectionPairing Ω E ω logLine line v
  have charts : SchemeEndpointBundleCharts F I := schemeSquareEndpoint_source_charts E ω line frame
  have := schemeFinitePresentation_of_bundleCharts F charts
  have : Module.Finite X.functionField (F.presheaf.stalk (genericPoint X)) :=
    sheaf_stalk_finite_of_finitePresentation F (genericPoint X)
  obtain ⟨U,hu,⟨e⟩⟩ := frame (genericPoint X)
  have rE := Module.finrank_eq_card_basis (schemeLocalFrameStalkBasis (Fintype.equivFin I) e (genericPoint X) hu)
  rw [Fintype.card_fin] at rE
  have rF : schemeGenericBundleRank F = schemeGenericBundleRank E :=
    (schemeSquareEndpoint_source_rank E ω line frame).trans rE.symm
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have unitLine : schemeLineCharts O := fun _ => ⟨⊤,trivial,⟨Iso.refl _⟩⟩
  obtain ⟨sections,degree⟩ := schemeEndpoint_canonical_invariants p dimX ω line g genus
    (serre O (schemeLineCharts_finiteFrame O unitLine))
  have result := schemeEndpoint_canonical_strict F p g hg genus f
    (schemeSquareEndpoint_target_lineCharts Ω ω logLine line)
    (schemeSquareEndpointSectionPairing_ne_zero Ω E ω logLine line frame v hv) charts
    (properSmoothCurve_bundle_finiteCurveCohomology F charts p dimX)
    (fun W => properSmoothCurve_genericSubspaceClosure_finiteCohomology F W charts p dimX)
    (rF.symm ▸ rank) (fun W => by
      let S := schemeGenericSubspaceClosure F W
      let Q := cokernel S.ι
      let q : F ⟶ Q := cokernel.π S.ι
      have cq := properSmoothCurve_genericSubspaceClosure_quotientCharts F W charts p dimX
      have quotient := schemeEndpoint_quotientDual_degree p dimX E ω line frame cq flags stable g genus q (serre Q cq)
      exact ⟨quotient.1, fun pos smaller => quotient.2 pos (smaller.trans_eq rF)⟩)
    (schemeEndpoint_canonical_cut F p charts dimX ω line generated g sections degree (fun W => by
      let B := (schemeGenericSubspaceClosure F W).toSheafOfModules
      let D := moduleHomSheaf B ω rc
      have cb := properSmoothCurve_genericSubspaceClosure_charts F W charts p dimX
      have cd : SchemeEndpointBundleCharts D (ULift.{u} (Fin (schemeGenericBundleRank B))) := by
        intro x
        obtain ⟨U,hu,⟨b⟩⟩ := cb x
        obtain ⟨V,hv,⟨l⟩⟩ := line x
        exact ⟨U ⊓ V,⟨hu,hv⟩,⟨schemeBundleHomChart b l _ inf_le_left inf_le_right⟩⟩
      exact schemeEndpoint_homDualOfSerre p B ω
        (properSmoothCurve_bundle_finiteCurveCohomology D cd p dimX) (serre B cb)))
  rw [rF] at result
  exact result.trans_eq (congrArg (schemeGenericBundleRank E + ·)
    (schemeSquareEndpointSectionPairing_rank Ω E ω logLine line p v))

/-- At the endpoint a semistable bundle contains a nonzero proper vector
subbundle of the same parabolic slope. The degree uses its induced fibre flags. -/
theorem schemeEndpoint_semistable_equal_slope_subbundle (dimX : topologicalKrullDim X ≤ 1)
    (E ω Ω : X.Modules) (line : schemeLineCharts ω) (logLine : schemeLineCharts Ω)
    {I : Type u} [Fintype I] (frame : SchemeEndpointBundleCharts E I)
    {α : Type*} [Fintype α] {mark : α → X} (flags : SchemeEndpointParabolicFlags E mark)
    (semistable : SchemeEndpointParabolicallySemistable p flags) (rank : 2 ≤ schemeGenericBundleRank E)
    (g : ℕ) (hg : 2 ≤ g)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (generated : schemeEndpointGeneratedBySections ω)
    (serre : ∀ (B : X.Modules) {J : Type u} [Fintype J], SchemeEndpointBundleCharts B J →
      SchemeEndpointSerrePairings p B (moduleHomSheaf B ω rc))
    (v : Γ(moduleTensorSheaf E Ω rc,⊤)) (hv : v ≠ 0)
    (endpoint : letI := schemeGlobalSectionsModuleOfMorphism p (moduleTensorSheaf (schemeDualSheaf E) ω rc)
    letI := schemeGlobalSectionsModuleOfMorphism p (moduleTensorSheaf ω Ω rc)
    schemeGenericBundleRank E +
      Module.finrank k (schemeLogDifferentialContractionLinear p Ω E ω logLine line v).range ≤ g) :
    ∃ (B : X.Modules) (j : B ⟶ E), SchemeEndpointIsSubbundle j ∧
      0 < schemeGenericBundleRank B ∧ schemeGenericBundleRank B < schemeGenericBundleRank E ∧
      schemeEndpointParabolicSubdegree p flags j = 0 := by
  by_contra missing
  have stable : SchemeEndpointParabolicallyStable p flags := ⟨semistable, by
    intro B j sub pos proper
    exact lt_of_le_of_ne (semistable.2 j sub) (fun eq => missing ⟨B,j,sub,pos,proper,eq⟩)⟩
  exact (not_lt_of_ge endpoint) (schemeEndpoint_stable_section_strict p dimX E ω Ω line logLine
    frame flags stable rank g hg genus generated serre v hv)

end Normalizer
