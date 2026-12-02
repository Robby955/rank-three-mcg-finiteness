import Normalizer.LogPeriodSheafPairingDivisor
import Normalizer.SquareEndpointBundleDuality
import Normalizer.SquareEndpointBundle

/-! The sheaf morphism induced by a prescribed section in the contraction
of Landesman and Litt, *Canonical representations of surface groups*,
Proposition 5.2.3. Local coordinate covectors detect its nonvanishing even
when its induced map on global sections is zero. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf

/-- Local covectors into a line detect every map into a vector bundle.
The argument works on an arbitrary scheme, including at zeros of the map. -/
theorem schemeModuleHomPrecompose_eq_zero_iff {B E ω : X.Modules} (a : B ⟶ E)
    {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (line : schemeLineCharts ω) : schemeModuleHomPrecompose a ω = 0 ↔ a = 0 := by
  constructor
  · intro ha
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change a.app V.unop s = 0
    apply TopCat.Presheaf.section_ext ⟨E.presheaf,E.isSheaf⟩ V.unop
    intro x hx
    obtain ⟨U,hU,⟨e⟩⟩ := charts x
    obtain ⟨P,hP,⟨l⟩⟩ := line x
    let W := V.unop ⊓ (U ⊓ P)
    have hW : x ∈ W := ⟨hx,hU,hP⟩
    have hv : W ≤ V.unop := inf_le_left
    have hu : W ≤ U := inf_le_right.trans inf_le_left
    have hp : W ≤ P := inf_le_right.trans inf_le_right
    let z := B.val.map (homOfLE hv).op s
    have kill : a.app W z = 0 := by
      apply (schemeBundleChartAt e.symm W hu).injective
      apply (schemeTrivialCoordinates X ι W).injective
      rw [map_zero, map_zero]
      funext i
      let c := schemeBundleChartCovector e l W hu hp i
      have eq := congrArg (fun f : moduleHomSheaf E ω rc ⟶ moduleHomSheaf B ω rc =>
        moduleHomEval B ω rc W W le_rfl (f.val.app (op W) c) z) ha
      rw [schemeModuleHomPrecompose_eval] at eq
      have k : moduleHomEval E ω rc W W le_rfl c (a.app W z) = 0 := eq.trans (by
        change moduleHomEval B ω rc W W le_rfl 0 z = 0
        rw [moduleHomEval_zero, LinearMap.zero_apply])
      change moduleLineFrameAt ω l W hp ((schemeTrivialProjection X ι i).val.app (op W)
        (schemeBundleChartAt e.symm W hu (a.app W z))) = 0 at k
      rw [schemeTrivialCoordinates_apply]
      exact (moduleLineFrameAt ω l W hp).map_eq_zero_iff.mp k
    rw [map_zero, ← E.presheaf.germ_res_apply (homOfLE hv) x hW (a.app V.unop s)]
    change E.presheaf.germ W x hW (E.val.map (homOfLE hv).op (a.app V.unop s)) = 0
    have hn : a.app W z = E.val.map (homOfLE hv).op (a.app V.unop s) :=
      PresheafOfModules.naturality_apply a.val (homOfLE hv).op s
    exact (congrArg (E.presheaf.germ W x hW) (hn.symm.trans kill)).trans (map_zero _)
  · rintro rfl
    ext V c : 4
    apply moduleHom_ext
    intro W h z
    rw [schemeModuleHomPrecompose_eval]
    change moduleHomEval E ω rc V.unop W h c (0 : Γ(E,W)) =
      moduleHomEval B ω rc V.unop W h 0 z
    rw [map_zero, moduleHomEval_zero, LinearMap.zero_apply]

variable (Ω E ω : X.Modules) (hΩ : schemeLineCharts Ω) (hω : schemeLineCharts ω)
local notation "F" => moduleTensorSheaf (schemeDualSheaf E) ω rc
local notation "T" => moduleTensorSheaf ω Ω rc

/-- The contraction with a prescribed E-valued differential as a morphism
of the actual tensor sheaves Eᵛ ⊗ ω ⟶ ω ⊗ Ω. -/
def schemeSquareEndpointSectionPairing (v : Γ(moduleTensorSheaf E Ω rc,⊤)) : F ⟶ T :=
  (schemeCanonicalCovectorSheafIso E ω hω).hom ≫
    schemeModuleHomPrecompose (schemeLogDifferentialHomEquiv Ω E hΩ v) ω ≫
    (schemeLogDifferentialSheafIso Ω ω hΩ).inv

include hΩ hω in
/-- The target of the contraction is a line bundle. -/
theorem schemeSquareEndpoint_target_lineCharts : schemeLineCharts T := by
  have dual : schemeLineCharts (schemeDualSheaf Ω) := by
    intro x
    obtain ⟨U,hU,⟨e⟩⟩ := hΩ x
    exact ⟨U,hU,⟨schemeDualLineFrameIso Ω e⟩⟩
  intro x
  obtain ⟨U,hU,⟨e⟩⟩ := schemeLineCharts_internalHom (schemeDualSheaf Ω) ω dual hω x
  exact ⟨U,hU,⟨e ≪≫ (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso
    (schemeLogDifferentialSheafIso Ω ω hΩ).symm⟩⟩

/-- Nonvanishing of the prescribed section implies nonvanishing of the
sheaf morphism on a locally free coefficient, in every finite rank. -/
theorem schemeSquareEndpointSectionPairing_ne_zero {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (v : Γ(moduleTensorSheaf E Ω rc,⊤)) (hv : v ≠ 0) :
    schemeSquareEndpointSectionPairing Ω E ω hΩ hω v ≠ 0 := by
  intro eqn
  let c := schemeCanonicalCovectorSheafIso E ω hω
  let t := schemeLogDifferentialSheafIso Ω ω hΩ
  let a := schemeLogDifferentialHomEquiv Ω E hΩ v
  have zero : schemeModuleHomPrecompose a ω = 0 := by
    apply (cancel_epi c.hom).mp
    apply (cancel_mono t.inv).mp
    simpa only [Category.assoc, comp_zero, zero_comp, schemeSquareEndpointSectionPairing, c, a, t] using eqn
  exact hv ((schemeLogDifferentialHomEquiv Ω E hΩ).map_eq_zero_iff.mp
    ((schemeModuleHomPrecompose_eq_zero_iff a charts hω).mp zero))

/-- On global sections the sheaf morphism is the prescribed multiplication
map, including for sections that have no global pure-tensor expression. -/
theorem schemeSquareEndpointSectionPairing_apply (v : Γ(moduleTensorSheaf E Ω rc,⊤)) (w : Γ(F,⊤)) :
    (schemeSquareEndpointSectionPairing Ω E ω hΩ hω v).val.app (op ⊤) w =
      schemeLogDifferentialContraction Ω E ω v w := by
  apply (schemeLogDifferentialHomEquiv Ω ω hΩ).injective
  rw [schemeLogDifferentialContraction_comp Ω E ω hΩ hω,
    ← schemeLogDifferentialSheafIso_section]
  let e := schemeLogDifferentialSheafIso Ω ω hΩ
  let c := schemeCanonicalCovectorSheafIso E ω hω
  let a := schemeLogDifferentialHomEquiv Ω E hΩ v
  let b := c.hom.val.app (op ⊤) w
  let t := (schemeModuleHomPrecompose a ω).val.app (op ⊤) b
  let j := ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso e).toLinearEquiv
  change schemeRelativeHomGlobalSectionsEquiv (𝟙 X) _ _ (j (j.symm t)) = _
  rw [LinearEquiv.apply_symm_apply, ← schemeCanonicalCovectorSheafIso_section]
  ext V z
  rfl

/-- The number entering the strict endpoint theorem is the rank of the
actual global multiplication map for the chosen differential. -/
theorem schemeSquareEndpointSectionPairing_rank {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (v : Γ(moduleTensorSheaf E Ω rc,⊤)) :
    letI := schemeGlobalSectionsModuleOfMorphism p F
    letI := schemeGlobalSectionsModuleOfMorphism p T
    squareEndpointSectionRank p (schemeSquareEndpointSectionPairing Ω E ω hΩ hω v) =
      Module.finrank k (schemeLogDifferentialContractionLinear p Ω E ω hΩ hω v).range := by
  let := schemeGlobalSectionsModuleOfMorphism p F
  let := schemeGlobalSectionsModuleOfMorphism p T
  have h : schemeGlobalSectionsMap p (schemeSquareEndpointSectionPairing Ω E ω hΩ hω v) =
      schemeLogDifferentialContractionLinear p Ω E ω hΩ hω v := by
    ext w
    rw [schemeLogDifferentialContractionLinear_apply]
    exact schemeSquareEndpointSectionPairing_apply Ω E ω hΩ hω v w
  exact congrArg (fun f : Γ(F,⊤) →ₗ[k] Γ(T,⊤) => Module.finrank k f.range) h

end Normalizer
