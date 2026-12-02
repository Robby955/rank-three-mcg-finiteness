import Normalizer.AffineModuleSectionComparison
import Normalizer.CurveBundleDegree
import Normalizer.FiniteMapH1
import Mathlib.RingTheory.Localization.Finiteness

/-! Finiteness of vector-bundle cohomology on a smooth proper integral curve,
using its finite morphism to the projective line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace LaurentPolynomial
open scoped LaurentPolynomial
universe u
variable {X : Scheme.{u}} (F : X.Modules)

/-- The module of sections of a finite-rank bundle over an affine open is finite. -/
theorem schemeBundle_affineOpen_sections_finite {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty ((schemeTrivialBundle X ι).over V ≅ F.over V))
    {U : X.Opens} (hU : IsAffineOpen U) : Module.Finite Γ(X, U) Γ(F, U) := by
  classical
  have := schemeFinitePresentation_of_bundleCharts F charts
  let T : Set Γ(X, U) := {r | Module.Finite Γ(X, X.basicOpen r) Γ(F, X.basicOpen r)}
  have hT : Ideal.span T = ⊤ := by
    apply (hU.iSup_basicOpen_eq_self_iff (s := T)).mp
    refine le_antisymm (iSup_le fun (r : T) => X.basicOpen_le r.val) ?_
    intro x hx
    obtain ⟨V, hxV, ⟨e⟩⟩ := charts x
    obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    have hrT : r ∈ T := Module.Finite.of_basis (bundleLocalFrameBasis (Fintype.equivFin ι) e _ hr)
    exact Opens.mem_iSup.mpr ⟨⟨r, hrT⟩, hxr⟩
  let D (r : T) := X.basicOpen r.val
  let i (r : T) : D r ≤ U := X.basicOpen_le r.val
  let alg (r : T) : Algebra Γ(X, U) Γ(X, D r) := (X.presheaf.map (homOfLE (i r)).op).hom.toAlgebra
  let modl (r : T) : Module Γ(X, U) Γ(F, D r) := sectionScalars F (i r)
  have loc (r : T) : IsLocalization.Away r.val Γ(X, D r) := hU.isLocalization_of_eq_basicOpen _ _ rfl
  have tower (r : T) : IsScalarTower Γ(X, U) Γ(X, D r) Γ(F, D r) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have localized (r : T) : IsLocalizedModule.Away r.val (sectionRestriction F (i r)) :=
    affineOpen_localizes F hU r.val (i r) rfl
  exact Module.Finite.of_localizationSpan' T hT (Rₚ := fun r => Γ(X, D r))
    (fun r => sectionRestriction F (i r)) (fun r => r.property)

section Laurent
variable {k : Type u} [Field k] (f : X ⟶ projectiveLine k)
local notation "Chart(" i ")" => projectiveLineChart k i
local notation "Overlap" => finiteMapOverlap f

@[instance_reducible] private def chartScalars (i : Fin 2) : Module Γ(projectiveLine k, Chart(i)) Γ(F, (f ⁻¹ᵁ Chart(i))) :=
  Module.compHom _ (f.app Chart(i)).hom

@[instance_reducible] private def overlapScalars : Module k[T;T⁻¹] Γ(F, Overlap) :=
  Module.compHom _ (finiteMapLaurentHom f)

private theorem scalar_restrict (i : Fin 2) (r : Γ(projectiveLine k, Chart(i))) :
    finiteMapChartRestriction f i (f.app _ r) = finiteMapLaurentHom f (projectiveChartLaurentHom k i r) := by
  let := finiteMapChartAlgebra f i
  let := finiteMapLaurentAlgebra f
  have h := (finiteMapChartSemilinear f i).map_smulₛₗ r 1
  change finiteMapChartRestriction f i (f.app _ r * 1) =
    finiteMapLaurentHom f (projectiveChartLaurentHom k i r) * finiteMapChartRestriction f i 1 at h
  simpa only [map_one, mul_one] using h

private def chartSemilinear (i : Fin 2) :
    letI := chartScalars F f i
    letI := overlapScalars F f
    Γ(F, (f ⁻¹ᵁ Chart(i))) →ₛₗ[projectiveChartLaurentHom k i] Γ(F, Overlap) := by
  letI := chartScalars F f i
  letI := overlapScalars F f
  refine { (F.presheaf.map (homOfLE (finiteMapOverlap_le f i)).op).hom with map_smul' := ?_ }
  intro r z
  change F.val.map _ (f.app _ r • z) = finiteMapLaurentHom f (projectiveChartLaurentHom k i r) • _
  rw [F.val.map_smul]
  exact congrArg (fun a : Γ(X, Overlap) => a • F.val.map (homOfLE (finiteMapOverlap_le f i)).op z)
    (scalar_restrict f i r)

private theorem chart_denominator [IsAffineHom f] [F.IsQuasicoherent] (i : Fin 2) :
    letI := chartScalars F f i
    letI := overlapScalars F f
    ∀ z : Γ(F, Overlap), ∃ n : ℤ, ∃ a : Γ(F, (f ⁻¹ᵁ Chart(i))), (T n : k[T;T⁻¹]) • z = chartSemilinear F f i a := by
  let H := finiteMapOverlap_le f i
  let r := f.app _ (projectiveLineChartRatio k i)
  let := sectionScalars F H
  have := affineOpen_localizes F ((projectiveLineChart_isAffine k i).preimage f) r H (finiteMapOverlap_eq_basicOpen f i)
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalizedModule.Away.surj (sectionRestriction F H) r z
  refine ⟨(n : ℤ) * projectiveChartExponent i, a, ?_⟩
  change finiteMapChartRestriction f i (r ^ n) • z = _ at ha
  change finiteMapLaurentHom f (T _) • z = _
  have hr : finiteMapChartRestriction f i r = finiteMapLaurentHom f (T (projectiveChartExponent i)) := by
    rw [← projectiveChartLaurentHom_ratio]
    exact scalar_restrict f i _
  rwa [map_pow, hr, ← map_pow, T_pow] at ha

private def boundary (p : X ⟶ Spec (.of k)) (U V : X.Opens) (hc : U ⊔ V = ⊤) (W : X.Opens) (h : W = U ⊓ V) :
    letI := schemeOpenSectionsModule p W F
    letI := schemeModuleCohomologyModule p F 1
    Γ(F, W) →ₗ[k] Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) 1 := by
  subst W
  exact twoOpenSectionδ p U V hc F

private theorem boundary_surjective (p : X ⟶ Spec (.of k)) (U V : X.Opens) (hc : U ⊔ V = ⊤)
    (W : X.Opens) (h : W = U ⊓ V) (hU : IsAffineOpen U) (hV : IsAffineOpen V) [IsNoetherian X]
    [F.IsQuasicoherent] : Function.Surjective (boundary F p U V hc W h) := by
  subst W
  exact twoOpenSectionδ_surjective p U V hc F hU hV

private theorem boundary_zero (p : X ⟶ Spec (.of k)) (U V : X.Opens) (hc : U ⊔ V = ⊤)
    (W : X.Opens) (h : W = U ⊓ V) (z : Γ(F, W)) :
    boundary F p U V hc W h z = 0 ↔ ∃ s : Γ(F, U), ∃ t : Γ(F, V),
      F.presheaf.map (homOfLE (h.trans_le inf_le_left)).op s -
        F.presheaf.map (homOfLE (h.trans_le inf_le_right)).op t = z := by
  subst W
  exact twoOpenSectionδ_eq_zero_iff p U V hc F z

/-- A finite map to the projective line gives finite first cohomology for any
finite-rank vector bundle on its source. -/
theorem finiteMap_projectiveLine_bundle_H1_finite [IsFinite f] [IsNoetherian X]
    {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty ((schemeTrivialBundle X ι).over V ≅ F.over V)) :
    letI := schemeModuleCohomologyModule (f ≫ projectiveLineToSpec k) F 1
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) 1) := by
  have := schemeFinitePresentation_of_bundleCharts F charts
  let p := f ≫ projectiveLineToSpec k
  let := schemeModuleCohomologyModule p F 1
  let := schemeOpenSectionsModule p Overlap F
  let := overlapScalars F f
  let cs (i : Fin 2) := chartScalars F f i
  have tower : IsScalarTower k k[T;T⁻¹] Γ(F, Overlap) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a z
    exact congrArg (fun r : Γ(X, Overlap) => r • z) (finiteMapLaurentHom_C f a)
  have finite (i : Fin 2) : Module.Finite Γ(projectiveLine k, Chart(i)) Γ(F, (f ⁻¹ᵁ Chart(i))) := by
    let := finiteMapChartAlgebra f i
    have := finiteMapChart_module_finite f i
    have := schemeBundle_affineOpen_sections_finite F charts ((projectiveLineChart_isAffine k i).preimage f)
    have : IsScalarTower Γ(projectiveLine k, Chart(i)) Γ(X, (f ⁻¹ᵁ Chart(i))) Γ(F, (f ⁻¹ᵁ Chart(i))) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact Module.Finite.trans Γ(X, (f ⁻¹ᵁ Chart(i))) _
  choose n v hv using fun (i : Fin 2) =>
    Module.Finite.exists_fin (R := Γ(projectiveLine k, Chart(i))) (M := Γ(F, (f ⁻¹ᵁ Chart(i))))
  let phi (i : Fin 2) := chartSemilinear F f i
  let delta := boundary F p (f ⁻¹ᵁ Chart(0)) (f ⁻¹ᵁ Chart(1)) (projectiveLinePullbackChart_cover f) Overlap (finiteMapOverlap_eq_inf f)
  have hz (i : Fin 2) (a : Γ(F, (f ⁻¹ᵁ Chart(i)))) : delta (phi i a) = 0 := by
    apply (boundary_zero F p (f ⁻¹ᵁ Chart(0)) (f ⁻¹ᵁ Chart(1)) _ _ _ _).mpr
    fin_cases i
    · exact ⟨a, 0, by simp only [map_zero, sub_zero]; rfl⟩
    · exact ⟨0, -a, by simp only [map_zero, map_neg, zero_sub, neg_neg]; rfl⟩
  have span (i : Fin 2) := laurentChart_span_eq_top k _ (phi i) (v i) (hv i) (chart_denominator F f i)
  have image (i : Fin 2) := laurentChart_range_eq_span k _ (phi i) (v i) (hv i)
    (projectiveLineChartSectionsPolynomialEquiv k i) (projectiveChartExponent i) (projectiveChartLaurentHom_eval k i)
  apply laurentChart_boundary_finite k (phi 0 ∘ v 0) (phi 1 ∘ v 1) (span 0) (span 1) delta
    (boundary_surjective F p _ _ _ _ _ (projectiveLinePullbackChart_isAffine f 0) (projectiveLinePullbackChart_isAffine f 1))
  · intro z h
    have he := image 0
    rw [projectiveChartExponent_range_zero] at he
    obtain ⟨a, rfl⟩ := (Set.ext_iff.mp he z).mpr h
    exact hz _ a
  · intro z h
    have he := image 1
    rw [projectiveChartExponent_range_one] at he
    obtain ⟨a, rfl⟩ := (Set.ext_iff.mp he z).mpr h
    exact hz _ a

/-- The actual first cohomology of any vector bundle on a proper smooth
integral curve is finite over its specified base field. -/
theorem properSmoothCurve_bundle_H1_finite [IsIntegral X] (p : X ⟶ Spec (.of k))
    [IsProper p] [Smooth p] (hdim : topologicalKrullDim X ≤ 1) {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty ((schemeTrivialBundle X ι).over V ≅ F.over V)) :
    letI := schemeModuleCohomologyModule p F 1
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) 1) := by
  have := properScheme_isNoetherian_overField p
  obtain ⟨f, rfl, hf⟩ := properSmoothCurve_exists_finite_projectiveLine p hdim
  exact finiteMap_projectiveLine_bundle_H1_finite F f charts

end Laurent

end Normalizer
