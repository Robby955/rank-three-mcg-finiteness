import Normalizer.DivisorRestrictionQuotient
import Normalizer.LineCokernelBaseChange
import Normalizer.MarkedSectionFibre
import Normalizer.GeometricH0Specialization
import Normalizer.MarkedTwistSequence
import Normalizer.SmoothMarkedSectionCartier

/-! The geometric fibres of the restriction sequence for a thickened marking. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
variable {X B : Scheme.{u}} [IsNoetherian X] [IsIntegral X]

/-- The sequence with actual restriction of the twisted line to the divisor. -/
def schemeDivisorTwistSequence (D : X.IdealSheafData) (J : X.Modules)
    (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D)) (hJ : schemeLineCharts J) : ShortComplex X.Modules :=
  schemeLineMorphismDivisorComplex (schemeDivisorTwistInclusion D J) hJ (schemeDivisorTwist_lineCharts D J hI hJ)
    D (schemeDivisorTwistInclusion_zeroIdeal D J hI hJ)

/-- Twisting by a Cartier ideal and restricting to its divisor gives a short exact
sequence whenever some point lies outside the divisor. -/
theorem schemeDivisorTwistSequence_shortExact (D : X.IdealSheafData) (J : X.Modules)
    (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D)) (hJ : schemeLineCharts J)
    (outside : ∃ x : X, x ∉ D.support) : (schemeDivisorTwistSequence D J hI hJ).ShortExact := by
  let f := schemeDivisorTwistInclusion D J
  let hL := schemeDivisorTwist_lineCharts D J hI hJ
  have he := schemeDivisorTwistInclusion_zeroIdeal D J hI hJ
  apply ShortComplex.shortExact_of_iso (schemeLineMorphismDivisorComplexIso f hJ hL D he)
  have hmono : Mono f := by
    apply schemeLineMorphism_mono_of_ne_zero f hJ hL
    intro h
    change schemeLineMorphismZeroIdeal f hJ hL = D at he
    rw [h,schemeLineMorphismZeroIdeal_zero] at he
    obtain ⟨x,hx⟩ := outside
    apply hx
    rw [← he,Scheme.IdealSheafData.support_bot]
    trivial
  exact { exact := ShortComplex.cokernelSequence_exact f, mono_f := hmono, epi_g := inferInstanceAs (Epi (cokernel.π f)) }

omit [IsIntegral X] in
/-- Pullback of the actual restriction sequence is short exact on any integral test scheme
with a point off the divisor, including nonflat geometric fibres. -/
theorem schemeDivisorTwistSequence_pullback_shortExact {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (i : Y ⟶ X) (D : X.IdealSheafData) (J : X.Modules)
    (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D)) (hJ : schemeLineCharts J)
    (outside : ∃ y : Y, i y ∉ D.support) :
    ((schemeDivisorTwistSequence D J hI hJ).map (Scheme.Modules.pullback i)).ShortExact := by
  let f := schemeDivisorTwistInclusion D J
  let hL := schemeDivisorTwist_lineCharts D J hI hJ
  have eq := schemeDivisorTwistInclusion_zeroIdeal D J hI hJ
  apply ShortComplex.shortExact_of_iso ((Scheme.Modules.pullback i).mapShortComplex.mapIso
    (schemeLineMorphismDivisorComplexIso f hJ hL D eq))
  apply schemeLineCokernelSequence_pullback_shortExact i f hJ hL
  rwa [eq]

omit [AlgebraicGeometry.IsNoetherian X] [IsIntegral X] in
private theorem thickening_outside (π : X ⟶ B) [IsProper π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (n : ℕ) (b : B) (hg : 0 < schemeGeometricFibreGenus π b) :
    ∃ x : schemeGeometricFibreAt π b, (pullback.fst π (schemeGeometricPointAt B b)) x ∉ (p.ker ^ n).support := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  obtain ⟨x,hx⟩ := schemeGeometricFibre_exists_outside_markedSection π p hp b hg
  refine ⟨x,?_⟩
  cases n with
  | zero => simp; exact id
  | succ n =>
    rw [Scheme.IdealSheafData.support_pow_succ]
    change _ ∉ ((p.ker.support : Set X))
    rwa [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq]

/-- For every multiplicity, the same restriction sequence is exact on the total space
and remains exact after pullback to every geometric fibre of the positive-genus family. -/
theorem schemeMarkedTwistSequence_exact_on_family_and_fibres (π : X ⟶ B) [IsProper π] [GeometricallyIntegral π]
    (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (J : X.Modules) (hJ : schemeLineCharts J)
    (hI : schemeLineCharts (schemeEffectiveDivisorIdeal p.ker)) (n : ℕ)
    (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b) :
    let S := schemeDivisorTwistSequence (p.ker ^ n) J (schemeEffectiveDivisorIdeal_pow_lineCharts _ hI n) hJ
    S.ShortExact ∧ ∀ b : B, (S.map (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b)))).ShortExact := by
  dsimp only
  constructor
  · apply schemeDivisorTwistSequence_shortExact
    let b := π (genericPoint X)
    obtain ⟨x,hx⟩ := thickening_outside π p hp n b (genus b)
    exact ⟨_,hx⟩
  · intro b
    let q := schemeGeometricFibreMap π b
    have := properScheme_isNoetherian_overField q
    have : IsIntegral (schemeGeometricFibreAt π b) := GeometricallyIntegral.geometrically_isIntegral (f := π)
      (schemeGeometricPointAt B b) (pullback.fst _ _) (pullback.snd _ _) (.of_hasPullback _ _)
    exact schemeDivisorTwistSequence_pullback_shortExact _ _ _ _ _ (thickening_outside π p hp n b (genus b))

/-- The restriction sequence for the N-fold thickening of an existing section on a smooth
relative curve. All Cartier charts are constructed from the family and its section. -/
def schemeSmoothMarkedTwistSequence (π : X ⟶ B) [IsSeparated π] [SmoothOfRelativeDimension 1 π]
    (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (J : X.Modules) (hJ : schemeLineCharts J) (n : ℕ) : ShortComplex X.Modules :=
  schemeDivisorTwistSequence (p.ker ^ n) J
    (schemeEffectiveDivisorIdeal_pow_lineCharts _ (smoothMarkedSection_ideal_lineCharts π p hp) n) hJ

/-- On a proper smooth marked curve family with integral positive-genus geometric fibres,
the actual sequence from J to J(Np) and its restriction to Np is short exact over the
whole family and after pullback to each geometric fibre, for every multiplicity N. -/
theorem smoothMarkedTwistSequence_exact (π : X ⟶ B) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [GeometricallyIntegral π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (J : X.Modules)
    (hJ : schemeLineCharts J) (n : ℕ) (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b) :
    let S := schemeSmoothMarkedTwistSequence π p hp J hJ n
    S.ShortExact ∧ ∀ b : B, (S.map (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b)))).ShortExact :=
  schemeMarkedTwistSequence_exact_on_family_and_fibres π p hp J hJ (smoothMarkedSection_ideal_lineCharts π p hp) n genus

/-- The same sequence is short exact on the ordinary residue-field fibre at each base
point. An off-mark geometric point maps to an off-mark point of that ordinary fibre. -/
theorem smoothMarkedTwistSequence_residueFibre_shortExact (π : X ⟶ B) [IsProper π]
    [SmoothOfRelativeDimension 1 π] [GeometricallyIntegral π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (J : X.Modules) (hJ : schemeLineCharts J) (n : ℕ) (b : B) (hg : 0 < schemeGeometricFibreGenus π b) :
    ((schemeSmoothMarkedTwistSequence π p hp J hJ n).map (Scheme.Modules.pullback (π.fiberι b))).ShortExact := by
  have : IsProper (π.fiberToSpecResidueField b) := inferInstanceAs (IsProper (pullback.snd π (B.fromSpecResidueField b)))
  have := properScheme_isNoetherian_overField (π.fiberToSpecResidueField b)
  apply schemeDivisorTwistSequence_pullback_shortExact
  let t := schemeGeometricPointAt B b
  let i := pullback.fst π t
  obtain ⟨x,hx⟩ := thickening_outside π p hp n b hg
  have hxb : π (i x) = b := (congrArg (fun f : pullback π t ⟶ B => f x)
    (pullback.condition (f := π) (g := t))).trans (schemeGeometricPointAt_apply (B := B) b _)
  have hm : i x ∈ Set.range (π.fiberι b) := by rw [π.range_fiberι]; exact hxb
  obtain ⟨y,hy⟩ := hm
  exact ⟨y,hy ▸ hx⟩

end Normalizer
