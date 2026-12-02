import Normalizer.MarkedSectionFibre
import Normalizer.MarkedDivisorSections
import Normalizer.GenericFibreStalk
import Normalizer.CartierIdealSpreading
import Normalizer.MarkedTwistFibreExact
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.RingTheory.Ideal.UFD

/-! Cartier equations for the ideal of a marked section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X B : Scheme.{u}}

private theorem marked_closed (π : X ⟶ B) [IsSeparated π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) :
    IsClosedImmersion p := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  exact IsClosedImmersion.of_comp p π

/-- The ideal of a closed immersion from a field is the reduced ideal of its unique image point. -/
theorem schemeFieldPoint_ker_eq_markedPointIdeal {k : Type u} [Field k]
    (s : Spec (.of k) ⟶ X) [IsClosedImmersion s] (t : Spec (.of k)) :
    ∃ ht : IsClosed ({s t} : Set X), s.ker = schemeMarkedPointIdeal (s t) ht := by
  have hr : Set.range s = {s t} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact congrArg s (Subsingleton.elim z t)
    · rintro rfl
      exact Set.mem_range_self t
  have hc := s.isClosedEmbedding.isClosed_range
  rw [hr] at hc
  refine ⟨hc,?_⟩
  have h := Scheme.IdealSheafData.map_vanishingIdeal s ⊤
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  refine h.trans (congrArg Scheme.IdealSheafData.vanishingIdeal ?_)
  ext y
  change y ∈ closure (s '' Set.univ) ↔ _
  rw [Set.image_univ, hr, hc.closure_eq]
  rfl

/-- On each positive-genus smooth geometric curve, all powers of the actual
pulled-back marking ideal are invertible, including along the marked point. -/
theorem schemeGeometricFibre_markedIdeal_lineCharts (π : X ⟶ B) [IsProper π] [Smooth π]
    [GeometricallyIntegral π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (b : B)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (genus : 0 < schemeGeometricFibreGenus π b) (N : ℕ) :
    schemeLineCharts (schemeEffectiveDivisorIdeal ((p.ker ^ N).comap
      (pullback.fst π (schemeGeometricPointAt B b)))) := by
  let K := AlgebraicClosure (B.residueField b)
  let f := schemeGeometricPointAt B b
  let q := schemeGeometricFibreMap π b
  let s := schemeMarkedSectionBaseChange π p hp f
  have hs : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion s := marked_closed q s hs
  have : IsIntegral (schemeGeometricFibreAt π b) := GeometricallyIntegral.geometrically_isIntegral (f := π) f
    (pullback.fst _ _) (pullback.snd _ _) (.of_hasPullback _ _)
  let t := IsLocalRing.closedPoint K
  obtain ⟨hc,he⟩ := schemeFieldPoint_ker_eq_markedPointIdeal s t
  obtain ⟨y,hy⟩ := schemeGeometricFibre_exists_outside_markedSection π p hp b genus
  have : Nontrivial (schemeGeometricFibreAt π b) := ⟨⟨y,s t,fun h =>
    hy ((schemeMarkedSectionBaseChange_range π p hp f).le ⟨t,h.symm⟩)⟩⟩
  rw [schemeMarkedSectionBaseChange_ker_pow π p hp f N, show (schemeMarkedSectionBaseChange π p hp f).ker = _ from he]
  simpa [schemeMarkedDivisorIdeal] using
    properSmoothCurve_markedDivisorIdeal_lineCharts q dimC (s t) hc N (s t) hc 0

/-- On an affine meeting an integral closed subscheme, its kernel is the
prime corresponding to the image of its generic point. -/
theorem schemeIntegralClosedImmersion_ker_affine {Y : Scheme.{u}} [IsIntegral Y] (s : Y ⟶ X)
    [IsClosedImmersion s] (W : X.affineOpens) (hη : s (genericPoint Y) ∈ W.1) :
    s.ker.ideal W = (W.2.primeIdealOf ⟨s (genericPoint Y),hη⟩).asIdeal := by
  let η := genericPoint Y
  rw [Scheme.Hom.ker_apply, W.2.primeIdealOf_eq_map_closedPoint]
  change RingHom.ker (s.app W.1).hom =
    (IsLocalRing.maximalIdeal _).comap (X.presheaf.germ W.1 (s η) hη).hom
  have ker : RingHom.ker (s.stalkMap η).hom = IsLocalRing.maximalIdeal _ :=
    @IsLocalRing.ker_eq_maximalIdeal _ _ _ _ (inferInstance : Field Y.functionField).toDivisionRing
      (s.stalkMap η).hom (s.stalkMap_surjective η)
  ext a
  rw [← ker, RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker,
    Scheme.Hom.germ_stalkMap_apply]
  exact ((map_eq_zero_iff _ (germ_injective_of_isIntegral Y η hη))).symm

private theorem idealGerm_eq_top_outside (D : X.IdealSheafData) (x : X)
    (hx : x ∉ D.support) (W : X.affineOpens) (hxW : x ∈ W.1) :
    (D.ideal W).map (X.presheaf.germ W.1 x hxW).hom = ⊤ := by
  have hn := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := D) (U := W) hxW).not.mp hx
  rw [X.mem_zeroLocus_iff] at hn
  push Not at hn
  obtain ⟨a,ha,hu⟩ := hn
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) ((X.mem_basicOpen a x hxW).mp hu)

/-- The closure of the generic mark has nonzero principal ideal in every factorial
stalk when the generic curve has dimension at most one and the mark misses a point. -/
theorem schemeMarkedSection_stalkIdeal_principal [IsIntegral B] [IsIntegral X]
    (π : X ⟶ B) [IsProper π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (dimC : topologicalKrullDim (π.fiber (genericPoint B)) ≤ 1)
    (genus : 0 < schemeGeometricFibreGenus π (genericPoint B))
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (x : X) : ∃ (W : X.affineOpens) (hx : x ∈ W.1),
      let g := (X.presheaf.germ W.1 x hx).hom
      (p.ker.ideal W).map g ≠ ⊥ ∧ ((p.ker.ideal W).map g).IsPrincipal := by
  classical
  let η := genericPoint B
  have : IsClosedImmersion p := marked_closed π p hp
  have hr : (p.ker.support : Set X) = Set.range p := p.support_ker.trans p.isClosedEmbedding.isClosed_range.closure_eq
  have hgeneric : genericPoint X ∉ p.ker.support := by
    obtain ⟨y,hy⟩ := schemeGeometricFibre_exists_outside_markedSection π p hp η genus
    intro h
    exact hy (hr ▸ (genericPoint_specializes _).mem_closed p.ker.support.isClosed h)
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (X := X) (show x ∈ (⊤ : X.Opens) from trivial)
  let W : X.affineOpens := ⟨U,hU⟩
  refine ⟨W,hxU,?_⟩
  let g := (X.presheaf.germ W.1 x hxU).hom
  let I := p.ker.ideal W
  change I.map g ≠ ⊥ ∧ (I.map g).IsPrincipal
  have hηU : genericPoint X ∈ W.1 := (genericPoint_specializes x).mem_open U.isOpen hxU
  have hI : I ≠ ⊥ := by
    have ht := idealGerm_eq_top_outside p.ker _ hgeneric W hηU
    intro hb
    change I.map _ = ⊤ at ht
    rw [hb, Ideal.map_bot] at ht
    exact bot_ne_top ht
  have hn : I.map g ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral X x hxU)).not.mpr hI
  refine ⟨hn,?_⟩
  by_cases hx : x ∈ Set.range p
  · obtain ⟨b,rfl⟩ := hx
    have hsp : p η ⤳ p b := (genericPoint_specializes b).map p.continuous
    have hη : p η ∈ W.1 := hsp.mem_open U.isOpen hxU
    let P := (hU.primeIdealOf ⟨p η,hη⟩).asIdeal
    let Q := (hU.primeIdealOf ⟨p b,hxU⟩).asIdeal
    have he : I = P := schemeIntegralClosedImmersion_ker_affine p W hη
    have hle : P ≤ Q := by
      apply (PrimeSpectrum.le_iff_specializes (hU.primeIdealOf ⟨p η,hη⟩) (hU.primeIdealOf ⟨p b,hxU⟩)).mpr
      apply hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
      simpa only [hU.fromSpec_primeIdealOf] using hsp
    have hheight : P.height ≤ 1 := by
      let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨p η,hη⟩ : U)
      have : IsLocalization.AtPrime (X.presheaf.stalk (p η)) P := hU.isLocalization_stalk _
      have edim := IsLocalization.AtPrime.ringKrullDim_eq_height P (X.presheaf.stalk (p η))
      have hsec : π (p η) = η := by rw [← Scheme.Hom.comp_apply,hp]; rfl
      have hd := schemeGenericFibre_stalk_dim_le_one π dimC _ hsec
      rw [edim] at hd
      exact_mod_cast hd
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨p b,hxU⟩ : U)
    have : IsLocalization.AtPrime (X.presheaf.stalk (p b)) Q := hU.isLocalization_stalk _
    have hd : Disjoint (Q.primeCompl : Set Γ(X,U)) (P : Set Γ(X,U)) :=
      Set.disjoint_left.mpr fun _ ha hb => ha (hle hb)
    have : (P.map g).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P inferInstance hd
    have hm : (P.map g).height = P.height := IsLocalization.height_map_of_disjoint Q.primeCompl P hd
    have : UniqueFactorizationMonoid (X.presheaf.stalk (p b)) := factorial _
    rw [he] at hn ⊢
    apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    exact le_antisymm (hm.le.trans hheight) (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn))
  · have h : x ∉ p.ker.support := fun h => hx (hr ▸ h)
    rw [show I.map g = ⊤ from idealGerm_eq_top_outside p.ker x h W hxU]
    infer_instance

private theorem curveDim_of_specializing_surjective {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (hs : Function.Surjective f) (hl : SpecializingMap f) (hdim : topologicalKrullDim Y ≤ 1) :
    topologicalKrullDim Z ≤ 1 := by
  change Order.krullDim (IrreducibleCloseds Y) ≤ 1 at hdim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))] at hdim
  change Order.krullDim (IrreducibleCloseds Z) ≤ 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z))]
  apply Order.krullDim_le_one_iff.mpr
  intro z
  by_contra! h
  obtain ⟨a,ha⟩ := not_isMin_iff.mp h.1
  obtain ⟨c,hc⟩ := not_isMax_iff.mp h.2
  obtain ⟨w,hw⟩ := hs c
  obtain ⟨v,hv,hvz⟩ := hl (a := w) (b := z) (hw ▸ Scheme.le_iff_specializes.mp hc.le)
  obtain ⟨u,hu,hua⟩ := hl (a := v) (b := a) (hvz ▸ Scheme.le_iff_specializes.mp ha.le)
  have mon : Monotone f := fun _ _ h => Scheme.le_iff_specializes.mpr
    ((Scheme.le_iff_specializes.mp h).map f.continuous)
  have hu' : u < v := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hu) fun h =>
    ha.not_ge (by simpa only [hua,hvz] using mon h)
  have hv' : v < w := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hv) fun h =>
    hc.not_ge (by simpa only [hvz,hw] using mon h)
  exact (Order.krullDim_le_one_iff.mp hdim v).elim (fun h => hu'.not_ge (h hu'.le))
    (fun h => hv'.not_ge (h hv'.le))

/-- The dimension-one bound on a geometric fibre also bounds its ordinary
residue-field fibre. Integral field extension gives a surjective closed projection. -/
theorem schemeFibre_dim_le_one_of_geometric (π : X ⟶ B) (b : B)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1) :
    topologicalKrullDim (π.fiber b) ≤ 1 := by
  let κ := B.residueField b
  let K := AlgebraicClosure κ
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap κ K))
  let f := B.fromSpecResidueField b
  have : IsIntegralHom ρ := IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := κ) (A := K))
  have : Surjective ρ := ⟨Function.surjective_to_subsingleton _⟩
  let e := pullbackLeftPullbackSndIso π f ρ
  let g := e.inv ≫ pullback.fst (pullback.snd π f) ρ
  exact curveDim_of_specializing_surjective g g.surjective g.isClosedMap.specializingMap dimC

/-- A marking in a locally factorial integral total space is Cartier. The only
fibre conditions needed are the curve dimension bound and positive genus at
the geometric generic point. -/
theorem schemeMarkedSectionIdeal_lineCharts [IsIntegral B] [IsIntegral X] [IsLocallyNoetherian X]
    (π : X ⟶ B) [IsProper π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π (genericPoint B)) ≤ 1)
    (genus : 0 < schemeGeometricFibreGenus π (genericPoint B))
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    schemeLineCharts (schemeEffectiveDivisorIdeal p.ker) :=
  schemeDivisorIdeal_lineCharts_of_locally_principal p.ker
    (schemeMarkedSection_stalkIdeal_principal π p hp (schemeFibre_dim_le_one_of_geometric π _ dimC) genus factorial)

/-- In the locally factorial total space of the relative Hodge-line construction,
the marked twist sequence is exact on the family and on every geometric fibre.
The generic fibre dimension bound and the original marking supply the Cartier ideal. -/
theorem schemeMarkedTwistSequence_exact_of_factorial [IsIntegral B] [IsIntegral X] [IsNoetherian X]
    (π : X ⟶ B) [IsProper π] [GeometricallyIntegral π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (J : X.Modules) (hJ : schemeLineCharts J) (N : ℕ)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π (genericPoint B)) ≤ 1)
    (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b)
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    let hI := schemeMarkedSectionIdeal_lineCharts π p hp dimC (genus _) factorial
    let S := schemeDivisorTwistSequence (p.ker ^ N) J (schemeEffectiveDivisorIdeal_pow_lineCharts _ hI N) hJ
    S.ShortExact ∧ ∀ b : B, (S.map (Scheme.Modules.pullback
      (pullback.fst π (schemeGeometricPointAt B b)))).ShortExact :=
  schemeMarkedTwistSequence_exact_on_family_and_fibres π p hp J hJ
    (schemeMarkedSectionIdeal_lineCharts π p hp dimC (genus _) factorial) N genus

end Normalizer
