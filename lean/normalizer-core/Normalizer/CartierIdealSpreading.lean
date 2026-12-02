import Normalizer.MarkedDivisorSections
import Mathlib.RingTheory.Localization.Ideal

/-! Spreading a nonzero principal stalk ideal to a Cartier equation. -/

noncomputable section
namespace Normalizer
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u

/-- If a finitely generated ideal has a nonzero generator at a prime,
one element of that ideal generates after inverting a single denominator
outside the prime. -/
theorem ideal_exists_principal_neighborhood {R T : Type u} [CommRing R] [CommRing T]
    [Algebra R T] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime T p]
    (I : Ideal R) (fg : I.FG) (hn : I.map (algebraMap R T) ≠ ⊥)
    (principal : (I.map (algebraMap R T)).IsPrincipal) :
    ∃ (a : I) (δ : p.primeCompl), algebraMap R T a ≠ 0 ∧
      ∀ (B : Type u) [CommRing B] (ρ : R →+* B), IsUnit (ρ δ) → I.map ρ = Ideal.span {ρ a} := by
  classical
  obtain ⟨d,hd⟩ := principal.principal
  change I.map (algebraMap R T) = Ideal.span {d} at hd
  obtain ⟨⟨a,t⟩,ht⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl T).mp
    (hd ▸ Ideal.mem_span_singleton_self d : d ∈ I.map (algebraMap R T))
  have he : I.map (algebraMap R T) = Ideal.span {algebraMap R T a} := by
    rw [← ht, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units T t), hd]
  have ha : algebraMap R T a ≠ 0 := fun h => hn (by rw [he, h, Ideal.span_singleton_zero])
  obtain ⟨G,hG⟩ := fg
  change Ideal.span (G : Set R) = I at hG
  have div (i : G) : ∃ s ∈ p.primeCompl, s * i.val ∈ Ideal.span {a.val} := by
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl T _ _).mp
    rw [Ideal.map_span, Set.image_singleton, ← he]
    exact Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span i.property)
  choose s hs hdiv using div
  let δ : R := ∏ i : G, s i
  have hδ : δ ∈ p.primeCompl := Submonoid.prod_mem _ fun i _ => hs i
  refine ⟨a,⟨δ,hδ⟩,ha,fun B _ ρ hu => le_antisymm ?_ ?_⟩
  · conv_lhs => rw [← hG, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    let i : G := ⟨v,hv⟩
    have dvd : s i ∣ δ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    have unit : IsUnit (ρ (s i)) := isUnit_of_dvd_unit (map_dvd ρ dvd) hu
    apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
    rw [← map_mul]
    have hm := Ideal.mem_map_of_mem ρ (hdiv i)
    rwa [Ideal.map_span, Set.image_singleton] at hm
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem ρ a.property)

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (D : X.IdealSheafData)

/-- A nonzero principal localization of the affine ideal gives a line frame
of the divisor ideal on an actual neighborhood of the point. -/
theorem schemeDivisorIdealHasFrameAt_of_principalStalk (x : X) (V : X.affineOpens) (hx : x ∈ V.1)
    (hn : (D.ideal V).map (X.presheaf.germ V.1 x hx).hom ≠ ⊥)
    (hp : ((D.ideal V).map (X.presheaf.germ V.1 x hx).hom).IsPrincipal) :
    schemeDivisorIdealHasFrameAt D x := by
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  let p := (V.2.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := V.2.isLocalization_stalk ⟨x,hx⟩
  have := IsLocallyNoetherian.component_noetherian V
  obtain ⟨a,δ,ha,hgen⟩ := ideal_exists_principal_neighborhood p (D.ideal V)
    (IsNoetherian.noetherian _) hn hp
  let W := X.affineBasicOpen (U := V) δ.val
  have hWV : W ≤ V := X.affineBasicOpen_le _
  let res := (X.presheaf.map (homOfLE (show W.1 ≤ V.1 from hWV)).op).hom
  have hxW : x ∈ W.1 := (X.mem_basicOpen δ.val x hx).mpr (IsLocalization.map_units (X.presheaf.stalk x) δ)
  have hg : res a ≠ 0 := by
    intro h
    apply ha
    change X.presheaf.germ V.1 x hx a.val = 0
    rw [← X.presheaf.germ_res_apply (homOfLE (show W.1 ≤ V.1 from hWV)) x hxW a.val]
    exact (congrArg (X.presheaf.germ W.1 x hxW) h).trans (map_zero _)
  apply schemeDivisorIdealHasFrameAt_of_affineEquation D x W hxW (res a) hg
  rw [← D.map_ideal hWV]
  exact hgen _ res (X.toRingedSpace.isUnit_res_basicOpen δ.val)

/-- A divisor whose localized affine ideal is principal and nonzero everywhere
has an invertible ideal sheaf. -/
theorem schemeDivisorIdeal_lineCharts_of_locally_principal
    (h : ∀ x : X, ∃ (V : X.affineOpens) (hx : x ∈ V.1),
      (D.ideal V).map (X.presheaf.germ V.1 x hx).hom ≠ ⊥ ∧
        ((D.ideal V).map (X.presheaf.germ V.1 x hx).hom).IsPrincipal) :
    schemeLineCharts (schemeEffectiveDivisorIdeal D) := by
  intro x
  obtain ⟨V,hx,hn,hp⟩ := h x
  exact schemeDivisorIdealHasFrameAt_of_principalStalk D x V hx hn hp

end Normalizer
