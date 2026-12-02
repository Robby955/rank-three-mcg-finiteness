import Normalizer.MarkedSectionSmoothCharts
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Ideal.GoingUp

/-! A section of a universally closed family with integral total space
recovers all regular functions above an affine base open. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

private theorem bijective_of_integral_retraction {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial R] [IsDomain S] (f : R →+* S) (g : S →+* R)
    (integral : f.IsIntegral) (hg : Function.LeftInverse g f) : Function.Bijective f := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨integral⟩
  have inj : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).mpr <|
    Ideal.eq_bot_of_comap_eq_bot (R := R) (eq_bot_iff.mpr (fun x hx => by
      change g (f x) = 0 at hx
      exact (hg x).symm.trans hx))
  exact ⟨hg.injective,fun s => ⟨g s,inj (hg _)⟩⟩

/-- Over any nonempty affine open in the base, pullback induces an isomorphism
on functions. The section retracts the integral map of rings, and the ring
upstairs is a domain. -/
theorem markedProperFamily_affine_functions_bijective {B X : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ B) [UniversallyClosed π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (U : B.affineOpens) [Nonempty U.1] : Function.Bijective (π.app U.1) := by
  let : IsAffine U.1.toScheme := U.2
  have hu : U.1 ≤ p ⁻¹ᵁ (π ⁻¹ᵁ U.1) := by
    intro b hb
    change (p ≫ π) b ∈ U.1
    rwa [hp]
  obtain ⟨b⟩ := ‹Nonempty U.1›
  let : Nonempty (π ⁻¹ᵁ U.1) := ⟨⟨p b.val,hu b.property⟩⟩
  have h := isIntegral_appTop_of_universallyClosed (π ∣_ U.1)
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.isIntegral_respectsIso.cancel_right_isIso] at h
  change (π.app (U.1.ι ''ᵁ ⊤)).hom.IsIntegral at h
  rw [Scheme.Opens.ι_image_top] at h
  have sec := schemeMarkedSection_chart_retraction π p hp U.1 (π ⁻¹ᵁ U.1) le_rfl hu
  apply bijective_of_integral_retraction (π.app U.1).hom (p.appLE _ _ hu).hom h
  intro x
  have eqn := congrArg (fun g : Γ(B,U.1) ⟶ Γ(B,U.1) => g x) sec
  simpa [Scheme.Hom.appLE] using eqn

end Normalizer
