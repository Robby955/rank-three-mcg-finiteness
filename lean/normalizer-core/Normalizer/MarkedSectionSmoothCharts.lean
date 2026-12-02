import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! Split smooth affine charts around a section of a family of curves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
variable {B X : Scheme.{u}} (π : X ⟶ B) (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)

include hp in
/-- The two ring maps on any pair of charts preserved by the section compose to the identity. -/
theorem schemeMarkedSection_chart_retraction (U : B.Opens) (V : X.Opens)
    (hV : V ≤ π ⁻¹ᵁ U) (hU : U ≤ p ⁻¹ᵁ V) :
    π.appLE U V hV ≫ p.appLE V U hU = 𝟙 _ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  have identity (f : B ⟶ B) (h : f = 𝟙 B) (e : U ≤ f ⁻¹ᵁ U) :
      f.appLE U U e = 𝟙 _ := by subst f; simp [Scheme.Hom.appLE]; exact B.presheaf.map_id _
  exact identity _ hp _

include hp in
/-- Around each point of a section, the base and total-space affine charts can be chosen
so that the section splits the standard smooth ring map on these very charts. -/
theorem schemeMarkedSection_exists_splitSmoothChart [SmoothOfRelativeDimension 1 π] (b : B) :
    ∃ (U : B.affineOpens) (V : X.affineOpens) (hV : V.1 ≤ π ⁻¹ᵁ U.1) (hU : U.1 ≤ p ⁻¹ᵁ V.1),
      b ∈ U.1 ∧ p ⁻¹ᵁ V.1 = U.1 ∧
      RingHom.IsStandardSmoothOfRelativeDimension 1 (π.appLE U.1 V.1 hV).hom ∧
      π.appLE U.1 V.1 hV ≫ p.appLE V.1 U.1 hU = 𝟙 _ := by
  have sec (z : B) : π (p z) = z := congrArg (fun f : B ⟶ B => f z) hp
  obtain ⟨U,hU,V,hV,hb,e,hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := π) (p b)
  have hbU : b ∈ U := sec b ▸ e hb
  obtain ⟨r,hr,hbr⟩ := hU.exists_basicOpen_le ⟨b,show b ∈ p ⁻¹ᵁ V from hb⟩ hbU
  let s := π.appLE U V e r
  have hsV : X.basicOpen s = V ⊓ π ⁻¹ᵁ (B.basicOpen r) := by
    simp [s, Scheme.Hom.appLE, ← Scheme.preimage_basicOpen]
  have hv : X.basicOpen s ≤ π ⁻¹ᵁ B.basicOpen r := hsV ▸ inf_le_right
  have hu : B.basicOpen r ≤ p ⁻¹ᵁ X.basicOpen s := by
    intro x hx
    rw [hsV]
    exact ⟨hr hx, show π (p x) ∈ B.basicOpen r from (sec x).symm ▸ hx⟩
  have hpre : p ⁻¹ᵁ X.basicOpen s = B.basicOpen r := by
    apply le_antisymm _ hu
    intro x hx
    exact sec x ▸ hv hx
  refine ⟨⟨_,hU.basicOpen r⟩,⟨_,hV.basicOpen s⟩,hv,hu,hbr,hpre,?_,?_⟩
  · let := hU.isLocalization_basicOpen r
    let := hV.isLocalization_basicOpen s
    rw [hU.appLE_eq_away_map π hV]
    exact (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves 1).away _ _ _ _ hs
  · exact schemeMarkedSection_chart_retraction π p hp _ _ hv hu

end Normalizer
