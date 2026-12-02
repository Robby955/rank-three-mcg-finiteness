import Normalizer.LineCokernelBaseChange
import Normalizer.MarkedSectionFibre
import Normalizer.GeometricH0Specialization

/-! Detecting a nonzero geometric fibre map at the marked point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X B : Scheme.{u}} [IsNoetherian X]

/-- If the marked point avoids the zero scheme of a line morphism, the actual
geometric fibre pullback of that morphism is nonzero. -/
theorem schemeMarkedFibre_lineMorphism_ne_zero (π : X ⟶ B) [IsProper π]
    (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) {A L : X.Modules} (f : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) (b : B)
    (outside : p b ∉ (schemeLineMorphismZeroIdeal f hA hL).support) :
    (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b))).map f ≠ 0 := by
  let t := schemeGeometricPointAt B b
  let i := pullback.fst π t
  let σ := schemeMarkedSectionBaseChange π p hp t
  let y := σ default
  have hy : i y = p b := by
    change (σ ≫ i) default = p b
    rw [show σ ≫ i = t ≫ p from pullback.lift_fst ..]
    change p (t default) = p b
    rw [show t default = b from schemeGeometricPointAt_apply b _]
  have := properScheme_isNoetherian_overField (schemeGeometricFibreMap π b)
  intro hz
  let D := schemeLineMorphismZeroIdeal f hA hL
  have eqn := schemeLineMorphismZeroIdeal_comap i f hA hL
  rw [hz, schemeLineMorphismZeroIdeal_zero] at eqn
  apply outside
  rw [← hy]
  change y ∈ D.support.preimage i.continuous
  rw [← Scheme.IdealSheafData.support_comap, show D.comap i = ⊥ from eqn,
    Scheme.IdealSheafData.support_bot]
  trivial

end Normalizer
