import Normalizer.NoetherianAffineVanishing
import Normalizer.SmoothCurveHigherConditional

/-! Higher structure-sheaf cohomology of an actual smooth proper curve. -/

noncomputable section
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

/-- On a smooth proper integral curve, actual structure-sheaf cohomology
vanishes in every degree at least two. Neither an affine cover nor any
local or global cohomology vanishing is supplied as a hypothesis. -/
theorem properSmoothCurve_higherCohomology_subsingleton
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∀ n : ℕ, 2 ≤ n → Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves X).obj
        (SheafOfModules.unit X.ringCatSheaf)) n) := by
  apply properSmoothCurve_higherCohomology_of_injective_flasque _ p hdim
  intro R hR I hI
  have := hR
  have := hI
  exact injectiveModule_tilde_isFlasque I

end Normalizer
