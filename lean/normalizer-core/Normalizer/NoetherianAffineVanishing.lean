import Normalizer.AffineHigherVanishing
import Normalizer.InjectiveTildeFlasque

/-! Actual positive cohomology vanishing on Noetherian affine schemes. -/

noncomputable section
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

/-- Every associated module sheaf on a Noetherian affine scheme has zero
actual cohomology in all positive degrees. -/
theorem tilde_positiveCohomology_subsingleton
    {R : CommRingCat.{u}} [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde M)) (n + 1)) := by
  apply tilde_positiveCohomology_of_injective_flasque _ M n
  intro I hI
  have := hI
  exact injectiveModule_tilde_isFlasque I

/-- The actual quasicoherent version on a Noetherian spectrum. -/
theorem quasicoherent_Spec_positiveCohomology_subsingleton
    {R : CommRingCat.{u}} [IsNoetherianRing R]
    (F : (Spec R).Modules) [F.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves (Spec R)).obj F)
      (n + 1)) := by
  apply quasicoherent_Spec_positiveCohomology_of_injective_flasque _ F n
  intro I hI
  have := hI
  exact injectiveModule_tilde_isFlasque I

/-- Every quasicoherent module sheaf on an actual Noetherian affine scheme
has zero actual positive cohomology. -/
theorem quasicoherent_affine_positiveCohomology_subsingleton
    {X : Scheme.{u}} [IsAffine X] [IsNoetherian X]
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) (n + 1)) := by
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  apply quasicoherent_affine_positiveCohomology_of_injective_flasque _ F n
  intro I hI
  have := hI
  exact injectiveModule_tilde_isFlasque I

/-- The same result for actual ambient-open cohomology on an affine open
of a Noetherian scheme. -/
theorem quasicoherent_affineOpen_positiveCohomology_subsingleton
    {X : Scheme.{u}} [IsNoetherian X] (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Subsingleton (((schemeModulesToAbelianSheaves X).obj F).H' (n + 1) U) := by
  have : IsAffine U.toScheme := hU
  have : IsNoetherianRing Γ(U.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.toScheme⟩
  apply quasicoherent_affineOpen_positiveCohomology_of_injective_flasque U hU _ F n
  intro I hI
  have := hI
  exact injectiveModule_tilde_isFlasque I

end Normalizer
