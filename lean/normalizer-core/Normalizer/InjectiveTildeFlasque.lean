import Normalizer.AffineSectionFractions
import Normalizer.InjectiveFinitePatching
import Mathlib.Algebra.Category.ModuleCat.Injective

/-! The actual associated sheaf of an injective module over a Noetherian
ring is flasque. Arbitrary-open sections are reduced to finite compatible
fractions, whose patching is proved from module injectivity. -/

noncomputable section
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u
variable {R : CommRingCat.{u}} [IsNoetherianRing R]

/-- An actual injective module over a Noetherian ring has a flasque actual
associated abelian sheaf. No local or global acyclicity, supplied section
extension, or finite-fraction patching premise is assumed. -/
theorem injectiveModule_tilde_isFlasque (I : ModuleCat.{u} R) [Injective I] :
    ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde I)).IsFlasque := by
  have : Module.Injective R I := Module.injective_module_of_injective_object R I
  apply tilde_isFlasque_of_fraction_patching I
  intro ι hι f n m hc
  exact injective_finite_fraction_patching f n m hc

end Normalizer
