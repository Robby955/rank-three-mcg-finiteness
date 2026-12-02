import Normalizer.AmbientBracketLift
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Transport of an actual line-kernel extension through canonical biduality.
The middle and quotient sheaves are unchanged. A dual-section pairing becomes
the actual dual-evaluation map used by the scalar divisor cohomology results. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits

universe u
variable {X : Scheme.{u}} (M : X.Modules) {ι : Type u}
  (U : ι → X.Opens) (hcover : iSup U = ⊤)
  (triv : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ M.over (U a))
  {P W : X.Modules} (i : M ⟶ P) (q : P ⟶ W) (hiq : i ≫ q = 0)

/-- Replace only the line kernel by its canonical bidual. -/
def schemeBidualExtension : ShortComplex X.Modules :=
  ShortComplex.mk ((schemeLineBidualIso M U hcover triv).inv ≫ i) q
    (by rw [Category.assoc, hiq, comp_zero])

/-- The transported extension is canonically isomorphic to the original one,
by inverse biduality on the kernel and identity on the other two objects. -/
def schemeBidualExtensionIso :
    schemeBidualExtension M U hcover triv i q hiq ≅ ShortComplex.mk i q hiq :=
  ShortComplex.isoMk (schemeLineBidualIso M U hcover triv).symm
    (Iso.refl P) (Iso.refl W)
    (by simp [schemeBidualExtension]) (by simp [schemeBidualExtension])

/-- Transport through canonical biduality preserves the given short exactness. -/
theorem schemeBidualExtension_shortExact
    (hS : (ShortComplex.mk i q hiq).ShortExact) :
    (schemeBidualExtension M U hcover triv i q hiq).ShortExact :=
  ShortComplex.shortExact_of_iso
    (schemeBidualExtensionIso M U hcover triv i q hiq).symm hS

variable {B Z : X.Modules} (j : SheafOfModules.unit X.ringCatSheaf ⟶ B)
  (r : B ⟶ Z) (hjr : j ≫ r = 0)
  (ψ : ShortComplex.mk i q hiq ⟶ ShortComplex.mk j r hjr)

/-- Transport an existing diagram without changing its middle or right map. -/
def schemeBidualExtensionHom :
    schemeBidualExtension M U hcover triv i q hiq ⟶ ShortComplex.mk j r hjr :=
  (schemeBidualExtensionIso M U hcover triv i q hiq).hom ≫ ψ

/-- On the line kernel, transport composes with inverse canonical biduality. -/
theorem schemeBidualExtensionHom_left_eq :
    (schemeBidualExtensionHom M U hcover triv i q hiq j r hjr ψ).τ₁ =
      (schemeLineBidualIso M U hcover triv).inv ≫ ψ.τ₁ := rfl

/-- The transported middle map is the original middle map. -/
theorem schemeBidualExtensionHom_middle :
    (schemeBidualExtensionHom M U hcover triv i q hiq j r hjr ψ).τ₂ = ψ.τ₂ := by
  change 𝟙 P ≫ ψ.τ₂ = ψ.τ₂
  exact Category.id_comp _

/-- The transported right map is the original right map. -/
theorem schemeBidualExtensionHom_right :
    (schemeBidualExtensionHom M U hcover triv i q hiq j r hjr ψ).τ₃ = ψ.τ₃ := by
  change 𝟙 W ≫ ψ.τ₃ = ψ.τ₃
  exact Category.id_comp _

/-- The canonical pairing with the selected dual section becomes exactly its
dual evaluation, with no replacement section or noncanonical line isomorphism. -/
theorem schemeBidualExtensionHom_left
    (s : Γ(schemeDualSheaf M, ⊤)) (hψ : ψ.τ₁ = schemeDualSectionPairing M s) :
    (schemeBidualExtensionHom M U hcover triv i q hiq j r hjr ψ).τ₁ =
      schemeSectionDualEvaluation (schemeDualSheaf M) s := by
  rw [schemeBidualExtensionHom_left_eq, hψ]
  change (schemeLineBidualIso M U hcover triv).inv ≫
    ((schemeLineBidualIso M U hcover triv).hom ≫
      schemeSectionDualEvaluation (schemeDualSheaf M) s) = _
  exact (schemeLineBidualIso M U hcover triv).inv_hom_id_assoc _

end Normalizer
