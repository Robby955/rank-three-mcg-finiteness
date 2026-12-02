import Normalizer.LineSectionMatrixFactorization
import Normalizer.SheafBracketDiagrams

/-! The actual bracket block has a constant-matrix factorization when its
source and target are trivial and the dual-section space has dimension one.
This removes the factorization premise from the preceding bracket theorem. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (E : X.Modules) (I : E.Submodule)
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m x : E.val.obj V),
    E.val.map f (action V m x) = action W (E.val.map f m) (E.val.map f x))
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (ring_comm : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V → action V m x = 0)
  {W₀ W : X.Modules} (j : W ⟶ ambientQuotientSheaf E I) [Mono j] (j₀ : W₀ ⟶ W)
  (hzero : ((j₀ ≫ j) ≫
      ambientQuotientBracketMap E I action action_res skew ring_comm habelian) ≫
        moduleHomPost I.toSheafOfModules ring_comm (cokernel.π j) = 0)
  {ι κ : Type u} [Fintype ι] [Fintype κ]
  (e₀ : schemeTrivialBundle X ι ≅ W₀) (e : schemeTrivialBundle X κ ≅ W)
  (s : Γ(schemeDualSheaf I.toSheafOfModules, ⊤)) (hs : s ≠ 0)
  (hdim : letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf I.toSheafOfModules)
    Module.finrank k Γ(schemeDualSheaf I.toSheafOfModules, ⊤) = 1)

local notation "B₀" => schemeBracketBlock E I action action_res skew ring_comm habelian j j₀ hzero
local notation "P" => schemePullbackExtension (ambientSubsheafExtension E I) j

/-- The base-field matrix extracted from the actual bracket block and the
actual source/target trivializations. -/
def schemeBracketCoefficientMatrix : κ → ι → k :=
  schemeTrivializedHomCoefficientMatrix p I.toSheafOfModules ring_comm s hs hdim e₀ e B₀

/-- The constant-matrix morphism between the specified actual bundles. -/
def schemeBracketConstantMap : W₀ ⟶ W :=
  schemeTrivializedConstantMatrix p e₀ e
    (schemeBracketCoefficientMatrix p E I action action_res skew ring_comm habelian
      j j₀ hzero e₀ e s hs hdim)

/-- The actual bracket block factors through its derived constant matrix
and the selected dual section; no factorization hypothesis is supplied. -/
theorem schemeBracketConstantMap_factorization [DecidableEq ι] :
    B₀ = schemeBracketConstantMap p E I action action_res skew ring_comm habelian
      j j₀ hzero e₀ e s hs hdim ≫
        moduleHomSectionMultiplier I.toSheafOfModules ring_comm
          (schemeDualSectionPairing I.toSheafOfModules s) W :=
  schemeTrivializedHom_factorization p I.toSheafOfModules ring_comm s hs hdim e₀ e B₀

variable {α : Type u} (U : α → X.Opens) (hcover : iSup U = ⊤)
  (triv : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅
    I.toSheafOfModules.over (U a))

include U hcover triv in
/-- The constructed constant matrix satisfies the actual cohomology
annihilation identity. Trivializations and the one-dimensional section
space replace the earlier sheaf-level factorization premise. -/
theorem schemeBracketConstantMap_annihilated [DecidableEq ι] :
    letI := schemeModuleCohomologyModule p W₀ 0
    letI := schemeModuleCohomologyModule p W 0
    letI := schemeModuleCohomologyModule p I.toSheafOfModules 1
    letI := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
    (schemeModuleCohomologyMap p (schemeDualSectionPairing I.toSheafOfModules s) 1).comp
      ((schemeModuleShortExactCohomologyδLinear p P
        (schemePullbackExtension_shortExact (ambientSubsheafExtension E I)
          (ambientSubsheafExtension_shortExact E I) j)).comp
        (schemeModuleCohomologyMap p
          (schemeBracketConstantMap p E I action action_res skew ring_comm habelian
            j j₀ hzero e₀ e s hs hdim) 0)) = 0 :=
  schemeBracketBlock_annihilated E I action action_res skew ring_comm habelian
    j j₀ hzero U hcover triv p s
    (schemeBracketConstantMap p E I action action_res skew ring_comm habelian
      j j₀ hzero e₀ e s hs hdim)
    (schemeBracketConstantMap_factorization p E I action action_res skew ring_comm habelian
      j j₀ hzero e₀ e s hs hdim)

end Normalizer
