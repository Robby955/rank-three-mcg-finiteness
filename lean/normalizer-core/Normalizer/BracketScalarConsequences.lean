import Normalizer.BracketConstantMatrix
import Normalizer.CanonicalBidualExtension
import Normalizer.ConstantMatrixH0

/-! Scalar length-one/two consequences for the constructed bracket matrix.
The line kernel is compared through canonical biduality, with its actual
section zero scheme and explicit geometric length hypothesis. -/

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

variable {α : Type u} [Finite α] (U : α → X.Opens)
  [∀ a, QuasiCompact (U a).ι] (hcover : iSup U = ⊤)
  (triv : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅
    I.toSheafOfModules.over (U a))
  [IsIntegral X] [IsProper p] [IsAlgClosed k] [Subsingleton Γ(E, ⊤)]

local notation "M" => I.toSheafOfModules
local notation "L" => schemeDualSheaf M
local notation "S" => ambientSubsheafExtension E I
local notation "P" => schemePullbackExtension S j
local notation "P₀" => schemePullbackExtension S (j₀ ≫ j)
local notation "Pᵛ" => schemeBidualExtension M U hcover triv (ShortComplex.f P) (ShortComplex.g P) (ShortComplex.zero P)
local notation "T" => schemeBracketTargetExtension E I ring_comm j
local notation "φ" => schemeBracketUnitExtensionHom E I action action_res skew ring_comm
  habelian j j₀ hzero U hcover triv
local notation "ψ₀" => schemeSectionExtensionHom E I ring_comm j U hcover triv
  (schemeDualSectionPairing M s)
local notation "ψ" => schemeBidualExtensionHom M U hcover triv (ShortComplex.f P) (ShortComplex.g P) (ShortComplex.zero P)
  (ShortComplex.f T) (ShortComplex.g T) (ShortComplex.zero T) ψ₀
local notation "A" => schemeBracketConstantMap p E I action action_res skew ring_comm
  habelian j j₀ hzero e₀ e s hs hdim
local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (schemeDualLineFrameIso M (triv a))) hcover
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (schemeDualLineFrameIso M (triv a))) hcover

variable [hD : Nonempty (schemeSectionZeroScheme
  (schemeSectionDualEvaluation (schemeDualSheaf I.toSheafOfModules) s)
  U (fun a => schemeDualLineFrameIso (schemeDualSheaf I.toSheafOfModules)
    (schemeDualLineFrameIso I.toSheafOfModules (triv a))) hcover)]
  (hdimX : topologicalKrullDim X ≤ 1)

include hdimX hD in
/-- For the actual derived bracket matrix, a length-one zero scheme forces
its map on H⁰ to vanish. Canonical biduality supplies the scalar object
comparison; no factorization or replacement extension is assumed. -/
theorem schemeBracketConstantMap_H0_zero_of_length_one [DecidableEq ι]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 1) :
    letI := schemeModuleCohomologyModule p W₀ 0
    letI := schemeModuleCohomologyModule p W 0
    schemeModuleCohomologyMap p A 0 = 0 := by
  let : Subsingleton Γ((S).X₂, ⊤) := inferInstanceAs (Subsingleton Γ(E, ⊤))
  let : Subsingleton Γ((Pᵛ).X₂, ⊤) :=
    schemePullbackExtension_sections_subsingleton S j
  apply properCurve_sheafExtensionBlock_zero_of_length_one p L s U
    (fun a => schemeDualLineFrameIso M (triv a)) hcover hs
    (Pᵛ).f (Pᵛ).g (Pᵛ).zero (ShortComplex.f T) (ShortComplex.g T) (ShortComplex.zero T)
    (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) (j₀ ≫ j))
    (schemeBidualExtension_shortExact M U hcover triv (ShortComplex.f P) (ShortComplex.g P) (ShortComplex.zero P)
      (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j))
    (schemeBracketTargetExtension_shortExact E I ring_comm j U hcover triv)
    φ ψ A
  · exact schemeBracketUnitExtensionHom_left E I action action_res skew ring_comm habelian
      j j₀ hzero U hcover triv
  · rw [schemeBracketUnitExtensionHom_right, schemeBidualExtensionHom_right]
    exact schemeBracketConstantMap_factorization p E I action action_res skew ring_comm
      habelian j j₀ hzero e₀ e s hs hdim
  · exact schemeBidualExtensionHom_left M U hcover triv (ShortComplex.f P) (ShortComplex.g P) (ShortComplex.zero P)
      (ShortComplex.f T) (ShortComplex.g T) (ShortComplex.zero T) ψ₀ s rfl
  · exact hdimX
  · exact hlen

include hdimX hD in
/-- For the actual derived bracket matrix, a length-two zero scheme gives
finite H⁰ image of dimension at most one, without assuming all of H¹ finite. -/
theorem schemeBracketConstantMap_H0_range_of_length_two [DecidableEq ι]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 2) :
    letI := schemeModuleCohomologyModule p W₀ 0
    letI := schemeModuleCohomologyModule p W 0
    Module.Finite k (schemeModuleCohomologyMap p A 0).range ∧
      Module.finrank k (schemeModuleCohomologyMap p A 0).range ≤ 1 := by
  let : Subsingleton Γ((S).X₂, ⊤) := inferInstanceAs (Subsingleton Γ(E, ⊤))
  let : Subsingleton Γ((Pᵛ).X₂, ⊤) :=
    schemePullbackExtension_sections_subsingleton S j
  apply properCurve_sheafExtensionBlock_range_of_length_two p L s U
    (fun a => schemeDualLineFrameIso M (triv a)) hcover hs
    (Pᵛ).f (Pᵛ).g (Pᵛ).zero (ShortComplex.f T) (ShortComplex.g T) (ShortComplex.zero T)
    (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) (j₀ ≫ j))
    (schemeBidualExtension_shortExact M U hcover triv (ShortComplex.f P) (ShortComplex.g P) (ShortComplex.zero P)
      (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j))
    (schemeBracketTargetExtension_shortExact E I ring_comm j U hcover triv)
    φ ψ A
  · exact schemeBracketUnitExtensionHom_left E I action action_res skew ring_comm habelian
      j j₀ hzero U hcover triv
  · rw [schemeBracketUnitExtensionHom_right, schemeBidualExtensionHom_right]
    exact schemeBracketConstantMap_factorization p E I action action_res skew ring_comm
      habelian j j₀ hzero e₀ e s hs hdim
  · exact schemeBidualExtensionHom_left M U hcover triv (ShortComplex.f P) (ShortComplex.g P) (ShortComplex.zero P)
      (ShortComplex.f T) (ShortComplex.g T) (ShortComplex.zero T) ψ₀ s rfl
  · exact hdimX
  · exact hlen

include hdimX hD in
/-- The derived coefficient matrix itself vanishes for a length-one zero
scheme. The conclusion uses the actual H⁰/global-section coordinates. -/
theorem schemeBracketCoefficientMatrix_zero_of_length_one [DecidableEq ι]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 1) :
    schemeBracketCoefficientMatrix p E I action action_res skew ring_comm habelian
      j j₀ hzero e₀ e s hs hdim = 0 := by
  apply schemeTrivializedConstantMatrix_eq_zero_of_H0_zero p e₀ e
  exact schemeBracketConstantMap_H0_zero_of_length_one p E I action action_res skew
    ring_comm habelian j j₀ hzero e₀ e s hs hdim U hcover triv hdimX hlen

include hdimX hD in
/-- The actual coefficient matrix has rank at most one for a length-two
zero scheme. No coordinate compatibility is supplied as a hypothesis. -/
theorem schemeBracketCoefficientMatrix_rank_le_one_of_length_two [DecidableEq ι]
    (hlen : letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
      Module.finrank k Γ(D, ⊤) = 2) :
    Matrix.rank (schemeBracketCoefficientMatrix p E I action action_res skew ring_comm
      habelian j j₀ hzero e₀ e s hs hdim) ≤ 1 := by
  have hb := schemeBracketConstantMap_H0_range_of_length_two p E I action action_res skew
    ring_comm habelian j j₀ hzero e₀ e s hs hdim U hcover triv hdimX hlen
  have he := schemeTrivializedConstantMatrix_H0_finrank p e₀ e
    (schemeBracketCoefficientMatrix p E I action action_res skew ring_comm habelian
      j j₀ hzero e₀ e s hs hdim)
  exact he.symm.trans_le hb.2

end Normalizer
