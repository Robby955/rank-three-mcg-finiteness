import Normalizer.AmbientBracketLift
import Normalizer.SheafPullbackExtensions
import Normalizer.LineSheafSectionMultiplier

/-! Bracket diagrams on actual inverse-image extensions.
The block map is obtained from the vanishing quotient component. Neither the
middle bracket lift nor a commutative extension diagram is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u

section Block
variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
  (M : SheafOfModules.{u} R)
  (ring_comm : ∀ V (a b : R.obj.obj V), a * b = b * a)
  {W G D : SheafOfModules.{u} R} (j : W ⟶ G) [Mono j]
  (c : D ⟶ moduleHomSheaf M G ring_comm)
  (hzero : c ≫ moduleHomPost M ring_comm (cokernel.π j) = 0)

private def blockQuotientSequence : ShortComplex (SheafOfModules.{u} R) :=
  ShortComplex.mk j (cokernel.π j) (cokernel.condition j)

private theorem blockQuotientSequence_shortExact :
    (blockQuotientSequence j).ShortExact := by
  change (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact
  exact { exact := ShortComplex.exact_cokernel j }

/-- A vanishing quotient component determines an actual internal-Hom block
by the kernel universal property. The block is not supplied independently. -/
def moduleHomQuotientBlock : D ⟶ moduleHomSheaf M W ring_comm := by
  let h := moduleHomFunctor_shortExact_left M ring_comm
    (blockQuotientSequence j) (blockQuotientSequence_shortExact j)
  let : Mono ((blockQuotientSequence j).map (moduleHomFunctor M ring_comm)).f := h.2
  exact h.1.lift c hzero

/-- The block recovers the original map after the actual subsheaf inclusion. -/
theorem moduleHomQuotientBlock_spec :
    moduleHomQuotientBlock M ring_comm j c hzero ≫ moduleHomPost M ring_comm j = c := by
  let h := moduleHomFunctor_shortExact_left M ring_comm
    (blockQuotientSequence j) (blockQuotientSequence_shortExact j)
  let : Mono ((blockQuotientSequence j).map (moduleHomFunctor M ring_comm)).f := h.2
  exact ShortComplex.Exact.lift_f _ _ _

/-- The factorization is unique because internal Hom preserves the monic inclusion. -/
theorem moduleHomQuotientBlock_unique
    (d : D ⟶ moduleHomSheaf M W ring_comm)
    (hd : d ≫ moduleHomPost M ring_comm j = c) :
    d = moduleHomQuotientBlock M ring_comm j c hzero := by
  let := moduleHomPost_mono M ring_comm j
  apply (cancel_mono (moduleHomPost M ring_comm j)).mp
  exact hd.trans (moduleHomQuotientBlock_spec M ring_comm j c hzero).symm

end Block

section Bracket
variable {X : Scheme.{u}} (E : X.Modules) (I : E.Submodule)
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m x : E.val.obj V),
    E.val.map f (action V m x) = action W (E.val.map f m) (E.val.map f x))
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (ring_comm : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V →
    action V m x = 0)
  {W₀ W : X.Modules} (j : W ⟶ ambientQuotientSheaf E I) [Mono j]
  (j₀ : W₀ ⟶ W)
  (hzero : ((j₀ ≫ j) ≫
      ambientQuotientBracketMap E I action action_res skew ring_comm habelian) ≫
        moduleHomPost I.toSheafOfModules ring_comm (cokernel.π j) = 0)

local notation "S" => ambientSubsheafExtension E I
private abbrev schemeBracketFunctor : X.Modules ⥤ X.Modules :=
  moduleHomFunctor I.toSheafOfModules ring_comm
local notation "F" => schemeBracketFunctor E I ring_comm
local notation "P" => schemePullbackExtension S j
local notation "P₀" => schemePullbackExtension S (j₀ ≫ j)
local notation "β" => ambientQuotientBracketMap E I action action_res skew ring_comm habelian
local notation "b" => ambientLineBracketMap E I action action_res skew ring_comm

private instance schemeBracketFunctor_preservesZero : (F).PreservesZeroMorphisms where
  map_zero A B := moduleHomPost_zero I.toSheafOfModules ring_comm A B

/-- The actual W₀-to-Hom(M,W) bracket block derived from its zero quotient component. -/
def schemeBracketBlock : W₀ ⟶ moduleHomSheaf I.toSheafOfModules W ring_comm :=
  moduleHomQuotientBlock I.toSheafOfModules ring_comm j ((j₀ ≫ j) ≫ β) hzero

/-- The constructed block has precisely the original quotient-bracket component. -/
theorem schemeBracketBlock_spec :
    (j₀ ≫ j) ≫ β =
      schemeBracketBlock E I action action_res skew ring_comm habelian j j₀ hzero ≫
        (F).map j :=
  (moduleHomQuotientBlock_spec I.toSheafOfModules ring_comm j ((j₀ ≫ j) ≫ β) hzero).symm

/-- The bracket gives an actual morphism from P₀'s extension to Hom(M,P)'s
extension. Its middle map is constructed from the preserved pullback. -/
def schemeBracketExtensionHom : P₀ ⟶ (P).map F := by
  let := moduleHomFunctor_preservesFiniteLimits I.toSheafOfModules ring_comm
  exact schemePullbackExtensionLiftHom S j j₀ F b β
    (ambientLineBracketMap_quotient_square E I action action_res skew ring_comm habelian)
    (schemeBracketBlock E I action action_res skew ring_comm habelian j j₀ hzero)
    (schemeBracketBlock_spec E I action action_res skew ring_comm habelian j j₀ hzero)
    (ambientLineBracketMap_kills_line E I action action_res skew ring_comm habelian)

/-- The genuine bracket diagram has a zero left arrow. -/
theorem schemeBracketExtensionHom_left :
    (schemeBracketExtensionHom E I action action_res skew ring_comm habelian j j₀ hzero).τ₁ = 0 :=
  rfl

/-- Its right arrow is the block derived from the quotient vanishing. -/
theorem schemeBracketExtensionHom_right :
    (schemeBracketExtensionHom E I action action_res skew ring_comm habelian j j₀ hzero).τ₃ =
      schemeBracketBlock E I action action_res skew ring_comm habelian j j₀ hzero := rfl

variable {ι : Type u} (U : ι → X.Opens) (hcover : iSup U = ⊤)
  (triv : ∀ i, (SheafOfModules.unit X.ringCatSheaf).over (U i) ≅
    I.toSheafOfModules.over (U i))

/-- The bottom extension with its actual structure-sheaf kernel. The
inclusion is canonical scalar action followed by the twisted inclusion. -/
def schemeBracketTargetExtension : ShortComplex X.Modules :=
  ShortComplex.mk
    (moduleHomLineScalar I.toSheafOfModules ring_comm ≫ (F).map (P).f)
    ((F).map (P).g) (by
      rw [Category.assoc, ← Functor.map_comp, (P).zero, Functor.map_zero, comp_zero])

/-- The structure-sheaf model is canonically isomorphic to the internal-Hom
extension, not an independently selected extension with the same objects. -/
def schemeBracketTargetIso :
    schemeBracketTargetExtension E I ring_comm j ≅ (P).map F :=
  ShortComplex.isoMk
    (moduleHomLineScalarIso I.toSheafOfModules ring_comm U hcover triv)
    (Iso.refl _) (Iso.refl _) (by simp [schemeBracketTargetExtension,
      moduleHomLineScalarIso_hom]) (by simp [schemeBracketTargetExtension])

omit [Mono j] in
include U hcover triv in
/-- The bottom extension is short exact by exact twisting with the actual
locally trivial line and the canonical scalar identification. -/
theorem schemeBracketTargetExtension_shortExact :
    (schemeBracketTargetExtension E I ring_comm j).ShortExact :=
  ShortComplex.shortExact_of_iso
    (schemeBracketTargetIso E I ring_comm j U hcover triv).symm
    (lineSheafHomFunctor_shortExact I.toSheafOfModules ring_comm U hcover triv
      P (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j))

/-- The constructed bracket diagram with O as its bottom-left object. -/
def schemeBracketUnitExtensionHom :
    P₀ ⟶ schemeBracketTargetExtension E I ring_comm j :=
  schemeBracketExtensionHom E I action action_res skew ring_comm habelian j j₀ hzero ≫
    (schemeBracketTargetIso E I ring_comm j U hcover triv).inv

/-- A functional on M induces the actual section-multiplication diagram.
The left arrow is exactly that functional, using the rank-one identity. -/
def schemeSectionExtensionHom (a : I.toSheafOfModules ⟶ SheafOfModules.unit X.ringCatSheaf) :
    P ⟶ schemeBracketTargetExtension E I ring_comm j where
  τ₁ := a
  τ₂ := moduleHomSectionMultiplier I.toSheafOfModules ring_comm a (P).X₂
  τ₃ := moduleHomSectionMultiplier I.toSheafOfModules ring_comm a W
  comm₁₂ := by
    change a ≫ (moduleHomLineScalar I.toSheafOfModules ring_comm ≫ (F).map (P).f) = _
    rw [← Category.assoc, ← moduleHomSectionMultiplier_line I.toSheafOfModules
      ring_comm a U hcover triv]
    exact (moduleHomSectionMultiplier_naturality I.toSheafOfModules ring_comm a (P).f).symm
  comm₂₃ :=
    (moduleHomSectionMultiplier_naturality I.toSheafOfModules ring_comm a (P).g).symm

/-- The bracket diagram still has its proved zero left component after the
canonical identification End(M)=O. -/
theorem schemeBracketUnitExtensionHom_left :
    (schemeBracketUnitExtensionHom E I action action_res skew ring_comm habelian
      j j₀ hzero U hcover triv).τ₁ = 0 := by
  change (0 : I.toSheafOfModules ⟶ moduleHomSheaf I.toSheafOfModules
    I.toSheafOfModules ring_comm) ≫ _ = 0
  exact zero_comp

/-- Its right component remains the derived bracket block. -/
theorem schemeBracketUnitExtensionHom_right :
    (schemeBracketUnitExtensionHom E I action action_res skew ring_comm habelian
      j j₀ hzero U hcover triv).τ₃ =
        schemeBracketBlock E I action action_res skew ring_comm habelian j j₀ hzero := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))

include U hcover triv in
/-- The manuscript's cohomological block identity follows from the actual
constructed bracket and multiplication diagrams. Only the geometric block
factorization through the selected dual section remains an explicit input. -/
theorem schemeBracketBlock_annihilated
    (s : Γ(schemeDualSheaf I.toSheafOfModules, ⊤)) (A : W₀ ⟶ W)
    (hfactor : schemeBracketBlock E I action action_res skew ring_comm habelian j j₀ hzero =
      A ≫ moduleHomSectionMultiplier I.toSheafOfModules ring_comm
        (schemeDualSectionPairing I.toSheafOfModules s) W) :
    letI := schemeModuleCohomologyModule p W₀ 0
    letI := schemeModuleCohomologyModule p W 0
    letI := schemeModuleCohomologyModule p I.toSheafOfModules 1
    letI := schemeModuleCohomologyModule p (SheafOfModules.unit X.ringCatSheaf) 1
    (schemeModuleCohomologyMap p (schemeDualSectionPairing I.toSheafOfModules s) 1).comp
      ((schemeModuleShortExactCohomologyδLinear p P
        (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j)).comp
          (schemeModuleCohomologyMap p A 0)) = 0 := by
  apply schemeModuleExtensionBlock_annihilated p
    (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) (j₀ ≫ j))
    (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j)
    (schemeBracketTargetExtension_shortExact E I ring_comm j U hcover triv)
    (schemeBracketUnitExtensionHom E I action action_res skew ring_comm habelian
      j j₀ hzero U hcover triv)
    (schemeSectionExtensionHom E I ring_comm j U hcover triv
      (schemeDualSectionPairing I.toSheafOfModules s)) A
  · exact schemeBracketUnitExtensionHom_left E I action action_res skew ring_comm habelian
      j j₀ hzero U hcover triv
  · rw [schemeBracketUnitExtensionHom_right]
    exact hfactor

/-- Vanishing of ambient sections makes the actual P-extension boundary
injective, using the constructed embedding P to E. -/
theorem schemeBracketExtension_boundary_injective [Subsingleton Γ(E, ⊤)] :
    letI := schemeModuleCohomologyModule p W 0
    letI := schemeModuleCohomologyModule p I.toSheafOfModules 1
    Function.Injective (schemeModuleShortExactCohomologyδLinear p P
      (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j)) := by
  let : Subsingleton Γ((S).X₂, ⊤) := inferInstanceAs (Subsingleton Γ(E, ⊤))
  let := schemePullbackExtension_sections_subsingleton S j
  exact schemeModuleShortExactCohomologyδ_injective_of_sections p P
    (schemePullbackExtension_shortExact S (ambientSubsheafExtension_shortExact E I) j)

end Bracket
end Normalizer
