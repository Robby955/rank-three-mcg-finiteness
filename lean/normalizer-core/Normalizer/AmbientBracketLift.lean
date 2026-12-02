import Normalizer.NormalizerKernel
import Normalizer.LineBidual
import Normalizer.LineSheafExtensionTwist
import Normalizer.LineSheafSectionMultiplier

/-! The unprojected bracket with an actual subsheaf.
The action convention is action m x = [x,m]. The map lands in the actual
internal Hom before quotienting the ambient sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits Opposite TopologicalSpace

universe u
variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
  (E : SheafOfModules.{u} R) (I : E.Submodule)
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[R.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m x : E.val.obj V),
    E.val.map f (action V m x) = action W (E.val.map f m) (E.val.map f x))
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (ring_comm : ∀ V (a b : R.obj.obj V), a * b = b * a)

/-- The original subsheaf and its actual ambient quotient form a short complex. -/
def ambientSubsheafExtension : ShortComplex (SheafOfModules.{u} R) :=
  ShortComplex.mk I.ι (ambientQuotientProjection E I) (cokernel.condition I.ι)

/-- The actual subsheaf inclusion and cokernel sequence is short exact. -/
theorem ambientSubsheafExtension_shortExact :
    (ambientSubsheafExtension E I).ShortExact := by
  change (ShortComplex.mk I.ι (cokernel.π I.ι) (cokernel.condition I.ι)).ShortExact
  exact { exact := ShortComplex.exact_cokernel I.ι }

private def ambientBracketLocal (V W : Opens X) (h : W ≤ V)
    (x : E.val.obj (op V)) :
    I.toSheafOfModules.val.obj (op W) →ₗ[R.obj.obj (op W)] E.val.obj (op W) :=
  (-(action (op W) (E.val.map (homOfLE h).op x))).comp (I.obj (op W)).subtype

include skew in
private theorem ambientBracketLocal_apply (V W : Opens X) (h : W ≤ V)
    (x : E.val.obj (op V)) (m : I.toSheafOfModules.val.obj (op W)) :
    ambientBracketLocal E I action V W h x m =
      action (op W) m.val (E.val.map (homOfLE h).op x) := by
  change -action (op W) (E.val.map (homOfLE h).op x) m.val = _
  exact (skew (op W) (E.val.map (homOfLE h).op x) m.val).symm

private def ambientBracketSection (V : Opens X) (x : E.val.obj (op V)) :
    (moduleHomSheaf I.toSheafOfModules E ring_comm).val.obj (op V) :=
  moduleHomMk I.toSheafOfModules E ring_comm V
    (fun W h => ambientBracketLocal E I action V W h x) (by
      intro W Z h k m
      rw [ambientBracketLocal_apply E I action skew,
        ambientBracketLocal_apply E I action skew, action_res,
        ← E.val.map_comp_apply]
      rfl)

private theorem ambientBracketSection_eval (V W : Opens X) (h : W ≤ V)
    (x : E.val.obj (op V)) (m : I.toSheafOfModules.val.obj (op W)) :
    moduleHomEval I.toSheafOfModules E ring_comm V W h
      (ambientBracketSection E I action action_res skew ring_comm V x) m =
        action (op W) m.val (E.val.map (homOfLE h).op x) :=
  ambientBracketLocal_apply E I action skew V W h x m

/-- The original bracket with the subsheaf, before projection to E/I. -/
def ambientLineBracketMap : E ⟶ moduleHomSheaf I.toSheafOfModules E ring_comm where
  val := {
    app := fun V => ModuleCat.ofHom {
      toFun := ambientBracketSection E I action action_res skew ring_comm V.unop
      map_add' := by
        intro x y
        apply moduleHom_ext
        intro W h m
        rw [moduleHomEval_add]
        simp only [LinearMap.add_apply, ambientBracketSection_eval, map_add]
      map_smul' := by
        intro r x
        apply moduleHom_ext
        intro W h m
        rw [moduleHomEval_smul, ambientBracketSection_eval, ambientBracketSection_eval,
          E.val.map_smul, map_smul]
        rfl }
    naturality := by
      intro V W f
      ext x
      apply moduleHom_ext
      intro T h m
      change moduleHomEval _ _ ring_comm W.unop T h
          (ambientBracketSection E I action action_res skew ring_comm W.unop
            (E.val.map f x)) m =
        moduleHomEval _ _ ring_comm W.unop T h
          ((moduleHomSheaf I.toSheafOfModules E ring_comm).val.map f
            (ambientBracketSection E I action action_res skew ring_comm V.unop x)) m
      rw [show f = (homOfLE f.unop.le).op from Subsingleton.elim _ _]
      rw [moduleHom_restrict I.toSheafOfModules E ring_comm V.unop W.unop T
        f.unop.le h, ambientBracketSection_eval, ambientBracketSection_eval,
        ← E.val.map_comp_apply]
      rfl }

/-- Evaluation recovers the prescribed commutator on every smaller open,
with the same sign as the existing quotient bracket. -/
theorem ambientLineBracketMap_apply (V W : Opens X) (h : W ≤ V)
    (x : E.val.obj (op V)) (m : I.toSheafOfModules.val.obj (op W)) :
    moduleHomEval I.toSheafOfModules E ring_comm V W h
      ((ambientLineBracketMap E I action action_res skew ring_comm).val.app (op V) x) m =
        action (op W) m.val (E.val.map (homOfLE h).op x) :=
  ambientBracketSection_eval E I action action_res skew ring_comm V W h x m

/-- Abelianness of the actual subsheaf makes the unprojected bracket zero
on it, providing the zero left arrow of the extension diagram. -/
theorem ambientLineBracketMap_kills_line
    (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V →
      action V m x = 0) :
    I.ι ≫ ambientLineBracketMap E I action action_res skew ring_comm = 0 := by
  apply SheafOfModules.Hom.ext
  ext V x
  apply moduleHom_ext
  intro W h m
  change moduleHomEval _ _ ring_comm V.unop W h
    ((ambientLineBracketMap E I action action_res skew ring_comm).val.app V x.val) m =
      moduleHomEval _ _ ring_comm V.unop W h 0 m
  rw [ambientLineBracketMap_apply, moduleHomEval_zero, LinearMap.zero_apply]
  exact habelian (op W) _ m.val (I.map_mem (homOfLE h).op x.property) m.property

/-- The unprojected bracket descends through the actual quotient because
the line is abelian. This is not a chosen lift of the projected bracket. -/
def ambientQuotientUnprojectedBracket
    (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V →
      action V m x = 0) :
    ambientQuotientSheaf E I ⟶ moduleHomSheaf I.toSheafOfModules E ring_comm :=
  cokernel.desc I.ι (ambientLineBracketMap E I action action_res skew ring_comm)
    (ambientLineBracketMap_kills_line E I action action_res skew ring_comm habelian)

/-- The descended unprojected bracket recovers the original bracket on E. -/
theorem ambientQuotientUnprojectedBracket_projection
    (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V →
      action V m x = 0) :
    ambientQuotientProjection E I ≫
      ambientQuotientUnprojectedBracket E I action action_res skew ring_comm habelian =
        ambientLineBracketMap E I action action_res skew ring_comm :=
  cokernel.π_desc _ _ _

/-- Projecting the genuine unprojected commutator recovers the existing
normalizer bracket, including its sign on every smaller open. -/
theorem ambientLineBracketMap_post_quotient :
    ambientLineBracketMap E I action action_res skew ring_comm ≫
      moduleHomPost I.toSheafOfModules ring_comm (ambientQuotientProjection E I) =
        normalizerBracketMap E I action action_res skew ring_comm := by
  ext V x
  apply moduleHom_ext
  intro W h m
  change moduleHomEval _ _ ring_comm V.unop W h
      ((moduleHomPost I.toSheafOfModules ring_comm (ambientQuotientProjection E I)).val.app V
        ((ambientLineBracketMap E I action action_res skew ring_comm).val.app V x)) m = _
  rw [moduleHomPost_eval, ambientLineBracketMap_apply, normalizerBracketMap_apply]

/-- The actual ambient and quotient brackets commute with the quotient
projection. This is the compatibility needed for the P₀-to-twisted-P lift. -/
theorem ambientLineBracketMap_quotient_square
    (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V →
      action V m x = 0) :
    ambientQuotientProjection E I ≫
      ambientQuotientBracketMap E I action action_res skew ring_comm habelian =
        ambientLineBracketMap E I action action_res skew ring_comm ≫
          (moduleHomFunctor I.toSheafOfModules ring_comm).map
            (ambientQuotientProjection E I) := by
  rw [ambientQuotientBracketMap_projection]
  exact (ambientLineBracketMap_post_quotient E I action action_res skew ring_comm).symm

section Scheme
open AlgebraicGeometry
variable {Y : Scheme.{u}} (M : Y.Modules)

private theorem pairingRingComm (V : Y.Opensᵒᵖ)
    (a b : Y.ringCatSheaf.obj.obj V) : a * b = b * a :=
  @mul_comm (Y.presheaf.obj V) _ a b

/-- The functional on M represented by the actual global section of M-dual.
It is canonical biduality followed by the already defined dual evaluation. -/
def schemeDualSectionPairing (s : Γ(schemeDualSheaf M, ⊤)) :
    M ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  schemeBidualMap M ≫ schemeSectionDualEvaluation (schemeDualSheaf M) s

/-- The pairing evaluates the original dual section on every open, so its
identification with the scalar-divisor map does not change the functional. -/
theorem schemeDualSectionPairing_apply (s : Γ(schemeDualSheaf M, ⊤))
    (V : Y.Opens) (m : Γ(M, V)) :
    (schemeDualSectionPairing M s).val.app (op V) m =
      moduleHomEval M (SheafOfModules.unit Y.ringCatSheaf) pairingRingComm
        ⊤ V le_top s m := by
  change moduleHomEval (schemeDualSheaf M) (SheafOfModules.unit Y.ringCatSheaf)
    pairingRingComm V V le_rfl ((schemeBidualMap M).val.app (op V) m)
      ((schemeDualSheaf M).val.map (homOfLE le_top).op s) = _
  rw [schemeBidualMap_eval]
  change moduleHomEval M (SheafOfModules.unit Y.ringCatSheaf) pairingRingComm
    V V le_rfl ((schemeDualSheaf M).val.map (homOfLE le_top).op s)
      (M.val.map (𝟙 (op V)) m) = _
  have hid : M.val.map (𝟙 (op V)) m = m := by simp
  rw [hid]
  exact congrArg (fun f => f m)
    (moduleHom_restrict M (SheafOfModules.unit Y.ringCatSheaf) pairingRingComm
      ⊤ V V le_top le_rfl s)

/-- The functional reconstructed by canonical biduality represents exactly
the original dual section on every open. -/
theorem schemeDualSectionPairing_dualSection (s : Γ(schemeDualSheaf M, ⊤))
    (V : Y.Opens) :
    moduleHomDualSectionOfMap M pairingRingComm (schemeDualSectionPairing M s) V =
      (schemeDualSheaf M).val.map (homOfLE le_top).op s := by
  apply moduleHom_ext
  intro W h m
  rw [moduleHomDualSectionOfMap_eval, schemeDualSectionPairing_apply]
  exact congrArg (fun f => f m)
    (moduleHom_restrict M (SheafOfModules.unit Y.ringCatSheaf) pairingRingComm
      ⊤ V W le_top h s).symm

/-- Multiplication in the bracket diagram is literally tensoring with the
chosen dual section, followed by canonical tensor evaluation. -/
theorem schemeDualSectionPairing_tensor (s : Γ(schemeDualSheaf M, ⊤))
    (N : Y.Modules) (V : Y.Opens) (v : Γ(N, V)) :
    (lineSheafTensorEval M N pairingRingComm).val.app (op V)
      (moduleTensorPure N (schemeDualSheaf M) pairingRingComm (op V) v
        ((schemeDualSheaf M).val.map (homOfLE le_top).op s)) =
      (moduleHomSectionMultiplier M pairingRingComm (schemeDualSectionPairing M s) N).val.app
        (op V) v := by
  rw [← schemeDualSectionPairing_dualSection]
  exact moduleHomSectionMultiplier_tensor M pairingRingComm (schemeDualSectionPairing M s) N V v

end Scheme

end Normalizer
