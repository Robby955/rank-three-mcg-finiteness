import Normalizer.TrivialBundle
import Normalizer.LineSheafExtensionTwist

/-! Actual dual-section entries of a morphism between finite trivial sheaves
with an internal-Hom target. Global entries determine the morphism on every
open because the source's actual global frame restricts to a local frame. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

universe u
variable {X : Scheme.{u}} (M : X.Modules)
  (ring_comm : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  {ι κ : Type u} [Fintype ι] [Fintype κ]

local notation "Tι" => schemeTrivialBundle X ι
local notation "Tκ" => schemeTrivialBundle X κ
local notation "H" => moduleHomSheaf M Tκ ring_comm

/-- Each entry is an actual global dual section, obtained by the source
frame and the target coordinate of the specified sheaf morphism. -/
def schemeTrivialHomEntry (B : Tι ⟶ H) (j : κ) (i : ι) :
    Γ(schemeDualSheaf M, ⊤) :=
  ((B ≫ moduleHomPost M ring_comm (schemeTrivialProjection X κ j)).val.app (op ⊤))
    (schemeTrivialSection X ι ⊤ i)

/-- Applying the sheaf morphism to a standard frame commutes with its
restriction from any larger open. -/
theorem schemeTrivialHom_frame_restrict (B : Tι ⟶ H)
    (V W : X.Opens) (h : W ≤ V) (i : ι) :
    B.val.app (op W) (schemeTrivialSection X ι W i) =
      (H).val.map (homOfLE h).op (B.val.app (op V) (schemeTrivialSection X ι V i)) := by
  have hn := PresheafOfModules.naturality_apply B.val (homOfLE h).op
    (schemeTrivialSection X ι V i)
  have hr : (Tι).val.map (homOfLE h).op (schemeTrivialSection X ι V i) =
      schemeTrivialSection X ι W i := schemeTrivialSection_restrict X ι h i
  rw [hr] at hn
  exact hn

/-- Evaluation of the global entry recovers the indicated coordinate of
the actual Hom-valued frame image on every smaller open. -/
theorem schemeTrivialHomEntry_eval (B : Tι ⟶ H) (j : κ) (i : ι)
    (V W : X.Opens) (h : W ≤ V) (m : Γ(M, W)) :
    moduleHomEval M (SheafOfModules.unit X.ringCatSheaf) ring_comm ⊤ W le_top
      (schemeTrivialHomEntry M ring_comm B j i) m =
      (schemeTrivialProjection X κ j).val.app (op W)
        (moduleHomEval M Tκ ring_comm V W h
          (B.val.app (op V) (schemeTrivialSection X ι V i)) m) := by
  change moduleHomEval M (SheafOfModules.unit X.ringCatSheaf) ring_comm ⊤ W le_top
    ((moduleHomPost M ring_comm (schemeTrivialProjection X κ j)).val.app (op ⊤)
      (B.val.app (op ⊤) (schemeTrivialSection X ι ⊤ i))) m = _
  rw [moduleHomPost_eval, schemeTrivialHom_frame_restrict M ring_comm B ⊤ V le_top i]
  exact congrArg ((schemeTrivialProjection X κ j).val.app (op W))
    (congrArg (fun f => f m)
      (moduleHom_restrict M Tκ ring_comm ⊤ V W le_top h
        (B.val.app (op ⊤) (schemeTrivialSection X ι ⊤ i))).symm)

/-- Actual global dual-section entries determine the sheaf morphism,
not just its action on global sections. -/
theorem schemeTrivialHom_ext [DecidableEq ι]
    (B C : Tι ⟶ H)
    (hentries : ∀ j i, schemeTrivialHomEntry M ring_comm B j i =
      schemeTrivialHomEntry M ring_comm C j i) : B = C := by
  have hframe (V : X.Opens) (i : ι) :
      B.val.app (op V) (schemeTrivialSection X ι V i) =
        C.val.app (op V) (schemeTrivialSection X ι V i) := by
    apply moduleHom_ext M Tκ ring_comm V
    intro W h m
    apply (schemeTrivialCoordinates X κ W).injective
    ext j
    rw [schemeTrivialCoordinates_apply, schemeTrivialCoordinates_apply,
      ← schemeTrivialHomEntry_eval M ring_comm B j i V W h m,
      ← schemeTrivialHomEntry_eval M ring_comm C j i V W h m, hentries]
  ext V v
  change B.val.app (op V) v = C.val.app (op V) v
  rw [← schemeTrivialSection_expansion X ι V v]
  simp only [map_sum, map_smul, hframe]

end Normalizer
