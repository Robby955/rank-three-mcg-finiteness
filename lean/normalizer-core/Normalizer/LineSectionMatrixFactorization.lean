import Normalizer.SchemeConstantMatrix
import Normalizer.TrivialHomEntries
import Normalizer.AmbientBracketLift
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Constant-matrix factorization from actual trivializations and a
one-dimensional space of dual sections. Matrix entries are extracted from
the original sheaf morphism, and equality is proved on every open. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (M : X.Modules)
  (ring_comm : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  {ι κ : Type u} [Fintype ι] [Fintype κ]

local notation "Tι" => schemeTrivialBundle X ι
local notation "Tκ" => schemeTrivialBundle X κ

/-- The entries of an actual constant matrix followed by section
multiplication are exactly the indicated base-field multiples of s. -/
theorem schemeConstantMatrix_multiplier_entry (C : κ → ι → k)
    (s : Γ(schemeDualSheaf M, ⊤)) (j : κ) (i : ι) :
    letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
    schemeTrivialHomEntry M ring_comm
      (schemeConstantMatrix p C ≫ moduleHomSectionMultiplier M ring_comm
        (schemeDualSectionPairing M s) Tκ) j i = C j i • s := by
  let := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
  apply moduleHom_ext
  intro V h m
  rw [schemeTrivialHomEntry_eval M ring_comm _ j i V V le_rfl m]
  change (schemeTrivialProjection X κ j).val.app (op V)
    (moduleHomEval M Tκ ring_comm V V le_rfl
      ((moduleHomSectionMultiplier M ring_comm (schemeDualSectionPairing M s) Tκ).val.app
        (op V) ((schemeConstantMatrix p C).val.app (op V)
          (schemeTrivialSection X ι V i))) m) = _
  rw [moduleHomSectionMultiplier_eval]
  have hid : (Tκ).val.map (homOfLE (show V ≤ V from le_rfl)).op
      ((schemeConstantMatrix p C).val.app (op V) (schemeTrivialSection X ι V i)) =
      (schemeConstantMatrix p C).val.app (op V) (schemeTrivialSection X ι V i) := by simp
  rw [hid, map_smul]
  rw [← schemeTrivialCoordinates_apply]
  change (show Γ(X, V) from (schemeDualSectionPairing M s).val.app (op V) m) *
    schemeTrivialCoordinates X κ V
      ((schemeConstantMatrix p C).val.app (op V) (schemeTrivialSection X ι V i)) j = _
  rw [schemeConstantMatrix_frame, schemeDualSectionPairing_apply]
  change (show Γ(X, V) from
    moduleHomEval M (SheafOfModules.unit X.ringCatSheaf) ring_comm ⊤ V le_top s m) *
    schemeConstantAt p V (C j i) =
      moduleHomEval M (SheafOfModules.unit X.ringCatSheaf) ring_comm ⊤ V le_top
        (schemeConstantMap p (C j i) • s) m
  rw [moduleHomEval_smul]
  exact ring_comm (op V) _ _

variable (B : schemeTrivialBundle X ι ⟶
    moduleHomSheaf M (schemeTrivialBundle X κ) ring_comm)
  (s : Γ(schemeDualSheaf M, ⊤)) (hs : s ≠ 0)
  (hdim : letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
    Module.finrank k Γ(schemeDualSheaf M, ⊤) = 1)

/-- The matrix over k determined by the original sheaf morphism's entries
and the specified nonzero section spanning the actual one-dimensional space. -/
def schemeTrivialHomCoefficientMatrix : κ → ι → k := by
  letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
  exact fun j i => Classical.choose
    (exists_smul_eq_of_finrank_eq_one hdim hs (schemeTrivialHomEntry M ring_comm B j i))

/-- Each chosen coefficient represents the original actual dual-section entry. -/
theorem schemeTrivialHomCoefficientMatrix_spec (j : κ) (i : ι) :
    letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
    schemeTrivialHomCoefficientMatrix p M ring_comm B s hs hdim j i • s =
      schemeTrivialHomEntry M ring_comm B j i := by
  let := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
  exact Classical.choose_spec
    (exists_smul_eq_of_finrank_eq_one hdim hs (schemeTrivialHomEntry M ring_comm B j i))

/-- A morphism from an actual finite trivial bundle to Hom(M,another
trivial bundle) factors through the selected dual section with a matrix
over k, not a matrix of unspecified regular functions. -/
theorem schemeTrivialHom_factorization [DecidableEq ι] :
    B = schemeConstantMatrix p (schemeTrivialHomCoefficientMatrix p M ring_comm B s hs hdim) ≫
      moduleHomSectionMultiplier M ring_comm (schemeDualSectionPairing M s) Tκ := by
  apply schemeTrivialHom_ext M ring_comm
  intro j i
  rw [schemeConstantMatrix_multiplier_entry]
  exact (schemeTrivialHomCoefficientMatrix_spec p M ring_comm B s hs hdim j i).symm

include hs in
/-- For the selected nonzero section, a factorization has unique base-field
matrix coefficients, even without a separate regular-function constancy premise. -/
theorem schemeTrivialHom_matrix_unique (C D : κ → ι → k)
    (hC : B = schemeConstantMatrix p C ≫
      moduleHomSectionMultiplier M ring_comm (schemeDualSectionPairing M s) Tκ)
    (hD : B = schemeConstantMatrix p D ≫
      moduleHomSectionMultiplier M ring_comm (schemeDualSectionPairing M s) Tκ) : C = D := by
  let := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
  funext j i
  have h := congrArg (fun f => schemeTrivialHomEntry M ring_comm f j i) (hC.symm.trans hD)
  rw [schemeConstantMatrix_multiplier_entry, schemeConstantMatrix_multiplier_entry] at h
  exact (smul_left_injective k hs) h

section Trivializations
variable {W₀ W : X.Modules}
  (e₀ : schemeTrivialBundle X ι ≅ W₀) (e : schemeTrivialBundle X κ ≅ W)

/-- A matrix defines a morphism of the actual trivialized bundles by
transport through the given sheaf isomorphisms. -/
def schemeTrivializedConstantMatrix (C : κ → ι → k) : W₀ ⟶ W :=
  e₀.inv ≫ schemeConstantMatrix p C ≫ e.hom

variable (D : W₀ ⟶ moduleHomSheaf M W ring_comm)

/-- Transport the original sheaf morphism to its actual trivializations. -/
def schemeTrivializedHomCoordinates : Tι ⟶ moduleHomSheaf M Tκ ring_comm :=
  e₀.hom ≫ D ≫ moduleHomPost M ring_comm e.inv

/-- The constant matrix is extracted after transporting the actual source
and target, rather than postulated in chosen formal coordinate spaces. -/
def schemeTrivializedHomCoefficientMatrix : κ → ι → k :=
  schemeTrivialHomCoefficientMatrix p M ring_comm
    (schemeTrivializedHomCoordinates M ring_comm e₀ e D) s hs hdim

/-- Actual global trivializations and the one-dimensional dual-section
space produce the sheaf-level factorization required by the bracket diagram. -/
theorem schemeTrivializedHom_factorization [DecidableEq ι] :
    D = schemeTrivializedConstantMatrix p e₀ e
      (schemeTrivializedHomCoefficientMatrix p M ring_comm s hs hdim e₀ e D) ≫
        moduleHomSectionMultiplier M ring_comm (schemeDualSectionPairing M s) W := by
  have h := schemeTrivialHom_factorization p M ring_comm
    (schemeTrivializedHomCoordinates M ring_comm e₀ e D) s hs hdim
  have hinv : moduleHomPost M ring_comm e.inv ≫ moduleHomPost M ring_comm e.hom =
      𝟙 (moduleHomSheaf M W ring_comm) := by
    rw [← moduleHomPost_comp M ring_comm e.inv e.hom, e.inv_hom_id]
    exact moduleHomPost_id M ring_comm W
  calc
    D = e₀.inv ≫
        (schemeTrivializedHomCoordinates M ring_comm e₀ e D ≫ moduleHomPost M ring_comm e.hom) := by
      simp [schemeTrivializedHomCoordinates, Category.assoc, hinv]
    _ = e₀.inv ≫ ((schemeConstantMatrix p
          (schemeTrivialHomCoefficientMatrix p M ring_comm
            (schemeTrivializedHomCoordinates M ring_comm e₀ e D) s hs hdim) ≫
        moduleHomSectionMultiplier M ring_comm (schemeDualSectionPairing M s) Tκ) ≫
          moduleHomPost M ring_comm e.hom) :=
      congrArg (fun f => e₀.inv ≫ (f ≫ moduleHomPost M ring_comm e.hom)) h
    _ = _ := by
      simpa only [Category.assoc, schemeTrivializedConstantMatrix,
        schemeTrivializedHomCoefficientMatrix] using
        congrArg (fun f => e₀.inv ≫ schemeConstantMatrix p
          (schemeTrivialHomCoefficientMatrix p M ring_comm
            (schemeTrivializedHomCoordinates M ring_comm e₀ e D) s hs hdim) ≫ f)
          (moduleHomSectionMultiplier_naturality M ring_comm
            (schemeDualSectionPairing M s) e.hom).symm

end Trivializations
end Normalizer
