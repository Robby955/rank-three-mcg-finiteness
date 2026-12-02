import Normalizer.LineSectionMatrixFactorization
import Normalizer.ProperTrivialEvaluation
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Degree-zero cohomology detects the actual constant matrix in genuine
trivializations. The comparison uses the canonical cohomology/global-sections
isomorphism, not a separately supplied coordinate compatibility. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k))

/-- Naturality of the actual linear degree-zero comparison. -/
theorem schemeModuleCohomologyEquiv₀_natural {L M : X.Modules} (q : L ⟶ M)
    (x : Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 0) :
    schemeModuleCohomologyEquiv₀ p M (schemeModuleCohomologyMap p q 0 x) =
      q.val.app (op ⊤) (schemeModuleCohomologyEquiv₀ p L x) :=
  (Sheaf.H.equiv₀_naturality isTerminalTop
    ((schemeModulesToAbelianSheaves X).map q) x).symm

/-- If the actual degree-zero map vanishes, every actual global section
is sent to zero. -/
theorem schemeModuleCohomology_zero_global {L M : X.Modules} (q : L ⟶ M)
    (h : schemeModuleCohomologyMap p q 0 = 0) (s : Γ(L, ⊤)) :
    q.val.app (op ⊤) s = 0 := by
  let := schemeModuleCohomologyModule p L 0
  let := schemeModuleCohomologyModule p M 0
  let := schemeGlobalSectionsModuleOfMorphism p L
  let := schemeGlobalSectionsModuleOfMorphism p M
  have hn := schemeModuleCohomologyEquiv₀_natural p q
    ((schemeModuleCohomologyEquiv₀ p L).symm s)
  rw [h, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply] at hn
  exact hn.symm

variable [IsIntegral X] [IsAlgClosed k] [UniversallyClosed p]
  {ι κ : Type u} [Fintype ι] [Fintype κ]
  {W₀ W : X.Modules}
  (e₀ : schemeTrivialBundle X ι ≅ W₀) (e : schemeTrivialBundle X κ ≅ W)
  (C : κ → ι → k)

/-- The coefficient matrix itself is zero when the cohomology map of its
actual trivialized sheaf morphism is zero. -/
theorem schemeTrivializedConstantMatrix_eq_zero_of_H0_zero
    (h : schemeModuleCohomologyMap p
      (schemeTrivializedConstantMatrix p e₀ e C) 0 = 0) : C = 0 := by
  funext j i
  let s := schemeTrivialSection X ι ⊤ i
  have hz := schemeModuleCohomology_zero_global p
    (schemeTrivializedConstantMatrix p e₀ e C) h (e₀.hom.val.app (op ⊤) s)
  have hinv := congrArg (fun v => e.inv.val.app (op ⊤) v) hz
  have he : (e₀.hom ≫ schemeTrivializedConstantMatrix p e₀ e C ≫ e.inv) =
      schemeConstantMatrix p C := by
    simp [schemeTrivializedConstantMatrix]
  have hv : (schemeConstantMatrix p C).val.app (op ⊤) s = 0 := by
    change ((e₀.hom ≫ schemeTrivializedConstantMatrix p e₀ e C ≫ e.inv).val.app
      (op ⊤)) s = e.inv.val.app (op ⊤) 0 at hinv
    rw [he, map_zero] at hinv
    exact hinv
  have hc := schemeConstantMatrix_frame p C ⊤ i j
  rw [hv, map_zero] at hc
  apply (schemeConstantMap_bijective p).injective
  have htop : schemeConstantAt p ⊤ (C j i) = schemeConstantMap p (C j i) := by
    change X.presheaf.map (𝟙 (op ⊤)) (schemeConstantMap p (C j i)) = _
    rw [X.presheaf.map_id]
    rfl
  rw [htop] at hc
  exact hc.symm.trans (map_zero (schemeConstantMap p)).symm

/-- Every scalar tuple is the coordinates of an actual global section. -/
theorem properTrivialCoordinates_surjective (η : Type u) [Fintype η] :
    Function.Surjective (properTrivialCoordinates p η) := by
  intro v
  let s := (schemeTrivialCoordinates X η ⊤).symm (fun i => schemeConstantMap p (v i))
  refine ⟨s, ?_⟩
  funext i
  apply (schemeConstantMap_bijective p).injective
  change schemeConstantMap p (properGlobalCharacter p (schemeTrivialProjection X η i) s) = _
  rw [properGlobalCharacter_spec, ← schemeTrivialCoordinates_apply]
  exact congrFun ((schemeTrivialCoordinates X η ⊤).apply_symm_apply
    (fun j => schemeConstantMap p (v j))) i

/-- Scalar coordinates form an equivalence for the actual global sections
of a finite trivial bundle over this proper integral scheme. -/
def properTrivialCoordinatesEquiv (η : Type u) [Fintype η] :
    letI := schemeGlobalSectionsModuleOfMorphism p (schemeTrivialBundle X η)
    Γ(schemeTrivialBundle X η, ⊤) ≃ₗ[k] (η → k) := by
  letI := schemeGlobalSectionsModuleOfMorphism p (schemeTrivialBundle X η)
  exact LinearEquiv.ofBijective (properTrivialCoordinates p η)
    ⟨properTrivialCoordinates_injective p η, properTrivialCoordinates_surjective p η⟩

/-- The actual global-sections action is the usual coefficient-matrix map. -/
theorem properTrivialCoordinates_constantMatrix [DecidableEq ι]
    (s : Γ(schemeTrivialBundle X ι, ⊤)) :
    properTrivialCoordinates p κ ((schemeConstantMatrix p C).val.app (op ⊤) s) =
      Matrix.mulVecLin C (properTrivialCoordinates p ι s) := by
  funext j
  apply (schemeConstantMap_bijective p).injective
  change schemeConstantMap p (properGlobalCharacter p (schemeTrivialProjection X κ j)
    ((schemeConstantMatrix p C).val.app (op ⊤) s)) = _
  rw [properGlobalCharacter_spec, ← schemeTrivialCoordinates_apply,
    schemeConstantMatrix_coordinates]
  change _ = schemeConstantMap p (∑ i, C j i * properTrivialCoordinates p ι s i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  have htop : schemeConstantAt p ⊤ (C j i) = schemeConstantMap p (C j i) := by
    change X.presheaf.map (𝟙 (op ⊤)) (schemeConstantMap p (C j i)) = _
    rw [X.presheaf.map_id]
    rfl
  rw [htop]
  congr 1
  exact (schemeTrivialCoordinates_apply X ι ⊤ s i).trans
    (properGlobalCharacter_spec p (schemeTrivialProjection X ι i) s).symm

/-- Canonical degree-zero cohomology coordinates for an actually trivialized
bundle, formed from the actual global-sections and sheaf isomorphisms. -/
def properTrivializedH0Coordinates (η : Type u) [Fintype η]
    {V : X.Modules} (t : schemeTrivialBundle X η ≅ V) :
    letI := schemeModuleCohomologyModule p V 0
    Sheaf.H ((schemeModulesToAbelianSheaves X).obj V) 0 ≃ₗ[k] (η → k) := by
  letI := schemeModuleCohomologyModule p V 0
  letI := schemeGlobalSectionsModuleOfMorphism p V
  letI := schemeGlobalSectionsModuleOfMorphism p (schemeTrivialBundle X η)
  exact (schemeModuleCohomologyEquiv₀ p V).trans
    ((schemeGlobalSectionsIso p t).symm.trans (properTrivialCoordinatesEquiv p η))

/-- The matrix recovered from the sheaf morphism also describes its actual
cohomology map in the canonical degree-zero coordinates. -/
theorem properTrivializedH0Coordinates_constantMatrix [DecidableEq ι]
    (x : Sheaf.H ((schemeModulesToAbelianSheaves X).obj W₀) 0) :
    properTrivializedH0Coordinates p κ e
      (schemeModuleCohomologyMap p (schemeTrivializedConstantMatrix p e₀ e C) 0 x) =
      Matrix.mulVecLin C (properTrivializedH0Coordinates p ι e₀ x) := by
  change properTrivialCoordinates p κ
    (e.inv.val.app (op ⊤) (schemeModuleCohomologyEquiv₀ p W
      (schemeModuleCohomologyMap p (schemeTrivializedConstantMatrix p e₀ e C) 0 x))) =
    Matrix.mulVecLin C (properTrivialCoordinates p ι
      (e₀.inv.val.app (op ⊤) (schemeModuleCohomologyEquiv₀ p W₀ x)))
  rw [schemeModuleCohomologyEquiv₀_natural]
  have he : schemeTrivializedConstantMatrix p e₀ e C ≫ e.inv =
      e₀.inv ≫ schemeConstantMatrix p C := by
    simp [schemeTrivializedConstantMatrix]
  change properTrivialCoordinates p κ
    (((schemeTrivializedConstantMatrix p e₀ e C ≫ e.inv).val.app (op ⊤))
      (schemeModuleCohomologyEquiv₀ p W₀ x)) = _
  rw [he]
  exact properTrivialCoordinates_constantMatrix p C _

/-- The actual coefficient matrix and actual cohomology map have equal
image dimensions; the equality comes from constructed coordinate equivalences. -/
theorem schemeTrivializedConstantMatrix_H0_finrank [DecidableEq ι] :
    letI := schemeModuleCohomologyModule p W₀ 0
    letI := schemeModuleCohomologyModule p W 0
    Module.finrank k (schemeModuleCohomologyMap p
      (schemeTrivializedConstantMatrix p e₀ e C) 0).range =
      Module.finrank k (Matrix.mulVecLin C).range := by
  let := schemeModuleCohomologyModule p W₀ 0
  let := schemeModuleCohomologyModule p W 0
  let f := schemeModuleCohomologyMap p (schemeTrivializedConstantMatrix p e₀ e C) 0
  let c₀ := properTrivializedH0Coordinates p ι e₀
  let c := properTrivializedH0Coordinates p κ e
  have hc : c.toLinearMap.comp f = (Matrix.mulVecLin C).comp c₀.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact properTrivializedH0Coordinates_constantMatrix p e₀ e C x
  have hr := congrArg LinearMap.range hc
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ c₀.range] at hr
  rw [← hr, LinearEquiv.finrank_map_eq]

end Normalizer
