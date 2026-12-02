import Normalizer.SmallPoleDivisors
import Normalizer.ConstantMatrixH0
import Normalizer.ProperLineSectionsFinite

/-! Constant subbundles in the kernel of a projected map from a finite frame. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
universe u
variable {X : Scheme.{u}} {k : Type u} [Field k]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- A map out of a trivial bundle is determined by its action on global sections:
each local frame vector restricts from the global frame. -/
theorem schemeTrivialBundle_hom_ext_global {H : X.Modules} (a b : schemeTrivialBundle X ι ⟶ H)
    (h : ∀ t : Γ(schemeTrivialBundle X ι, ⊤), a.app ⊤ t = b.app ⊤ t) : a = b := by
  classical
  have hframe (V : X.Opens) (i : ι) :
      a.val.app (op V) (schemeTrivialSection X ι V i) =
        b.val.app (op V) (schemeTrivialSection X ι V i) := by
    have hres (m : schemeTrivialBundle X ι ⟶ H) :=
      PresheafOfModules.naturality_apply m.val (homOfLE (show V ≤ ⊤ from le_top)).op
        (schemeTrivialSection X ι ⊤ i)
    rw [← schemeTrivialSection_restrict (X := X) ι (show V ≤ ⊤ from le_top) i]
    exact (hres a).trans ((congrArg (H.presheaf.map (homOfLE le_top).op) (h _)).trans (hres b).symm)
  ext V t
  change a.val.app (op V) t = b.val.app (op V) t
  rw [← schemeTrivialSection_expansion X ι V t]
  simp only [map_sum, map_smul, hframe]

variable [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsAlgClosed k] [IsProper p]

private theorem constantLinearMap_coordinates [DecidableEq ι]
    (A : (ι → k) →ₗ[k] (κ → k)) (t : Γ(schemeTrivialBundle X ι, ⊤)) :
    properTrivialCoordinates p κ ((schemeConstantMatrix p (LinearMap.toMatrix' A)).app ⊤ t) =
      A (properTrivialCoordinates p ι t) := by
  have h := properTrivialCoordinates_constantMatrix p (LinearMap.toMatrix' A) t
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix'] at h
  exact h

private theorem split_frame_in_linear_kernel {V : Type u} [AddCommGroup V] [Module k V]
    (φ : (κ → k) →ₗ[k] V) (hn : Fintype.card ι ≤ Module.finrank k φ.ker) :
    ∃ (j₀ : schemeTrivialBundle X ι ⟶ schemeTrivialBundle X κ)
      (r : schemeTrivialBundle X κ ⟶ schemeTrivialBundle X ι), j₀ ≫ r = 𝟙 _ ∧
      ∀ t, φ (properTrivialCoordinates p κ (j₀.app ⊤ t)) = 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    hn
  let A := Fintype.linearCombination k (fun i : ι => v (Fintype.equivFin ι i))
  have hinj : Function.Injective A := linearIndependent_iff_injective_fintypeLinearCombination.mp
    (hv.comp (Fintype.equivFin ι) (Fintype.equivFin ι).injective)
  let B := φ.ker.subtype.comp A
  have hB : Function.Injective B := Subtype.val_injective.comp hinj
  let j₀ := schemeConstantMatrix p (LinearMap.toMatrix' B)
  let r := schemeConstantMatrix p (LinearMap.toMatrix' B.leftInverse)
  refine ⟨j₀, r, schemeTrivialBundle_hom_ext_global _ _ (fun t => ?_),
    fun t => ?_⟩
  · apply (properTrivialCoordinates_injective p ι)
    change properTrivialCoordinates p ι (r.app ⊤ (j₀.app ⊤ t)) = properTrivialCoordinates p ι t
    rw [constantLinearMap_coordinates p B.leftInverse, constantLinearMap_coordinates p B]
    exact B.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hB) _
  · rw [constantLinearMap_coordinates p B]
    exact (A _).property

/-- A scalar matrix kills a split trivial subbundle of each rank bounded by
its nullity. Both the left inverse and the zero composite are sheaf maps. -/
theorem schemeConstantMatrix_exists_split_kernel {τ : Type u} [Fintype τ]
    (C : Matrix τ κ k) (hn : Fintype.card ι ≤ Module.finrank k (Matrix.mulVecLin C).ker) :
    ∃ (a : schemeTrivialBundle X ι ⟶ schemeTrivialBundle X κ)
      (b : schemeTrivialBundle X κ ⟶ schemeTrivialBundle X ι),
        a ≫ b = 𝟙 _ ∧ a ≫ schemeConstantMatrix p C = 0 := by
  classical
  obtain ⟨a, b, hab, hz⟩ := split_frame_in_linear_kernel p (Matrix.mulVecLin C) hn
  refine ⟨a, b, hab, schemeTrivialBundle_hom_ext_global _ _ (fun t => ?_)⟩
  apply properTrivialCoordinates_injective p τ
  change properTrivialCoordinates p τ ((schemeConstantMatrix p C).val.app (op ⊤) (a.app ⊤ t)) =
    properTrivialCoordinates p τ 0
  rw [properTrivialCoordinates_constantMatrix, map_zero]
  exact hz t

/-- A map from a constant frame kills a split constant subbundle whenever the
target section dimension leaves enough room in the kernel. The retraction and
the vanishing are equalities of morphisms on the whole scheme. -/
theorem schemeTrivialBundle_exists_split_kernel {H : X.Modules} (q : schemeTrivialBundle X κ ⟶ H)
    (hfinite : letI := schemeGlobalSectionsModuleOfMorphism p H; Module.Finite k Γ(H, ⊤))
    (hdim : letI := schemeGlobalSectionsModuleOfMorphism p H
      Fintype.card ι + Module.finrank k Γ(H, ⊤) ≤ Fintype.card κ) :
    ∃ (j₀ : schemeTrivialBundle X ι ⟶ schemeTrivialBundle X κ)
      (r : schemeTrivialBundle X κ ⟶ schemeTrivialBundle X ι), j₀ ≫ r = 𝟙 _ ∧ j₀ ≫ q = 0 := by
  classical
  let := schemeGlobalSectionsModuleOfMorphism p H
  let := schemeGlobalSectionsModuleOfMorphism p (schemeTrivialBundle X κ)
  let := schemeGlobalSectionsModuleOfMorphism p (schemeTrivialBundle X ι)
  let φ := (schemeGlobalSectionsMap p q).comp (properTrivialCoordinatesEquiv p κ).symm.toLinearMap
  have hnull := φ.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hnull
  have hr := Submodule.finrank_le φ.range
  obtain ⟨j₀, r, hrj, hz⟩ := split_frame_in_linear_kernel p φ
    (show Fintype.card ι ≤ Module.finrank k φ.ker by omega)
  refine ⟨j₀, r, hrj, schemeTrivialBundle_hom_ext_global _ _ (fun t => ?_)⟩
  have h := hz t
  change q.app ⊤ ((properTrivialCoordinatesEquiv p κ).symm
    ((properTrivialCoordinatesEquiv p κ) (j₀.app ⊤ t))) = 0 at h
  rwa [LinearEquiv.symm_apply_apply] at h

/-- A projected map from a six-dimensional constant frame to a line of degree at
most two on the specified curve kills a split trivial subbundle of rank five. -/
theorem properSmoothCurve_projected_six_kills_five [Smooth p]
    (i : ι ≃ Fin 5) (j : κ ≃ Fin 6) {H : X.Modules} (q : schemeTrivialBundle X κ ⟶ H)
    (hlocal : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ H.over U))
    (hdim : topologicalKrullDim X ≤ 1) (hgon : schemeNoSmallPoleFunction p)
    (hdeg : schemeCohomologicalLineDegree p H ≤ 2) :
    ∃ (j₀ : schemeTrivialBundle X ι ⟶ schemeTrivialBundle X κ)
      (r : schemeTrivialBundle X κ ⟶ schemeTrivialBundle X ι), j₀ ≫ r = 𝟙 _ ∧ j₀ ≫ q = 0 := by
  apply schemeTrivialBundle_exists_split_kernel p q
    (properCurve_lineSections_finite_of_lineCharts H p hlocal hdim)
  let := schemeGlobalSectionsModuleOfMorphism p H
  have hd := properSmoothCurve_lineSections_finrank_le_one_of_small_degree H hlocal p hdim hgon hdeg
  simpa only [Fintype.card_congr i, Fintype.card_congr j, Fintype.card_fin] using
    (show 5 + Module.finrank k Γ(H, ⊤) ≤ 6 by omega)

end Normalizer
