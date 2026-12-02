import Normalizer.OverSheafCohomology
import Normalizer.DiscreteSheafCohomology
import Mathlib.Topology.Sheaves.Flasque

/-! Actual higher cohomology of flasque abelian sheaves. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory Limits Opposite TopologicalSpace
universe u

variable {X : TopCat.{u}}

/-- Evaluation on represented free abelian sheaves respects restriction. -/
theorem freeAbelianSheafEvaluation_restrict
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) {U V : Opens X} (i : U ⟶ V)
    (f : (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
      (yoneda.obj V ⋙ AddCommGrpCat.free) ⟶ F) :
    (freeAbelianSheafEvaluation (Opens.grothendieckTopology X) U).homEquiv
      ((presheafToSheaf _ AddCommGrpCat).map
        (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) ≫ f) =
    F.obj.map i.op
      ((freeAbelianSheafEvaluation (Opens.grothendieckTopology X) V).homEquiv f) := by
  let J := Opens.grothendieckTopology X
  let a := Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free
  change f.hom.app (op U)
      ((sheafifyMap J a).app (op U)
        ((toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U)
          (FreeAbelianGroup.of (𝟙 U)))) = _
  rw [freeAbelianSheafEvaluation_apply, ← NatTrans.naturality_apply f.hom i.op]
  congr 1
  rw [← NatTrans.naturality_apply (toSheafify J (yoneda.obj V ⋙ AddCommGrpCat.free)) i.op]
  have h := congrArg (fun t => t.app (op U) (FreeAbelianGroup.of (𝟙 U)))
    (toSheafify_naturality J a)
  have h' := h.symm
  change (sheafifyMap J a).app (op U)
      ((toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U)
        (FreeAbelianGroup.of (𝟙 U))) =
    (toSheafify J (yoneda.obj V ⋙ AddCommGrpCat.free)).app (op U)
      (FreeAbelianGroup.map (fun g : U ⟶ U => g ≫ i) (FreeAbelianGroup.of (𝟙 U))) at h'
  rw [FreeAbelianGroup.map_of_apply, Category.id_comp] at h'
  change (sheafifyMap J a).app (op U)
      ((toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U)
        (FreeAbelianGroup.of (𝟙 U))) =
    (toSheafify J (yoneda.obj V ⋙ AddCommGrpCat.free)).app (op U)
      (FreeAbelianGroup.map (fun g : V ⟶ V => i ≫ g) (FreeAbelianGroup.of (𝟙 V)))
  rw [FreeAbelianGroup.map_of_apply, Category.comp_id]
  exact h'

/-- Every actual injective abelian sheaf is flasque. -/
theorem injectiveAbelianSheaf_isFlasque
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) [Injective F] : F.IsFlasque := by
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro s
  let J := Opens.grothendieckTopology X
  let a := Functor.whiskerRight (yoneda.map i.unop) AddCommGrpCat.free
  let q := (presheafToSheaf J AddCommGrpCat).map a
  have : Mono a := by
    dsimp [a]
    infer_instance
  have : Mono q := by
    dsimp [q]
    infer_instance
  let f := (freeAbelianSheafEvaluation J V.unop).homEquiv.symm s
  let g := Injective.factorThru f q
  refine ⟨(freeAbelianSheafEvaluation J U.unop).homEquiv g, ?_⟩
  have h := freeAbelianSheafEvaluation_restrict F i.unop g
  change (freeAbelianSheafEvaluation J V.unop).homEquiv (q ≫ g) =
    F.obj.map i ((freeAbelianSheafEvaluation J U.unop).homEquiv g) at h
  rw [← h]
  change (freeAbelianSheafEvaluation J V.unop).homEquiv
    (q ≫ Injective.factorThru f q) = s
  rw [Injective.comp_factorThru, Equiv.apply_symm_apply]

/-- A flasque actual abelian sheaf has vanishing first cohomology. -/
theorem flasqueAbelianSheaf_H1_subsingleton
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) [F.IsFlasque] :
    Subsingleton (Sheaf.H F 1) := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have : Epi (S.g.hom.app (op ⊤)) := TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
  have hsurj := (AddCommGrpCat.epi_iff_surjective (S.g.hom.app (op ⊤))).mp this
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS x
    (Abelian.Ext.eq_zero_of_injective _) (rfl : 0 + 1 = 1)
  obtain ⟨t, ht⟩ := hsurj (Sheaf.H.equiv₀ S.X₃ isTerminalTop y)
  let z := (Sheaf.H.equiv₀ S.X₂ isTerminalTop).symm t
  have hz : Sheaf.H.map S.g 0 z = y := by
    apply (Sheaf.H.equiv₀ S.X₃ isTerminalTop).injective
    rw [← Sheaf.H.equiv₀_naturality]
    simpa only [z, AddEquiv.apply_symm_apply] using ht
  rw [← hy, ← hz, Sheaf.H.map_apply, Abelian.Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Abelian.Ext.comp_zero]

/-- Every positive degree of actual flasque abelian-sheaf cohomology vanishes.
The proof uses the canonical injective embedding and its actual cokernel. -/
theorem flasqueAbelianSheaf_positiveCohomology_subsingleton
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) [F.IsFlasque] (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) := by
  induction n generalizing F with
  | zero => exact flasqueAbelianSheaf_H1_subsingleton F
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    have : S.X₂.IsFlasque := injectiveAbelianSheaf_isFlasque S.X₂
    have : S.X₃.IsFlasque := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
    have := ih S.X₃
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS x
      (Abelian.Ext.eq_zero_of_injective _) (rfl : (n + 1) + 1 = n + 1 + 1)
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [← hy, hy0, Abelian.Ext.zero_comp]

end Normalizer
