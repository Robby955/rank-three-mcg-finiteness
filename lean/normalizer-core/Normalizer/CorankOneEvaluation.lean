import Normalizer.SectionWedgeQuotient
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The exact evaluation sequence of n fiberwise independent sections in rank n+1. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits

universe u
variable {X : Scheme.{u}} (G : X.Modules) {n : ℕ} (s : Fin n → Γ(G, ⊤))
  {J : Type u} [Fintype J] (j : J ≃ Fin n)

local notation "ev" => schemeSectionFrameMap G J (fun a => s (j a))
local notation "q" => schemeSectionWedgeMap G s

/-- The two morphisms are evaluation on the given sections and exterior multiplication by them. -/
def schemeCorankOneEvaluationComplex : ShortComplex X.Modules :=
  ShortComplex.mk ev q (schemeSectionFrameMap_comp_wedge G s j)

private theorem frameStalk_injective (x : X)
    (h : LinearIndependent (X.presheaf.stalk x) (fun i => G.presheaf.germ ⊤ x trivial (s i))) :
    Function.Injective (schemeModuleStalkMap ev x) := by
  classical
  have hi := linearIndependent_iff_injective_fintypeLinearCombination.mp (h.comp j j.injective)
  apply (Function.Injective.of_comp_iff' _ (schemeTrivialStalkEquiv X J x).bijective).mp
  intro a b hab
  apply hi
  exact ((schemeSectionFrameMap_stalk G J _ x a).symm.trans hab).trans
    (schemeSectionFrameMap_stalk G J _ x b)

/-- The three stalk conditions for exactness follow from independence in the residue field. -/
theorem schemeCorankOneEvaluation_stalk (x : X) {I : Type u} [Fintype I]
    (k : I ≃ Fin (n+1)) {U : X.Opens} (e : (schemeTrivialBundle X I).over U ≅ G.over U)
    (hx : x ∈ U)
    (h : LinearIndependent (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (fun i l => IsLocalRing.residue _ ((schemeLocalFrameStalkBasis k e x hx).repr
        (G.presheaf.germ ⊤ x trivial (s i)) l))) :
    Function.Injective (schemeModuleStalkMap ev x) ∧
      Function.Surjective (schemeModuleStalkMap q x) ∧
      (schemeModuleStalkMap q x).ker = (schemeModuleStalkMap ev x).range := by
  let v := fun i => G.presheaf.germ ⊤ x trivial (s i)
  obtain ⟨b, hb⟩ := exists_basis_with_tail_of_residue_independent
    (schemeLocalFrameStalkBasis k e x hx) v h
  have hv : (fun i : Fin n => b i.succ) = v := funext hb
  have hc := (schemeExteriorStalkComparison_bijective_of_chart k e hx).injective
  refine ⟨frameStalk_injective G s j x ?_, ?_, ?_⟩
  · change LinearIndependent _ v
    rw [← hv]
    exact b.linearIndependent.comp Fin.succ (Fin.succ_injective _)
  · intro w
    obtain ⟨t, ht⟩ := corankOneWedge_surjective b (schemeExteriorStalkComparison G (n+1) x w)
    rw [hv] at ht
    exact ⟨t, hc ((schemeSectionWedgeMap_stalk G s x t).trans ht)⟩
  · rw [schemeSectionFrameMap_stalk_range]
    change _ = Submodule.span _ (Set.range v)
    rw [← hv, ← corankOneWedge_ker b]
    ext t
    change schemeModuleStalkMap q x t = 0 ↔ corankOneWedge _ t = 0
    rw [hv, ← schemeSectionWedgeMap_stalk G s x t]
    exact ⟨fun ht => ht ▸ map_zero _, fun ht => hc (ht.trans (map_zero _).symm)⟩

/-- In rank n+1, fiberwise independence makes the actual evaluation complex short exact,
with the determinant line as its quotient. -/
theorem schemeCorankOneEvaluation_shortExact {I : Type u} [Fintype I] (k : I ≃ Fin (n+1))
    (h : ∀ x : X, ∃ (U : X.Opens) (hx : x ∈ U)
      (e : (schemeTrivialBundle X I).over U ≅ G.over U),
      LinearIndependent (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (fun i l => IsLocalRing.residue _ ((schemeLocalFrameStalkBasis k e x hx).repr
          (G.presheaf.germ ⊤ x trivial (s i)) l))) :
    (schemeCorankOneEvaluationComplex G s j).ShortExact := by
  choose U hx e hind using h
  have H := fun x => schemeCorankOneEvaluation_stalk G s j x k (e x) (hx x) (hind x)
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have (x : X) : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (F.map ev).hom) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (H x).1
  have hmono : Mono (F.map ev) := TopCat.Presheaf.mono_of_stalk_mono _
  have : Mono ev := F.mono_of_mono_map hmono
  let z := schemeSectionFrameMap_comp_wedge G s j
  let c := sheafCokernelComparisonIso ev q z (fun x => (H x).2.1) (fun x => (H x).2.2)
  have hc : cokernel.π ev ≫ c.hom = q := cokernel.π_desc ev q z
  let a : ShortComplex.cokernelSequence ev ≅ schemeCorankOneEvaluationComplex G s j :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) c (by simp [schemeCorankOneEvaluationComplex])
      (by simpa [schemeCorankOneEvaluationComplex] using hc.symm)
  apply ShortComplex.shortExact_of_iso a
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact ev)
    (inferInstanceAs (Mono ev)) (inferInstanceAs (Epi (cokernel.π ev)))

end Normalizer
