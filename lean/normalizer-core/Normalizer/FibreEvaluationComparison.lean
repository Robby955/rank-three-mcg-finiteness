import Normalizer.RelativeDegreeOneSection
import Mathlib.CategoryTheory.Adjunction.Additive

/-! The degree-zero base-change morphism and the relative evaluation on a fibre. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite
universe u
variable {X B T : Scheme.{u}} (π : X ⟶ B) (J : X.Modules) (g : T ⟶ B)

local notation "p₁" => pullback.fst π g
local notation "q" => pullback.snd π g

/-- The two pullbacks of the direct image to the base-changed total space. -/
def schemeEvaluationPullbackIso :
    (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward π).obj J)) ≅
      (Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J)) :=
  (Scheme.Modules.pullbackComp q g).app ((Scheme.Modules.pushforward π).obj J) ≪≫
    (Scheme.Modules.pullbackCongr (pullback.condition (f := π) (g := g)).symm).app ((Scheme.Modules.pushforward π).obj J) ≪≫
    (Scheme.Modules.pullbackComp p₁ π).symm.app ((Scheme.Modules.pushforward π).obj J)

/-- The canonical degree-zero base-change map. Its adjoint is the pullback
of the evaluation counit along the upper horizontal map of the square. -/
def schemeH0BaseChangeMap :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward π).obj J) ⟶
      (Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback p₁).obj J) :=
  (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
    ((schemeEvaluationPullbackIso π J g).hom ≫
      (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J))

/-- Pulling the comparison back along the fibre structure map and composing
with its counit recovers the pulled-back relative evaluation. -/
theorem schemeH0BaseChangeMap_evaluation :
    (Scheme.Modules.pullback q).map (schemeH0BaseChangeMap π J g) ≫
      schemeRelativeEvaluation q ((Scheme.Modules.pullback p₁).obj J) =
    (schemeEvaluationPullbackIso π J g).hom ≫
      (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J) := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).symm_apply_apply _

/-- The actual counit is nonzero on the base change precisely when its
canonical degree-zero base-change comparison is nonzero. -/
theorem schemePullback_relativeEvaluation_ne_zero_iff :
    (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J) ≠ 0 ↔
      schemeH0BaseChangeMap π J g ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    simp [schemeH0BaseChangeMap, h]
  · intro h
    have heq := schemeH0BaseChangeMap_evaluation π J g
    rw [h, Functor.map_zero, zero_comp] at heq
    exact (cancel_epi (schemeEvaluationPullbackIso π J g).hom).1 (by simpa using heq.symm)

/-- Surjectivity of the actual comparison on global sections is sufficient
whenever the base-changed sheaf has a nonzero section. -/
theorem schemePullback_relativeEvaluation_ne_zero_of_surjective_sections
    (surj : Function.Surjective ((schemeH0BaseChangeMap π J g).val.app (op ⊤)))
    (h : Nontrivial Γ((Scheme.Modules.pullback p₁).obj J, ⊤)) :
    (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J) ≠ 0 := by
  apply (schemePullback_relativeEvaluation_ne_zero_iff π J g).2
  intro hz
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ((Scheme.Modules.pullback p₁).obj J, ⊤))
  obtain ⟨t, ht⟩ := surj s
  rw [hz] at ht
  exact hs ht.symm

/-- A surjective H⁰ comparison with a nonzero space of sections makes the
actual pulled-back relative evaluation nonzero. -/
theorem schemePullback_relativeEvaluation_ne_zero_of_epi
    [Epi (schemeH0BaseChangeMap π J g)]
    (h : Nontrivial Γ((Scheme.Modules.pullback p₁).obj J, ⊤)) :
    (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J) ≠ 0 := by
  apply (schemePullback_relativeEvaluation_ne_zero_iff π J g).2
  intro hz
  let F := (Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback p₁).obj J)
  have hid : 𝟙 F = 0 := (IsZero.iff_id_eq_zero F).mp (IsZero.of_epi_eq_zero _ hz)
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ((Scheme.Modules.pullback p₁).obj J, ⊤))
  exact hs (congrArg (fun f : F ⟶ F => f.app ⊤ s) hid)

/-- For the actual geometric fibre, positive H⁰ and an epimorphic comparison
suffice for nonvanishing of the pulled-back counit. -/
theorem schemeGeometricFibre_relativeEvaluation_ne_zero_of_epi (b : B)
    [Epi (schemeH0BaseChangeMap π J (schemeGeometricPointAt B b))]
    (hpos : 0 < schemeGeometricFibreCohomologyDimension π J 0 b) :
    (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b))).map
      (schemeRelativeEvaluation π J) ≠ 0 := by
  let K := AlgebraicClosure (B.residueField b)
  let qb := schemeGeometricFibreMap π b
  let F := schemeGeometricFibreModule π J b
  let := schemeGlobalSectionsModuleOfMorphism qb F
  let := schemeModuleCohomologyModule qb F 0
  have hd : schemeGeometricFibreCohomologyDimension π J 0 b = Module.finrank K Γ(F, ⊤) :=
    (schemeModuleCohomologyEquiv₀ qb F).finrank_eq
  exact schemePullback_relativeEvaluation_ne_zero_of_epi π J _ (Module.nontrivial_of_finrank_pos (hd ▸ hpos))

private theorem sectionHom_globalOne {C : Scheme.{u}} {F : C.Modules}
    (k : SheafOfModules.unit C.ringCatSheaf ⟶ F) : schemeSectionHom F (k.val.app (op ⊤) (1 : Γ(C, ⊤))) = k := by
  apply F.unitHomEquiv.injective
  rw [schemeSectionHom, F.unitHomEquiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro U
  exact (F.unitHomEquiv k).property (homOfLE (show U.unop ≤ ⊤ from le_top)).op

/-- In any trivialization of its source, a nonzero pulled-back counit yields
a nonzero global section of the base-changed sheaf representing that counit. -/
theorem schemeH0BaseChangeMap_exists_section
    (e : SheafOfModules.unit (pullback π g).ringCatSheaf ≅
      (Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J)))
    (h : schemeH0BaseChangeMap π J g ≠ 0) :
    ∃ s : Γ((Scheme.Modules.pullback p₁).obj J, ⊤), s ≠ 0 ∧
      schemeSectionHom _ s = e.hom ≫ (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J) := by
  let k := e.hom ≫ (Scheme.Modules.pullback p₁).map (schemeRelativeEvaluation π J)
  have hk : k ≠ 0 := by
    intro hz
    apply (schemePullback_relativeEvaluation_ne_zero_iff π J g).2 h
    exact (cancel_epi e.hom).1 (by rw [comp_zero]; exact hz)
  refine ⟨k.val.app (op ⊤) (1 : Γ(pullback π g, ⊤)), ?_, sectionHom_globalOne k⟩
  intro hs
  apply hk
  calc
    k = schemeSectionHom _ (k.val.app (op ⊤) (1 : Γ(pullback π g, ⊤))) := (sectionHom_globalOne k).symm
    _ = schemeSectionHom _ 0 := by rw [hs]
    _ = 0 := sectionHom_globalOne 0

end Normalizer
