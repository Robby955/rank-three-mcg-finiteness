import Normalizer.TrivialQuotientSplitting
import Normalizer.FullRankEvaluation
import Normalizer.PositiveGenusGonality

/-! Section-count equality splits the positive-line extension in the genus-five (2,11) branch. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasBinaryBiproducts.of_hasBinaryProducts

universe u
private theorem lift_section_of_shortExact {Y : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} Y}
    (T : ShortComplex (SheafOfModules.{u} R)) (hT : T.ShortExact) (V)
    (t : T.X₂.val.obj V) (ht : T.g.val.app V t = 0) : ∃ z, T.f.val.app V z = t := by
  have hx := hT.exact.map_of_mono_of_preservesKernel
    (SheafOfModules.evaluation R V) hT.mono_f inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).mp hx t ht

variable {X : Scheme.{u}} {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
  (S : ShortComplex X.Modules) (hS : S.ShortExact)

include hS in
/-- Finite spaces of global sections at the two ends of a short exact sequence
bound the dimension of the section space of the middle term. -/
theorem schemeGlobalSections_shortExact_finrank_le
    (hA : letI := schemeGlobalSectionsModuleOfMorphism p S.X₁; Module.Finite K Γ(S.X₁, ⊤))
    (hC : letI := schemeGlobalSectionsModuleOfMorphism p S.X₃; Module.Finite K Γ(S.X₃, ⊤)) :
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₁
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₂
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₃
    Module.Finite K Γ(S.X₂, ⊤) ∧
      Module.finrank K Γ(S.X₂, ⊤) ≤ Module.finrank K Γ(S.X₁, ⊤) + Module.finrank K Γ(S.X₃, ⊤) := by
  let := schemeGlobalSectionsModuleOfMorphism p S.X₁
  let := schemeGlobalSectionsModuleOfMorphism p S.X₂
  let := schemeGlobalSectionsModuleOfMorphism p S.X₃
  let f := schemeGlobalSectionsMap p S.f
  let g := schemeGlobalSectionsMap p S.g
  have he : g.ker = f.range := by
    ext t
    constructor
    · exact lift_section_of_shortExact (R := X.ringCatSheaf) S hS (op ⊤) t
    · rintro ⟨z, rfl⟩
      exact congrArg (fun q : S.X₁ ⟶ S.X₃ => q.val.app (op ⊤) z) S.zero
  have hB : Module.Finite K Γ(S.X₂, ⊤) := by
    refine ⟨(⊤ : Submodule K Γ(S.X₂, ⊤)).fg_of_fg_map_of_fg_inf_ker g (IsNoetherian.noetherian _) ?_⟩
    rw [top_inf_eq, he]
    exact Submodule.fg_range f
  refine ⟨hB, ?_⟩
  have hr := g.finrank_range_add_finrank_ker
  rw [he] at hr
  have hf := f.finrank_range_le
  have hg := Submodule.finrank_le g.range
  omega

variable [IsIntegral X] [IsAlgClosed K] [IsProper p] [Smooth p]
  (dimX : topologicalKrullDim X ≤ 1)
  {I : Type u} [Fintype I] {n : ℕ} (k : I ≃ Fin (n + 1))
  (chartsJ : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ S.X₁.over U))
  (chartsQ : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((schemeTrivialBundle X I).over U ≅ S.X₃.over U))
  (boundQ : schemeSaturatedLineDegreesNonpositive p S.X₃)

include hS k dimX chartsJ chartsQ boundQ in
/-- If a line contributes at most one section and the total has at least
one more section than the quotient rank, the quotient has a global frame,
its frame lifts, and the extension splits. -/
theorem properSmoothCurve_positiveLine_extension_splits
    (hJ : letI := schemeGlobalSectionsModuleOfMorphism p S.X₁; Module.finrank K Γ(S.X₁, ⊤) ≤ 1)
    (hG : letI := schemeGlobalSectionsModuleOfMorphism p S.X₂; n + 2 ≤ Module.finrank K Γ(S.X₂, ⊤)) :
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₁
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₃
    Module.finrank K Γ(S.X₁, ⊤) = 1 ∧ Module.finrank K Γ(S.X₃, ⊤) = n + 1 ∧
      Nonempty (schemeTrivialBundle X I ≅ S.X₃) ∧ Nonempty S.Splitting ∧
      Nonempty (S.X₂ ≅ S.X₁ ⊞ schemeTrivialBundle X I) := by
  classical
  let := schemeGlobalSectionsModuleOfMorphism p S.X₁
  let := schemeGlobalSectionsModuleOfMorphism p S.X₂
  let := schemeGlobalSectionsModuleOfMorphism p S.X₃
  obtain ⟨hQfin, hQle⟩ := properSmoothCurve_globalSections_finrank_le_of_line_degree_bound
    p S.X₃ k dimX chartsQ boundQ
  have hJfin := properCurve_lineSections_finite_of_lineCharts S.X₁ p chartsJ dimX
  obtain ⟨_, hsum⟩ := schemeGlobalSections_shortExact_finrank_le p S hS hJfin hQfin
  have hQ : Module.finrank K Γ(S.X₃, ⊤) = n + 1 := by omega
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank hQ.ge
  have := properSmoothCurve_fullRankEvaluation_isIso_of_line_degree_bound p S.X₃ k dimX
    chartsQ boundQ (s ∘ k) (hs.comp k k.injective)
  let e := asIso (schemeSectionFrameMap S.X₃ I (s ∘ k))
  have hc : Module.finrank K Γ(S.X₂, ⊤) = Module.finrank K Γ(S.X₁, ⊤) + Fintype.card I := by
    rw [Fintype.card_congr k, Fintype.card_fin]
    omega
  let split := properScheme_trivialQuotientSplitting_of_section_count S hS e p hc
  exact ⟨by omega, hQ, ⟨e⟩, ⟨split⟩,
    ⟨split.isoBinaryBiproduct ≪≫ biprod.mapIso (Iso.refl _) e.symm⟩⟩

include hS k dimX chartsJ chartsQ boundQ in
/-- On a positive-genus curve, the degree-one bound on the kernel line
supplies the necessary bound on its sections. -/
theorem properSmoothCurve_degreeOne_extension_splits_of_positiveGenus
    (hg : Nontrivial (Sheaf.H ((schemeModulesToAbelianSheaves X).obj (SheafOfModules.unit X.ringCatSheaf)) 1))
    (hdeg : schemeCohomologicalLineDegree p S.X₁ ≤ 1)
    (hG : letI := schemeGlobalSectionsModuleOfMorphism p S.X₂; n + 2 ≤ Module.finrank K Γ(S.X₂, ⊤)) :
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₁
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₃
    Module.finrank K Γ(S.X₁, ⊤) = 1 ∧ Module.finrank K Γ(S.X₃, ⊤) = n + 1 ∧
      Nonempty (schemeTrivialBundle X I ≅ S.X₃) ∧ Nonempty S.Splitting ∧
      Nonempty (S.X₂ ≅ S.X₁ ⊞ schemeTrivialBundle X I) :=
  properSmoothCurve_positiveLine_extension_splits p S hS dimX k chartsJ chartsQ boundQ
    (properSmoothCurve_degreeOne_lineSections_finrank_le_one_of_positiveGenus S.X₁ chartsJ p dimX hg hdeg) hG

include hS k dimX chartsQ boundQ in
/-- If the positive-rank kernel has nonzero determinant degree and both ends
satisfy the saturated-line degree bound, the extension has strictly fewer
global sections than the sum of the ranks. -/
theorem properSmoothCurve_extension_section_count_lt_rank_sum
    {J : Type u} [Fintype J] {m : ℕ} (j : J ≃ Fin (m + 1))
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X J).over U ≅ S.X₁.over U))
    (bound : schemeSaturatedLineDegreesNonpositive p S.X₁)
    (hdet : schemeCohomologicalLineDegree p (schemeExteriorSheaf S.X₁ (m + 1)) ≠ 0) :
    letI := schemeGlobalSectionsModuleOfMorphism p S.X₂
    Module.Finite K Γ(S.X₂, ⊤) ∧ Module.finrank K Γ(S.X₂, ⊤) < (m + 1) + (n + 1) := by
  let := schemeGlobalSectionsModuleOfMorphism p S.X₁
  let := schemeGlobalSectionsModuleOfMorphism p S.X₂
  let := schemeGlobalSectionsModuleOfMorphism p S.X₃
  obtain ⟨hQfin, hQle⟩ := properSmoothCurve_globalSections_finrank_le_of_line_degree_bound
    p S.X₃ k dimX chartsQ boundQ
  have hJfin := (properSmoothCurve_globalSections_finrank_le_of_line_degree_bound
    p S.X₁ j dimX charts bound).1
  have hJ := properSmoothCurve_globalSections_finrank_lt_of_det_degree_ne_zero
    p S.X₁ j dimX charts bound hdet
  obtain ⟨hf, hs⟩ := schemeGlobalSections_shortExact_finrank_le p S hS hJfin hQfin
  exact ⟨hf, by omega⟩

end Normalizer
