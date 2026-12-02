import Normalizer.RelativeHodgeSection
import Normalizer.BundlePushforwardChart
import Normalizer.ProperTrivialEvaluation
import Normalizer.KernelSaturation

/-! The saturated evaluation subsheaf in the square-endpoint pairing argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
variable {X : Scheme.{u}} [IsIntegral X] {F L : X.Modules} (f : F ⟶ L)
local notation "η" => genericPoint X
local notation "K" => X.functionField

/-- Span of the generic germs of global sections killed by the given sheaf map. -/
def schemeEndpointKernelSpan : Submodule K (F.presheaf.stalk η) :=
  Submodule.span K (Set.range (fun s : (f.val.app (op ⊤)).hom.ker => F.presheaf.germ ⊤ η trivial s.val))

/-- Saturated evaluation image of the global kernel sections, obtained by closing
their generic span in the original sheaf. -/
def schemeEndpointEvaluationImage : F.Submodule := schemeGenericSubspaceClosure F (schemeEndpointKernelSpan f)

theorem schemeEndpointKernelSpan_le :
    schemeEndpointKernelSpan f ≤ (schemeModuleStalkMap f η).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  change schemeModuleStalkMap f η (F.presheaf.germ ⊤ η trivial s.val) = 0
  rw [schemeModuleStalkMap_germ]
  exact (congrArg (L.presheaf.germ ⊤ η trivial) s.property).trans (map_zero _)

omit [IsIntegral X] in
private theorem lineBundleCharts (line : schemeLineCharts L) :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X (ULift.{u} (Fin 1))).over U ≅ L.over U) := by
  let I := ULift.{u} (Fin 1)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : schemeTrivialBundle X I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := line x
  exact ⟨U,hx,⟨(SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e ≪≫ b⟩⟩

/-- On every open the saturated evaluation image is contained in the actual
kernel, since a section of the target line is determined generically. -/
theorem schemeEndpointEvaluationImage_le_kernel (line : schemeLineCharts L) (U : X.Opens) :
    (schemeEndpointEvaluationImage f).obj (op U) ≤ (f.val.app (op U)).hom.ker := by
  intro s hs
  apply schemeBundle_sections_ext_generic L (lineBundleCharts line)
  intro h
  rw [map_zero]
  exact (schemeModuleStalkMap_germ f η U h s).symm.trans (schemeEndpointKernelSpan_le f (hs h))

/-- On global sections the inclusion is equality: saturation keeps every
kernel section and introduces no new sections outside the kernel. -/
theorem schemeEndpointEvaluationImage_top (line : schemeLineCharts L) :
    (schemeEndpointEvaluationImage f).obj (op ⊤) = (f.val.app (op ⊤)).hom.ker := by
  refine le_antisymm (schemeEndpointEvaluationImage_le_kernel f line ⊤) ?_
  intro s hs h
  exact Submodule.subset_span (Set.mem_range_self (⟨s,hs⟩ : (f.val.app (op ⊤)).hom.ker))

set_option backward.isDefEq.respectTransparency.types false in
omit [IsIntegral X] in
/-- Evaluation of the categorical sheaf kernel on any open gives the kernel
of the section map. -/
theorem schemeEndpointKernel_sections (U : X.Opens) :
    ((kernel.ι f).val.app (op U)).hom.range = (f.val.app (op U)).hom.ker := by
  let ev := SheafOfModules.evaluation.{u} X.ringCatSheaf (op U)
  let : ev.Additive := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits ev := SheafOfModules.Finite.evaluationPreservesFiniteLimits ..
  have mono : Mono (ShortComplex.kernelSequence f).f := inferInstanceAs (Mono (kernel.ι f))
  have exactness := (ShortComplex.kernelSequence_exact f).map_of_mono_of_preservesKernel ev mono inferInstance
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp exactness

set_option maxHeartbeats 900000 in
omit [IsIntegral X] in
/-- Taking the actual sheaf kernel commutes with passage to every stalk. -/
theorem schemeEndpointKernel_stalk (x : X) :
    (schemeModuleStalkMap (kernel.ι f) x).range = (schemeModuleStalkMap f x).ker := by
  let q := cokernel.π (kernel.ι f)
  let j := kernelCokernelToTarget f
  have _ : Mono j := kernelCokernelToTarget_mono f
  have fac (v : F.presheaf.stalk x) :
      schemeModuleStalkMap j x (schemeModuleStalkMap q x v) = schemeModuleStalkMap f x v := by
    obtain ⟨U,hx,s,rfl⟩ := F.presheaf.exists_germ_eq v
    rw [schemeModuleStalkMap_germ, schemeModuleStalkMap_germ, schemeModuleStalkMap_germ]
    exact congrArg (L.presheaf.germ U x hx) (congrArg (fun a : F ⟶ L => a.app U s)
      (kernelCokernelToTarget_projection f))
  rw [← sheaf_cokernel_stalk_ker_eq_range]
  ext v
  change schemeModuleStalkMap q x v = 0 ↔ _
  rw [← (schemeModuleStalkMap_injective j x).eq_iff, map_zero, fac]
  rfl

/-- The generic sections span its whole generic fibre and its quotient is
torsion-free in every stalk. -/
theorem schemeEndpointEvaluationImage_saturated :
    (schemeModuleStalkMap (schemeEndpointEvaluationImage f).ι η).range = schemeEndpointKernelSpan f ∧
    ∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x)
      ((Scheme.Modules.presheaf (cokernel (schemeEndpointEvaluationImage f).ι)).stalk x) :=
  ⟨schemeGenericSubspaceClosure_generic_range F _, schemeGenericSubspaceClosure_quotient_torsionFree F _⟩

/-- A nonzero bundle morphism to a line has surjective generic fibre. -/
theorem schemeEndpoint_genericSurjective (line : schemeLineCharts L) (ne : f ≠ 0) :
    Function.Surjective (schemeModuleStalkMap f η) := by
  have hr : Module.finrank K (L.presheaf.stalk η) = 1 := schemeGenericBundleRank_eq_one_of_lineCharts L line
  let _ := isSimpleModule_iff_finrank_eq_one.mpr hr
  exact LinearMap.surjective_of_ne_zero (fun h => ne (schemeModuleHom_eq_zero_of_genericStalk_eq_zero
    (lineBundleCharts line) f h))

/-- The kernel has generic corank one. The saturated evaluation image has
generic dimension bounded by that of this kernel. -/
theorem schemeEndpointEvaluationImage_corank (line : schemeLineCharts L) (ne : f ≠ 0)
    [Module.Finite K (F.presheaf.stalk η)] :
    Module.finrank K (schemeModuleStalkMap f η).ker + 1 = schemeGenericBundleRank F ∧
      schemeGenericBundleRank (schemeEndpointEvaluationImage f).toSheafOfModules + 1 ≤
        schemeGenericBundleRank F := by
  have surj := schemeEndpoint_genericSurjective f line ne
  have hr : Module.finrank K (L.presheaf.stalk η) = 1 := schemeGenericBundleRank_eq_one_of_lineCharts L line
  have add := LinearMap.finrank_range_add_finrank_ker (schemeModuleStalkMap f η)
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, hr, Nat.add_comm] at add
  refine ⟨add, ?_⟩
  have inj := schemeSubmoduleStalk_injective F (schemeEndpointEvaluationImage f) η
  have rank := LinearMap.finrank_range_of_inj inj
  rw [(schemeEndpointEvaluationImage_saturated f).1] at rank
  change Module.finrank K _ + 1 ≤ Module.finrank K (F.presheaf.stalk η)
  rw [← rank, ← add]
  exact Nat.add_le_add_right (Submodule.finrank_mono (schemeEndpointKernelSpan_le f)) 1

/-- The categorical kernel bundle itself has generic corank one. -/
theorem schemeEndpointKernel_rank (line : schemeLineCharts L) (ne : f ≠ 0)
    [Module.Finite K (F.presheaf.stalk η)] :
    schemeGenericBundleRank (kernel f) + 1 = schemeGenericBundleRank F := by
  have rank := (schemeEndpointEvaluationImage_corank f line ne).1
  rwa [← schemeEndpointKernel_stalk, LinearMap.finrank_range_of_inj
    (schemeModuleStalkMap_injective (kernel.ι f) η)] at rank

/-- At corank one the saturated evaluation image coincides with the actual
kernel on every open, including at the zeros of the original morphism. -/
theorem schemeEndpointEvaluationImage_eq_kernel_of_corank_one
    (line : schemeLineCharts L) (ne : f ≠ 0) [Module.Finite K (F.presheaf.stalk η)]
    (hc : schemeGenericBundleRank (schemeEndpointEvaluationImage f).toSheafOfModules + 1 =
      schemeGenericBundleRank F) (U : X.Opens) :
    (schemeEndpointEvaluationImage f).obj (op U) = (f.val.app (op U)).hom.ker := by
  have dims := LinearMap.finrank_range_of_inj
    (schemeSubmoduleStalk_injective F (schemeEndpointEvaluationImage f) η)
  rw [(schemeEndpointEvaluationImage_saturated f).1] at dims
  have span_eq : schemeEndpointKernelSpan f = (schemeModuleStalkMap f η).ker := by
    apply Submodule.eq_of_le_of_finrank_eq (schemeEndpointKernelSpan_le f)
    exact dims.trans (Nat.add_right_cancel (hc.trans (schemeEndpointEvaluationImage_corank f line ne).1.symm))
  refine le_antisymm (schemeEndpointEvaluationImage_le_kernel f line U) ?_
  intro s hs hη
  change F.presheaf.germ U η hη s ∈ schemeEndpointKernelSpan f
  rw [span_eq, LinearMap.mem_ker, schemeModuleStalkMap_germ]
  exact (congrArg (L.presheaf.germ U η hη) hs).trans (map_zero _)

variable {k : Type u} [Field k] (π : X ⟶ Spec (.of k))

/-- The H⁰ deficit of the actual saturated evaluation image equals the rank of
the original map on global sections. No surjectivity on sections is required. -/
theorem schemeEndpointEvaluationImage_deficit (line : schemeLineCharts L) :
    let A := (schemeEndpointEvaluationImage f).toSheafOfModules
    letI := schemeGlobalSectionsModuleOfMorphism π A
    letI := schemeGlobalSectionsModuleOfMorphism π F
    letI := schemeGlobalSectionsModuleOfMorphism π L
    Module.Finite k Γ(F,⊤) →
      Module.finrank k Γ(A,⊤) + Module.finrank k (schemeGlobalSectionsMap π f).range = Module.finrank k Γ(F,⊤) := by
  intro A
  let _ := schemeGlobalSectionsModuleOfMorphism π A
  let _ := schemeGlobalSectionsModuleOfMorphism π F
  let _ := schemeGlobalSectionsModuleOfMorphism π L
  intro finite
  let m := schemeGlobalSectionsMap π f
  let i := schemeGlobalSectionsMap π (schemeEndpointEvaluationImage f).ι
  have inj : Function.Injective i := Subtype.val_injective
  have im : i.range = m.ker := by
    ext s
    constructor
    · rintro ⟨t,rfl⟩
      exact (schemeEndpointEvaluationImage_le_kernel f line ⊤) t.property
    · intro h
      have mem : s ∈ (schemeEndpointEvaluationImage f).obj (op ⊤) := by
        rw [schemeEndpointEvaluationImage_top f line]
        exact h
      exact ⟨⟨s,mem⟩,rfl⟩
  have dim := LinearMap.finrank_range_of_inj inj
  rw [im] at dim
  exact (congrArg (· + Module.finrank k m.range) dim.symm).trans
    ((Nat.add_comm ..).trans (LinearMap.finrank_range_add_finrank_ker m))

end Normalizer
