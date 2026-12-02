import Normalizer.SmoothCurveAffineCover
import Normalizer.SectionZeroCokernel
import Normalizer.SectionZeroFinite
import Normalizer.SectionZeroIdealAffine
import Normalizer.GenericSections
import Normalizer.FiniteLineCharts

/-! Finite closed support of the quotient of a scalar inclusion of a line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- A line submodule of the structure sheaf on a proper integral curve has
quotient the structure module of a finite closed subscheme. -/
theorem properCurve_scalarMono_cokernel_finiteClosedStructure
    (p : X ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) (hL : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ L.over U))
    (φ : L ⟶ SheafOfModules.unit X.ringCatSheaf) [Mono φ] :
    ∃ (D : Scheme.{u}) (i : D ⟶ X), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
      Nonempty (cokernel φ ≅ (Scheme.Modules.pushforward i).obj
        (SheafOfModules.unit D.ringCatSheaf)) := by
  classical
  let := properScheme_isNoetherian_overField p
  obtain ⟨t, U, hU, ⟨e⟩⟩ := exists_finite_lineCharts L hL
  let I := schemeSectionZeroIdeal φ U e hU
  refine ⟨I.subscheme, I.subschemeι, inferInstance, ?_, ⟨schemeSectionZeroCokernelIso φ U e hU⟩⟩
  apply closedSubscheme_isFinite_of_genericPoint_not_mem p I.subschemeι hdim
  rw [Scheme.IdealSheafData.range_subschemeι]
  intro hx
  have hxU : genericPoint X ∈ iSup U := by rw [hU]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxU
  obtain ⟨V, hV, hη, hsub⟩ := exists_isAffineOpen_mem_and_subset hj
  let : Nonempty V := ⟨⟨genericPoint X, hη⟩⟩
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hη).mp hx
  rw [X.mem_zeroLocus_iff] at hz
  let s := moduleLineFrameAt L (e j) V hsub 1
  let r : Γ(X, V) := φ.val.app (op V) s
  have hr : r ∈ I.ideal ⟨V, hV⟩ := by
    change r ∈ (schemeSectionZeroIdeal φ U e hU).ideal ⟨V, hV⟩
    rw [schemeSectionZeroIdeal_ideal_of_le φ U e hU j _ hsub]
    exact ⟨s, rfl⟩
  apply hz r hr
  rw [X.mem_basicOpen r (genericPoint X) hη]
  apply isUnit_iff_ne_zero.mpr
  intro heq
  have hr0 : r = 0 := germ_injective_of_isIntegral X (genericPoint X) hη (by simpa using heq)
  have : Mono φ.mapPresheaf := (Scheme.Modules.toPresheaf X).map_mono φ
  have hinj := (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp
    ((NatTrans.mono_iff_mono_app φ.mapPresheaf).mp inferInstance (op V))
  have hs : s = 0 := hinj (by change φ.val.app (op V) s = φ.val.app (op V) 0; rw [map_zero]; exact hr0)
  have h10 : (1 : Γ(X, V)) = 0 := (moduleLineFrameAt L (e j) V hsub).map_eq_zero_iff.mp hs
  exact one_ne_zero h10

end Normalizer
