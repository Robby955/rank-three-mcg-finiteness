import Normalizer.LineMorphismZeroPullback
import Normalizer.RelativeHodgeSection

/-! Right exact pullback and the left endpoint of a line modification on an integral fibre. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {X Y : Scheme.{u}} {A L : X.Modules}

/-- The zero morphism of line bundles cuts out the entire scheme. -/
theorem schemeLineMorphismZeroIdeal_zero [IsNoetherian X]
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) :
    schemeLineMorphismZeroIdeal (0 : A ⟶ L) hA hL = ⊥ := by
  have localEq (x : X) : ∃ V : X.affineOpens, x ∈ V.1 ∧
      (schemeLineMorphismZeroIdeal (0 : A ⟶ L) hA hL).ideal V = (⊥ : X.IdealSheafData).ideal V := by
    obtain ⟨U,hxU,⟨a⟩⟩ := hA x
    obtain ⟨W,hxW,⟨b⟩⟩ := hL x
    obtain ⟨V,hV,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) (show x ∈ U ⊓ W from ⟨hxU,hxW⟩)
    let T : X.affineOpens := ⟨V,hV⟩
    refine ⟨T,hx,?_⟩
    rw [schemeLineMorphismZeroIdeal_ideal_eq_span _ hA hL T
      (schemeLineChartRestrict (hsub.trans inf_le_left) a) (schemeLineChartRestrict (hsub.trans inf_le_right) b)]
    simp [schemeLineMorphismCoefficient]
  choose V hV he using localEq
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hV x⟩) he

/-- A line morphism which is nonzero anywhere on an integral scheme is injective. -/
theorem schemeLineMorphism_mono_of_ne_zero [IsIntegral X] (f : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) (hf : f ≠ 0) : Mono f := by
  let I := ULift.{u} (Fin 1)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : schemeTrivialBundle X I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  apply (schemeLineToBundle_mono_and_genericRank hA (ι := I) _ f hf).1
  intro x
  obtain ⟨U,hx,⟨d⟩⟩ := hL x
  exact ⟨U,hx,⟨(SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e ≪≫ d⟩⟩

/-- On an integral test scheme meeting the complement of the zero locus, the pullback of
a line morphism is monic. The test morphism need not be flat. -/
theorem schemePullback_lineMorphism_mono_of_outside [IsNoetherian X] [IsNoetherian Y] [IsIntegral Y]
    (i : Y ⟶ X) (f : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L)
    (outside : ∃ y : Y, i y ∉ (schemeLineMorphismZeroIdeal f hA hL).support) :
    Mono ((Scheme.Modules.pullback i).map f) := by
  let hA' := schemePullback_lineCharts i A hA
  let hL' := schemePullback_lineCharts i L hL
  apply schemeLineMorphism_mono_of_ne_zero _ hA' hL'
  intro hz
  have eq := schemeLineMorphismZeroIdeal_comap i f hA hL
  rw [hz, schemeLineMorphismZeroIdeal_zero] at eq
  obtain ⟨y,hy⟩ := outside
  apply hy
  change y ∈ (schemeLineMorphismZeroIdeal f hA hL).support.preimage i.continuous
  rw [← Scheme.IdealSheafData.support_comap, eq]
  simp only [Scheme.IdealSheafData.support_bot]
  trivial

/-- Pullback preserves the middle and right of a right exact sequence of module sheaves.
Injectivity of the pulled-back first map makes the resulting sequence short exact. -/
theorem schemePullback_shortExact_of_mono (S : ShortComplex X.Modules) (hS : S.Exact) [Epi S.g]
    (i : Y ⟶ X) (hi : Mono ((Scheme.Modules.pullback i).map S.f)) :
    (S.map (Scheme.Modules.pullback i)).ShortExact := by
  let F := Scheme.Modules.pullback i
  exact { exact := hS.map_of_epi_of_preservesCokernel F inferInstance inferInstance
          mono_f := hi
          epi_g := inferInstanceAs (Epi (F.map S.g)) }

/-- The actual cokernel sequence remains short exact after integral base change meeting
the complement of the line morphism's zero scheme. -/
theorem schemeLineCokernelSequence_pullback_shortExact [IsNoetherian X] [IsNoetherian Y] [IsIntegral Y]
    (i : Y ⟶ X) (f : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L)
    (outside : ∃ y : Y, i y ∉ (schemeLineMorphismZeroIdeal f hA hL).support) :
    ((ShortComplex.cokernelSequence f).map (Scheme.Modules.pullback i)).ShortExact := by
  exact schemePullback_shortExact_of_mono _ (ShortComplex.cokernelSequence_exact f) i
    (schemePullback_lineMorphism_mono_of_outside i f hA hL outside)

end Normalizer
