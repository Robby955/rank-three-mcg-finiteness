import Normalizer.ZeroIdealPullback
import Normalizer.LineMorphismZero

/-! The scheme-theoretic zero locus of a morphism of lines commutes with base change. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] {A J : Y.Modules}

/-- Pull back the morphism of lines or pull back its zero ideal: the resulting
ideal sheaves agree for every morphism, including nonflat test fibres. -/
theorem schemeLineMorphismZeroIdeal_comap (f : X ⟶ Y) (φ : A ⟶ J)
    (hA : schemeLineCharts A) (hJ : schemeLineCharts J) :
    (schemeLineMorphismZeroIdeal φ hA hJ).comap f =
      schemeLineMorphismZeroIdeal ((Scheme.Modules.pullback f).map φ)
        (schemePullback_lineCharts f A hA) (schemePullback_lineCharts f J hJ) := by
  let D := schemeLineMorphismZeroIdeal φ hA hJ
  let ψ := (Scheme.Modules.pullback f).map φ
  let hA' := schemePullback_lineCharts f A hA
  let hJ' := schemePullback_lineCharts f J hJ
  let F := schemeLineMorphismZeroIdeal ψ hA' hJ'
  have localEq (x : X) : ∃ V : X.affineOpens, x ∈ V.1 ∧ (D.comap f).ideal V = F.ideal V := by
    obtain ⟨Ua, ha, ⟨a⟩⟩ := hA (f x)
    obtain ⟨Uj, hj, ⟨j⟩⟩ := hJ (f x)
    obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
      (show f x ∈ Ua ⊓ Uj from ⟨ha, hj⟩)
    let aW := schemeLineChartRestrict (hsub.trans inf_le_left) a
    let jW := schemeLineChartRestrict (hsub.trans inf_le_right) j
    obtain ⟨T, hT, hxT, hTW⟩ := exists_isAffineOpen_mem_and_subset (X := X) (show x ∈ f ⁻¹ᵁ W from hxW)
    let U : Y.affineOpens := ⟨W, hW⟩
    let V : X.affineOpens := ⟨T, hT⟩
    refine ⟨V, hxT, ?_⟩
    rw [schemeIdealSheaf_comap_ideal_appLE D f U V hTW,
      schemeLineMorphismZeroIdeal_ideal_eq_span φ hA hJ U aW jW,
      Ideal.map_span, Set.image_singleton,
      schemeLineMorphismZeroIdeal_ideal_eq_span_of_le ψ hA' hJ'
        (schemePullbackLineChart f A W aW) (schemePullbackLineChart f J W jW) V hTW,
      schemeLineMorphismCoefficient_pullback_appLE f φ aW jW T hTW]
  choose V hx he using localEq
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩) he

end Normalizer
