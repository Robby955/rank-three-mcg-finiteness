import Normalizer.MarkedSectionCartier
import Normalizer.LineCokernelBaseChange

/-! Local finiteness of the zero divisor of a line map that is invertible at a marking. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X B : Scheme.{u}}
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)

/-- The intrinsic zero divisor misses every open on which the line map is invertible. -/
theorem schemeLineMorphismZeroIdeal_notMem_of_isIso_over [IsNoetherian X] {A L : X.Modules}
    (f : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L) (U : X.Opens)
    [IsIso (f.over U)] (x : X) (hx : x ∈ U) : x ∉ (schemeLineMorphismZeroIdeal f hA hL).support := by
  obtain ⟨T,hxT,⟨a⟩⟩ := hA x
  obtain ⟨S,hxS,⟨b⟩⟩ := hL x
  obtain ⟨W,hW,hxW,hsub⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := (T ⊓ S) ⊓ U) ⟨⟨hxT,hxS⟩,hx⟩
  let V : X.affineOpens := ⟨W,hW⟩
  let aW := schemeLineChartRestrict ((hsub.trans inf_le_left).trans inf_le_left) a
  let bW := schemeLineChartRestrict ((hsub.trans inf_le_left).trans inf_le_right) b
  let α := moduleLineFrameAt A aW W le_rfl
  let β := moduleLineFrameAt L bW W le_rfl
  let e := (SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (homOfLE (hsub.trans inf_le_right))))).mapIso (asIso (f.over U))
  obtain ⟨v,hv⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 (β 1)
  change f.app W v = β 1 at hv
  let r := α.symm v
  let l := β.symm.toLinearMap.comp ((f.val.app (op W)).hom.comp α.toLinearMap)
  have hr : l r = 1 := by
    change β.symm (f.app W (α (α.symm v))) = 1
    rw [LinearEquiv.apply_symm_apply,hv,LinearEquiv.symm_apply_apply]
  have hc : IsUnit (schemeLineMorphismCoefficient f aW bW V.1 le_rfl) := by
    change IsUnit (l 1)
    apply isUnit_iff_exists_inv'.mpr
    refine ⟨r,?_⟩
    change r • l 1 = 1
    rw [← l.map_smul]
    simpa [smul_eq_mul] using hr
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hxW,
    schemeLineMorphismZeroIdeal_ideal_eq_span f hA hL V aW bW,
    Scheme.zeroLocus_span,Scheme.zeroLocus_singleton]
  exact fun h => h ((X.mem_basicOpen _ x hxW).mpr (hc.map _))

/-- For a proper family of integral curves, omitting a point on one fibre makes the
closed subscheme finite over some open neighborhood of the base point. -/
theorem properCurveFamily_divisor_locallyFinite_of_omittedPoint (π : X ⟶ B) [IsProper π]
    (D : X.IdealSheafData) (b : B) [IrreducibleSpace (π.fiber b)]
    (dimC : topologicalKrullDim (π.fiber b) ≤ 1) (x : X) (hx : π x = b) (hout : x ∉ D.support) :
    ∃ V : B.Opens, b ∈ V ∧ IsFinite ((D.subschemeι ≫ π) ∣_ V) := by
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton
  have : IsProper (π.fiberToSpecResidueField b) :=
    inferInstanceAs (IsProper (pullback.snd π (B.fromSpecResidueField b)))
  have := properScheme_isNoetherian_overField (π.fiberToSpecResidueField b)
  let T : Set (π.fiber b) := π.fiberι b ⁻¹' D.support
  obtain ⟨w,hw⟩ := (π.range_fiberι b).superset (show x ∈ π ⁻¹' {b} from hx)
  have hT : T ≠ Set.univ := by
    intro e
    have hwT : w ∈ T := e ▸ Set.mem_univ w
    exact hout (hw ▸ hwT)
  have hfin := curve_properClosedSubset_finite dimC T (D.support.isClosed.preimage (π.fiberι b).continuous) hT
  apply (Set.finite_image_iff D.subschemeι.isClosedEmbedding.injective.injOn).mp
  apply (hfin.image (π.fiberι b)).subset
  rintro y ⟨z,hz,rfl⟩
  obtain ⟨t,ht⟩ := (π.range_fiberι b).superset (show D.subschemeι z ∈ π ⁻¹' {b} from hz)
  refine ⟨t,?_,ht⟩
  change π.fiberι b t ∈ D.support
  rw [ht]
  exact D.range_subschemeι.subset (Set.mem_range_self z)

/-- A finite restriction remains finite over affine opens contained in that restriction. -/
theorem isFinite_pullback_fromSpec_of_restrict {Y : Scheme.{u}} (q : Y ⟶ B)
    (U : B.Opens) [IsFinite (q ∣_ U)] (V : B.affineOpens) (h : V.1 ≤ U) :
    IsFinite (pullback.snd q V.2.fromSpec) := by
  let j := V.2.isoSpec.inv ≫ B.homOfLE h
  have hj : j ≫ U.ι = V.2.fromSpec := by simp [j,IsAffineOpen.isoSpec_inv_ι]
  have : IsFinite (pullback.snd q U.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  rw [← hj]
  rw [← pullbackLeftPullbackSndIso_inv_snd_snd q U.ι j]
  infer_instance

/-- Near a mark where a line morphism is a local isomorphism, its zero subscheme is finite
after base change to an affine neighborhood whose markings stay in the given chart. -/
theorem markedLineMorphismZeroIdeal_exists_finiteChart [IsNoetherian X] (π : X ⟶ B) [IsProper π]
    (p : B ⟶ X) (hp : p ≫ π = 𝟙 _) {A L : X.Modules} (f : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) (U : X.Opens) [IsIso (f.over U)]
    (b : B) (hb : p b ∈ U) [IrreducibleSpace (π.fiber b)] (dimC : topologicalKrullDim (π.fiber b) ≤ 1) :
    ∃ V : B.affineOpens, b ∈ V.1 ∧ V.1 ≤ p ⁻¹ᵁ U ∧
      IsFinite (pullback.snd ((schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ π) V.2.fromSpec) := by
  let D := schemeLineMorphismZeroIdeal f hA hL
  have he : π (p b) = b := congrArg (fun l : B ⟶ B => l b) hp
  obtain ⟨W,hW,hw⟩ := properCurveFamily_divisor_locallyFinite_of_omittedPoint π D b dimC _ he
    (schemeLineMorphismZeroIdeal_notMem_of_isIso_over f hA hL U _ hb)
  obtain ⟨V,hV,hbV,hs⟩ := exists_isAffineOpen_mem_and_subset (x := b) (U := W ⊓ p ⁻¹ᵁ U) ⟨hW,hb⟩
  exact ⟨⟨V,hV⟩,hbV,hs.trans inf_le_right,
    isFinite_pullback_fromSpec_of_restrict _ W ⟨V,hV⟩ (hs.trans inf_le_left)⟩

end Normalizer
