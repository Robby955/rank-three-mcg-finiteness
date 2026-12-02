import Normalizer.LogPeriodSheafPairingDivisor
import Normalizer.MarkedTwistTransition
import Normalizer.SquareEndpointPairing


/-! Finite-rank local duality with coefficients in an invertible sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf

/-- A local bundle isomorphism evaluated on a smaller open. -/
abbrev schemeBundleChartAt {A B : X.Modules} {U : X.Opens} (e : A.over U ≅ B.over U)
    (W : X.Opens) (h : W ≤ U) :=
  ((SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (homOfLE h)))).mapIso e).toLinearEquiv

/-- The coordinate covector in a bundle chart, with values in a framed line. -/
def schemeBundleChartCovector {E ω : X.Modules} {ι : Type u} [Fintype ι] {U V : X.Opens}
    (e : (schemeTrivialBundle X ι).over U ≅ E.over U) (l : (SheafOfModules.unit X.ringCatSheaf).over V ≅ ω.over V)
    (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V) (i : ι) : Γ(moduleHomSheaf E ω rc,W) :=
  moduleHomMk E ω rc W (fun Z k =>
    (moduleLineFrameAt ω l Z (k.trans hv)).toLinearMap.comp
      (((schemeTrivialProjection X ι i).val.app (op Z)).hom.comp
        (schemeBundleChartAt e.symm Z (k.trans hu)).toLinearMap)) (by
    intro Z Y k j z
    let t : Over.mk (homOfLE (j.trans (k.trans hu))) ⟶ Over.mk (homOfLE (k.trans hu)) :=
      Over.homMk (homOfLE j)
    have hn := (PresheafOfModules.naturality_apply e.inv.val t.op z).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [moduleLineFrameAt_restrict]
    apply congrArg (moduleLineFrameAt ω l Y _)
    exact (PresheafOfModules.naturality_apply (schemeTrivialProjection X ι i).val
      (homOfLE j).op _).symm.trans (congrArg ((schemeTrivialProjection X ι i).val.app (op Y)) hn))

section Frame
variable {E ω : X.Modules} {ι : Type u} [Fintype ι] {U V : X.Opens}
    (e : (schemeTrivialBundle X ι).over U ≅ E.over U) (l : (SheafOfModules.unit X.ringCatSheaf).over V ≅ ω.over V)
local notation "T" => schemeTrivialBundle X ι
local notation "H" => moduleHomSheaf E ω rc

private def basisAt (W : X.Opens) (hu : W ≤ U) (i : ι) : Γ(E,W) :=
  schemeBundleChartAt e W hu (schemeTrivialSection X ι W i)

private theorem basis_restrict {W Z : X.Opens} (j : Z ≤ W) (hu : W ≤ U) (i : ι) :
    E.val.map (homOfLE j).op (basisAt e W hu i) = basisAt e Z (j.trans hu) i := by
  let t : Over.mk (homOfLE (j.trans hu)) ⟶ Over.mk (homOfLE hu) := Over.homMk (homOfLE j)
  exact (PresheafOfModules.naturality_apply e.hom.val t.op _).symm.trans
    (congrArg (schemeBundleChartAt e Z (j.trans hu)) (schemeTrivialSection_restrict X ι j i))

private def readAt (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V) :
    Γ(H,W) →ₗ[Γ(X,W)] (ι → Γ(X,W)) where
  toFun f i := (moduleLineFrameAt ω l W hv).symm (moduleHomEval E ω rc W W le_rfl f (basisAt e W hu i))
  map_add' f g := by ext i; change (moduleLineFrameAt ω l W hv).symm (_ + _) = _; exact map_add _ _ _
  map_smul' r f := by
    ext i
    change (moduleLineFrameAt ω l W hv).symm (moduleHomEval E ω rc W W le_rfl (r • f) _) = _
    rw [moduleHomEval_smul]
    change (moduleLineFrameAt ω l W hv).symm (X.presheaf.map (𝟙 _) r • _) = _
    simp

private theorem read_restrict {W Z : X.Opens} (j : Z ≤ W) (hu : W ≤ U) (hv : W ≤ V)
    (s : Γ(H,W)) (i : ι) :
    X.presheaf.map (homOfLE j).op (readAt e l W hu hv s i) =
      readAt e l Z (j.trans hu) (j.trans hv) ((H).val.map (homOfLE j).op s) i := by
  change X.presheaf.map _ ((moduleLineFrameAt ω l W hv).symm _) = (moduleLineFrameAt ω l Z _).symm _
  refine (moduleLineFrameAt_symm_restrict ω l Z W j hv _).trans ?_
  apply congrArg (moduleLineFrameAt ω l Z _).symm
  exact (moduleHomEval_natural E ω rc W W Z le_rfl j s (basisAt e W hu i)).trans (by
    rw [basis_restrict, moduleHom_restrict])

private theorem read_injective (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V) :
    Function.Injective (readAt e l W hu hv) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply moduleHom_ext
  intro Z j z
  rw [moduleHomEval_zero, LinearMap.zero_apply]
  let t := (schemeBundleChartAt e Z (j.trans hu)).symm z
  have sum : ∑ i, schemeTrivialCoordinates X ι Z t i • basisAt e Z (j.trans hu) i = z := by
    change ∑ i, _ • (schemeBundleChartAt e Z (j.trans hu)) _ = z
    simp_rw [← map_smul]
    rw [← map_sum, schemeTrivialSection_expansion]
    exact (schemeBundleChartAt e Z (j.trans hu)).apply_symm_apply z
  rw [← sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  have h := read_restrict e l j hu hv f i
  rw [hf] at h
  have h' : readAt e l Z (j.trans hu) (j.trans hv) ((H).val.map (homOfLE j).op f) i = 0 :=
    h.symm.trans (map_zero _)
  change (moduleLineFrameAt ω l Z _).symm (moduleHomEval E ω rc Z Z le_rfl
    ((H).val.map (homOfLE j).op f) (basisAt e Z _ i)) = 0 at h'
  rw [moduleHom_restrict] at h'
  rw [((moduleLineFrameAt ω l Z _).symm.map_eq_zero_iff.mp h'), smul_zero]

private theorem read_covector (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V)
    [DecidableEq ι] (i j : ι) :
    readAt e l W hu hv (schemeBundleChartCovector e l W hu hv i) j =
      if j = i then 1 else 0 := by
  change (moduleLineFrameAt ω l W hv).symm ((moduleLineFrameAt ω l W hv)
    ((schemeTrivialProjection X ι i).val.app (op W)
      ((schemeBundleChartAt e W hu).symm (schemeBundleChartAt e W hu (schemeTrivialSection X ι W j))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← schemeTrivialCoordinates_apply,
    schemeTrivialCoordinates_section]

private def readEquiv (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V) :
    Γ(H,W) ≃ₗ[Γ(X,W)] (ι → Γ(X,W)) :=
  LinearEquiv.ofBijective (readAt e l W hu hv) ⟨read_injective e l W hu hv, by
    classical
    intro a
    refine ⟨∑ i, a i • schemeBundleChartCovector e l W hu hv i, ?_⟩
    ext j
    simp [map_sum, Finset.sum_apply, read_covector, Pi.smul_apply]⟩

/-- On the common domain of actual frames for E and the line ω,
the coordinate covectors trivialize Hom(E,ω) in the original rank. -/
def schemeBundleHomChart (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V) :
    (T).over W ≅ (H).over W := by
  apply ((SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over W)).preimageIso
    (X := (T).over W) (Y := (H).over W))
  symm
  refine PresheafOfModules.isoMk (fun Z => ((readEquiv e l Z.unop.left
    ((leOfHom Z.unop.hom).trans hu) ((leOfHom Z.unop.hom).trans hv)).trans
    (schemeTrivialCoordinates X ι Z.unop.left).symm).toModuleIso) ?_
  intro Z Y k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply (schemeTrivialCoordinates X ι Y.unop.left).injective
  ext i
  let z := Z.unop.left
  let y := Y.unop.left
  let hz : z ≤ W := leOfHom Z.unop.hom
  let hyz : y ≤ z := leOfHom k.unop.left
  change schemeTrivialCoordinates X ι y ((schemeTrivialCoordinates X ι y).symm _) i =
    schemeTrivialCoordinates X ι y ((T).val.map _ ((schemeTrivialCoordinates X ι z).symm _)) i
  rw [LinearEquiv.apply_symm_apply, schemeTrivialCoordinates_apply]
  let v := (schemeTrivialCoordinates X ι z).symm (readAt e l z (hz.trans hu) (hz.trans hv) f)
  have proj : X.presheaf.map (homOfLE hyz).op (schemeTrivialCoordinates X ι z v i) =
      (schemeTrivialProjection X ι i).val.app (op y) ((T).val.map (homOfLE hyz).op v) := by
    rw [schemeTrivialCoordinates_apply]
    exact (PresheafOfModules.naturality_apply (schemeTrivialProjection X ι i).val (homOfLE hyz).op v).symm
  have coord : schemeTrivialCoordinates X ι z v = readAt e l z _ _ f :=
    (schemeTrivialCoordinates X ι z).apply_symm_apply _
  rw [coord] at proj
  exact (read_restrict e l hyz (hz.trans hu) (hz.trans hv) f i).symm.trans proj

/-- The dual frame reads a functional by evaluating it on the original basis. -/
theorem schemeBundleHomChart_coordinates (W Z : X.Opens) (hu : W ≤ U) (hv : W ≤ V)
    (j : Z ≤ W) (f : Γ(H,Z)) (i : ι) :
    schemeTrivialCoordinates X ι Z ((schemeBundleChartAt (schemeBundleHomChart e l W hu hv).symm Z j) f) i =
      (moduleLineFrameAt ω l Z (j.trans hv)).symm (moduleHomEval E ω rc Z Z le_rfl f
        (schemeBundleChartAt e Z (j.trans hu) (schemeTrivialSection X ι Z i))) := by
  change schemeTrivialCoordinates X ι Z ((schemeTrivialCoordinates X ι Z).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Basis sections in the dual chart are precisely the coordinate covectors. -/
theorem schemeBundleHomChart_basis (W Z : X.Opens) (hu : W ≤ U) (hv : W ≤ V)
    (j : Z ≤ W) (i : ι) :
    (schemeBundleChartAt (schemeBundleHomChart e l W hu hv) Z j) (schemeTrivialSection X ι Z i) =
      schemeBundleChartCovector e l Z (j.trans hu) (j.trans hv) i := by
  classical
  apply (readEquiv e l Z (j.trans hu) (j.trans hv)).injective
  change (readEquiv e l Z (j.trans hu) (j.trans hv)) ((readEquiv e l Z (j.trans hu) (j.trans hv)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  ext n
  change schemeTrivialCoordinates X ι Z (schemeTrivialSection X ι Z i) n = readAt e l Z _ _ _ n
  rw [read_covector, schemeTrivialCoordinates_section]
  simp [eq_comm]

end Frame

/-- Twisting the dual of a finite bundle by a line gives a bundle with
the same local rank, without assuming freeness of the tensor sheaf. -/
theorem schemeSquareEndpoint_source_charts (E ω : X.Modules) (line : schemeLineCharts ω)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U)) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ Nonempty ((schemeTrivialBundle X ι).over W ≅
      (moduleTensorSheaf (schemeDualSheaf E) ω rc).over W) := by
  obtain ⟨U,hU,⟨e⟩⟩ := charts x
  obtain ⟨V,hV,⟨l⟩⟩ := line x
  exact ⟨U ⊓ V, ⟨hU,hV⟩, ⟨schemeBundleHomChart e l _ inf_le_left inf_le_right ≪≫
    (SheafOfModules.overFunctor X.ringCatSheaf _).mapIso (schemeCanonicalCovectorSheafIso E ω line).symm⟩⟩

/-- Duals with line coefficients preserve generic rank. -/
theorem schemeSquareEndpoint_hom_rank [IsIntegral X] (E ω : X.Modules) (line : schemeLineCharts ω)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U)) :
    schemeGenericBundleRank (moduleHomSheaf E ω rc) = Fintype.card ι := by
  classical
  obtain ⟨U,hU,⟨e⟩⟩ := charts (genericPoint X)
  obtain ⟨V,hV,⟨l⟩⟩ := line (genericPoint X)
  let chart := schemeBundleHomChart e l (U ⊓ V) inf_le_left inf_le_right
  have n := Module.finrank_eq_card_basis (schemeLocalFrameStalkBasis (Fintype.equivFin ι)
    chart (genericPoint X) (show genericPoint X ∈ U ⊓ V from ⟨hU,hV⟩))
  rw [Fintype.card_fin] at n
  exact n

/-- The source of the square-endpoint contraction has generic rank equal to the bundle rank. -/
theorem schemeSquareEndpoint_source_rank [IsIntegral X] (E ω : X.Modules) (line : schemeLineCharts ω)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U)) :
    schemeGenericBundleRank (moduleTensorSheaf (schemeDualSheaf E) ω rc) = Fintype.card ι := by
  classical
  obtain ⟨U,hU,⟨e⟩⟩ := schemeSquareEndpoint_source_charts E ω line charts (genericPoint X)
  have n := Module.finrank_eq_card_basis (schemeLocalFrameStalkBasis (Fintype.equivFin ι)
    e (genericPoint X) hU)
  rw [Fintype.card_fin] at n
  exact n

end Normalizer
