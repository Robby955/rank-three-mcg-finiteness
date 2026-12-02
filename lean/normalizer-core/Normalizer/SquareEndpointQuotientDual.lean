import Normalizer.SquareEndpointParabolic
import Normalizer.SquareEndpointTwistedBidual
import Normalizer.SectionLiftsNearPoint
import Normalizer.SquareEndpointSaturationCohomology

/-! The canonical dual of a vector-bundle quotient is a subbundle. Its
parabolic stability estimate gives an ordinary degree bound on the quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
/-- Uniform finite-rank trivializations on neighbourhoods of all points. -/
abbrev SchemeEndpointBundleCharts (B : X.Modules) (I : Type u) [Fintype I] :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X I).over U ≅ B.over U)

section Local
variable {F Q ω : X.Modules} {I : Type u} [Fintype I] {U V W : X.Opens}
  (e : (schemeTrivialBundle X I).over U ≅ Q.over U)
  (l : (SheafOfModules.unit X.ringCatSheaf).over V ≅ ω.over V)
  (hv : W ≤ V) (z : I → Γ(F,W))
local notation "T" => schemeTrivialBundle X I
local notation "H" => moduleHomSheaf F ω rc

private def liftValues (Z : X.Opens) (j : Z ≤ W) :
    Γ(H,Z) →ₗ[Γ(X,Z)] (I → Γ(X,Z)) where
  toFun f i := (moduleLineFrameAt ω l Z (j.trans hv)).symm
    (moduleHomEval F ω rc Z Z le_rfl f (F.val.map (homOfLE j).op (z i)))
  map_add' f g := by ext i; change (moduleLineFrameAt ω l Z _).symm (_ + _) = _; exact map_add _ _ _
  map_smul' r f := by
    ext i
    change (moduleLineFrameAt ω l Z _).symm (moduleHomEval F ω rc Z Z le_rfl (r • f) _) = _
    rw [moduleHomEval_smul]
    change (moduleLineFrameAt ω l Z _).symm (X.presheaf.map (𝟙 _) r • _) = _
    simp

omit [Fintype I] in
private theorem liftValues_restrict {Z Y : X.Opens} (t : Y ≤ Z) (j : Z ≤ W) (s : Γ(H,Z)) (i : I) :
    X.presheaf.map (homOfLE t).op (liftValues l hv z Z j s i) =
      liftValues l hv z Y (t.trans j) ((H).val.map (homOfLE t).op s) i := by
  change X.presheaf.map _ ((moduleLineFrameAt ω l Z _).symm _) = (moduleLineFrameAt ω l Y _).symm _
  refine (moduleLineFrameAt_symm_restrict ω l Y Z t _ _).trans ?_
  apply congrArg (moduleLineFrameAt ω l Y _).symm
  refine (moduleHomEval_natural F ω rc Z Z Y le_rfl t s _).trans ?_
  rw [moduleHom_restrict, ← F.val.map_comp_apply]
  rfl

/-- Evaluation on local lifts of a quotient frame, expressed in a frame of the line. -/
private def readLifts : (H).over W ⟶ (T).over W where
  val := {
    app := fun Z => ModuleCat.ofHom (((schemeTrivialCoordinates X I Z.unop.left).symm.toLinearMap).comp
      (liftValues l hv z Z.unop.left (leOfHom Z.unop.hom)))
    naturality := by
      intro Z Y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      let A := Z.unop.left
      let B := Y.unop.left
      let j : A ≤ W := leOfHom Z.unop.hom
      let t : B ≤ A := leOfHom f.unop.left
      apply (schemeTrivialCoordinates X I B).injective
      ext i
      change schemeTrivialCoordinates X I B ((schemeTrivialCoordinates X I B).symm _) i =
        schemeTrivialCoordinates X I B ((T).val.map _ ((schemeTrivialCoordinates X I A).symm _)) i
      rw [LinearEquiv.apply_symm_apply, schemeTrivialCoordinates_apply]
      let v := (schemeTrivialCoordinates X I A).symm (liftValues l hv z A j s)
      have hn := (PresheafOfModules.naturality_apply (schemeTrivialProjection X I i).val (homOfLE t).op v).symm
      have h : (schemeTrivialProjection X I i).val.app (op A) v = liftValues l hv z A j s i := by
        rw [← schemeTrivialCoordinates_apply]
        exact congrFun ((schemeTrivialCoordinates X I A).apply_symm_apply _) i
      exact (liftValues_restrict l hv z t j s i).symm.trans ((congrArg (X.presheaf.map (homOfLE t).op) h.symm).trans hn) }

/-- Lifting a finite frame makes the contravariant map on line-valued
functionals a split injection on a neighbourhood. -/
private theorem dual_stalk_retraction (q : F ⟶ Q) [Epi q] (line : schemeLineCharts ω)
    (charts : SchemeEndpointBundleCharts Q I) (x : X) :
    ∃ r : (Scheme.Modules.presheaf (H)).stalk x →ₗ[X.presheaf.stalk x] (Scheme.Modules.presheaf (moduleHomSheaf Q ω rc)).stalk x,
      Function.LeftInverse r (schemeModuleStalkMap (schemeModuleHomPrecompose q ω) x) := by
  obtain ⟨U,hU,⟨e⟩⟩ := charts x
  obtain ⟨V,hV,⟨l⟩⟩ := line x
  let A := U ⊓ V
  have hA : x ∈ A := ⟨hU,hV⟩
  let basis (i : I) := schemeBundleChartAt e A inf_le_left (schemeTrivialSection X I A i)
  have := schemeModulesToAbelianSheaves_map_epi q
  have surj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks q.mapPresheaf).mp
    ((Sheaf.isLocallySurjective_iff_epi' _ _).mpr (inferInstance : Epi ((schemeModulesToAbelianSheaves X).map q))) x
  obtain ⟨W,hW,k,z,hz⟩ := schemeSections_lift_near_of_surjective_stalkMap q x surj A hA basis
  let c := schemeBundleHomChart e l W (k.trans inf_le_left) (k.trans inf_le_right)
  let r := readLifts l (k.trans inf_le_right) z ≫ c.hom
  refine ⟨schemeLocalStalkMap r x hW, ?_⟩
  intro m
  obtain ⟨Z,j,hZ,s,rfl⟩ := (Scheme.Modules.presheaf (moduleHomSheaf Q ω rc)).exists_le_germ_eq m hW
  rw [schemeModuleStalkMap_germ, schemeLocalStalkMap_germ r x hW Z j]
  apply congrArg ((Scheme.Modules.presheaf (moduleHomSheaf Q ω rc)).germ Z x hZ)
  apply (schemeBundleChartAt c.symm Z j).injective
  change (schemeBundleChartAt c Z j).symm ((schemeBundleChartAt c Z j) _) = _
  rw [LinearEquiv.symm_apply_apply]
  apply (schemeTrivialCoordinates X I Z).injective
  ext i
  change schemeTrivialCoordinates X I Z ((schemeTrivialCoordinates X I Z).symm _) i = _
  rw [LinearEquiv.apply_symm_apply, schemeBundleHomChart_coordinates]
  change (moduleLineFrameAt ω l Z _).symm (moduleHomEval F ω rc Z Z le_rfl
    ((schemeModuleHomPrecompose q ω).val.app (op Z) s) _) = _
  rw [schemeModuleHomPrecompose_eval]
  apply congrArg ((moduleLineFrameAt ω l Z _).symm ∘ moduleHomEval Q ω rc Z Z le_rfl s)
  have natural := PresheafOfModules.naturality_apply q.val (homOfLE j).op (z i)
  change q.app Z (F.val.map (homOfLE j).op (z i)) = Q.val.map (homOfLE j).op (q.app W (z i)) at natural
  refine natural.trans ?_
  have hi : q.app W (z i) = Q.val.map (homOfLE k).op (basis i) := hz i
  refine (congrArg (Q.val.map (homOfLE j).op) hi).trans ?_
  refine (Q.val.map_comp_apply (homOfLE k).op (homOfLE j).op (basis i)).symm.trans ?_
  let t : Over.mk (homOfLE ((j.trans k).trans (inf_le_left : A ≤ U))) ⟶
      Over.mk (homOfLE (inf_le_left : A ≤ U)) := Over.homMk (homOfLE (j.trans k))
  exact (PresheafOfModules.naturality_apply e.hom.val t.op _).symm.trans
    (congrArg (schemeBundleChartAt e Z _) (schemeTrivialSection_restrict X I (j.trans k) i))

end Local

section Curve
variable {k : Type u} [Field k] [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
  (dimX : topologicalKrullDim X ≤ 1)
  (E ω : X.Modules) (line : schemeLineCharts ω) {I : Type u} [Fintype I]
  (charts : SchemeEndpointBundleCharts E I)
local notation "F" => moduleTensorSheaf (schemeDualSheaf E) ω rc
variable {Q : X.Modules} {J : Type u} [Fintype J] (cq : SchemeEndpointBundleCharts Q J)
local notation "D" => moduleHomSheaf Q ω rc
local notation "j(" q ")" => schemeSquareEndpointQuotientDualInclusion E ω line charts q
local notation "rk" => schemeGenericBundleRank (X := X)
local notation "deg" => schemeCurveBundleDegree p

include line cq in
omit [IsIntegral X] in
private theorem dual_charts : SchemeEndpointBundleCharts (D) J := by
  intro x
  obtain ⟨U,hU,⟨e⟩⟩ := cq x
  obtain ⟨V,hV,⟨l⟩⟩ := line x
  exact ⟨U ⊓ V,⟨hU,hV⟩,⟨schemeBundleHomChart e l _ inf_le_left inf_le_right⟩⟩

include p dimX cq in
/-- On a smooth integral curve the genuine dual of any vector-bundle quotient
of the twisted covector sheaf lies in E as a subbundle. -/
theorem schemeEndpoint_quotientDual_isSubbundle (q : (F) ⟶ Q) [Epi q] :
    SchemeEndpointIsSubbundle (j(q)) := by
  let D' : X.Modules := D
  let a := schemeModuleHomPrecompose q ω
  let e := schemeSquareEndpointSourceBidualIso E ω line charts
  have := schemeEndpoint_canonicalDual_mono q ω
  have mono : Mono (j(q)) := inferInstanceAs (Mono (a ≫ e.inv))
  have frame := dual_charts ω line cq
  have := schemeFinitePresentation_of_bundleCharts (D) frame
  have := schemeFinitePresentation_of_bundleCharts E charts
  have free : (D').IsLocallyFree := by
    apply sheaf_isLocallyFree_of_free_stalks
    intro x
    obtain ⟨U,hU,⟨c⟩⟩ := frame x
    exact Module.Free.of_basis (schemeLocalFrameStalkBasis (Fintype.equivFin J) c x hU)
  have order : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  refine ⟨mono,inferInstance,free,sheaf_cokernel_isFinitePresentation _,?_⟩
  apply sheaf_cokernel_isLocallyFree_of_regular_stalks _ (smoothScheme_stalk_isRegularLocalRing k p)
    (fun x => (scheme_stalk_ringKrullDim_le x).trans order)
  intro x
  obtain ⟨U,hU,⟨c⟩⟩ := charts x
  have := Module.Free.of_basis (schemeLocalFrameStalkBasis (Fintype.equivFin I) c x hU)
  obtain ⟨r,left⟩ := dual_stalk_retraction q line cq x
  let ret := r.comp (schemeModuleStalkIso e x).toLinearMap
  have hl (v : D'.presheaf.stalk x) : ret (schemeModuleStalkMap (j(q)) x v) = v := by
    refine Eq.trans ?_ (left v)
    apply congrArg r
    obtain ⟨V,hV,s,rfl⟩ := D'.presheaf.exists_germ_eq v
    rw [schemeModuleStalkMap_germ,schemeModuleStalkMap_germ]
    change schemeModuleStalkMap e.hom x (E.presheaf.germ V x hV (e.inv.app V (Scheme.Modules.Hom.app a V s))) = _
    rw [schemeModuleStalkMap_germ]
    apply congrArg _
    exact ((SheafOfModules.evaluation X.ringCatSheaf (op V)).mapIso e).toLinearEquiv.apply_symm_apply _
  apply sheaf_cokernel_stalk_isTorsionFree_of_saturated
  intro d hd v hv
  obtain ⟨w,hw⟩ := hv
  refine ⟨ret v, smul_right_injective (E.presheaf.stalk x) hd ?_⟩
  have wret : d • ret v = w := (ret.map_smul d v).symm.trans ((congrArg ret hw.symm).trans (hl w))
  exact ((schemeModuleStalkMap (j(q)) x).map_smul d (ret v)).symm.trans
    ((congrArg (schemeModuleStalkMap (j(q)) x) wret).trans hw)

include dimX line charts cq in
/-- The ordinary quotient bound and its strict proper-rank refinement
for the actual covector sheaf of a degree-zero parabolically stable bundle.
The Serre pairings and the Euler characteristic of the structure sheaf
are the cohomological hypotheses. -/
theorem schemeEndpoint_quotientDual_degree [IsAlgClosed k] [IsProper p]
    {α : Type*} [Fintype α] {mark : α → X} (P : SchemeEndpointParabolicFlags E mark)
    (stable : SchemeEndpointParabolicallyStable p P) (g : ℕ)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (q : (F) ⟶ Q) [Epi q] (serre : SchemeEndpointSerrePairings p Q (D)) :
    (2*(g : ℤ)-2)*rk Q ≤ deg Q ∧
      (0 < rk Q → rk Q < rk E → (2*(g : ℤ)-2)*rk Q < deg Q) := by
  have sub := schemeEndpoint_quotientDual_isSubbundle p dimX E ω line charts cq q
  have hQ := properSmoothCurve_bundle_finiteCurveCohomology Q cq p dimX
  have hD := properSmoothCurve_bundle_finiteCurveCohomology (D) (dual_charts ω line cq) p dimX
  obtain ⟨U,hU,⟨c⟩⟩ := cq (genericPoint X)
  have hcard := Module.finrank_eq_card_basis (schemeLocalFrameStalkBasis (Fintype.equivFin J) c (genericPoint X) hU)
  rw [Fintype.card_fin] at hcard
  have rank : rk (D) = rk Q := (schemeSquareEndpoint_hom_rank Q ω line cq).trans hcard.symm
  exact ⟨schemeEndpoint_parabolic_dual_quotient_bound p P stable.1 g genus _ sub hQ hD rank serre,
    fun pos proper => schemeEndpoint_parabolic_dual_quotient_strict p P stable g genus _ sub hQ hD rank pos proper serre⟩

end Curve
end Normalizer
