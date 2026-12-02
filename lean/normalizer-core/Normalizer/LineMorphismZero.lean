import Normalizer.ZeroIdealUniqueness
import Normalizer.RelativeDegreeOneSection
import Normalizer.LineRestrictionCompatibility

/-! Local coefficients and zero ideals of actual morphisms between two lines. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X Y B : Scheme.{u}} {A L : X.Modules}
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- The single matrix entry of a morphism in a pair of line frames. -/
def schemeLineMorphismCoefficient (φ : A ⟶ L) {U : X.Opens}
    (a : (O).over U ≅ A.over U) (b : (O).over U ≅ L.over U) (V : X.Opens) (h : V ≤ U) : Γ(X,V) :=
  (moduleLineFrameAt L b V h).symm (φ.app V (moduleLineFrameAt A a V h 1))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
/-- The pullback adjunction unit takes a section expressed in a line frame
to the same section in the induced frame, with its coordinate pulled back. -/
theorem schemePullbackLineChart_unit_frame (i : Y ⟶ X) (M : X.Modules) {U V : X.Opens}
    (e : (O).over U ≅ M.over U) (h : V ≤ U) (r : Γ(X,V)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app V (moduleLineFrameAt M e V h r) =
      moduleLineFrameAt ((Scheme.Modules.pullback i).obj M) (schemePullbackLineChart i M U e)
        (i ⁻¹ᵁ V) (fun _ hx => h hx) (i.app V r) := by
  let d := moduleLineFrameAt ((Scheme.Modules.pullback i).obj M) (schemePullbackLineChart i M U e)
    (i ⁻¹ᵁ V) (fun _ hx => h hx)
  have t := congrArg (fun f => f.val.app (op (Over.mk (homOfLE h))) r)
    (schemeLineRestrictionComparison_unit_compatibility i M U e)
  change d.symm (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app V
    (moduleLineFrameAt M e V h r)) = i.app V r at t
  exact d.symm_apply_eq.mp t

/-- For an arbitrary scheme morphism, the coefficient of the actual pullback
map in the induced line frames is the pullback of the original coefficient. -/
theorem schemeLineMorphismCoefficient_pullback (i : Y ⟶ X) (φ : A ⟶ L) {U V : X.Opens}
    (a : (O).over U ≅ A.over U) (b : (O).over U ≅ L.over U) (h : V ≤ U) :
    schemeLineMorphismCoefficient ((Scheme.Modules.pullback i).map φ)
        (schemePullbackLineChart i A U a) (schemePullbackLineChart i L U b) (i ⁻¹ᵁ V) (fun _ hx => h hx) =
      i.app V (schemeLineMorphismCoefficient φ a b V h) := by
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit
  let v := moduleLineFrameAt A a V h 1
  let c := schemeLineMorphismCoefficient φ a b V h
  have ha := schemePullbackLineChart_unit_frame i A a h 1
  rw [show i.app V (1 : Γ(X,V)) = 1 from (i.app V).hom.map_one] at ha
  have hb := schemePullbackLineChart_unit_frame i L b h c
  have hbc : moduleLineFrameAt L b V h c = φ.app V v := (moduleLineFrameAt L b V h).apply_symm_apply _
  rw [hbc] at hb
  have hn := congrArg (fun f => f.val.app (op V) v) (g.naturality φ)
  apply (moduleLineFrameAt ((Scheme.Modules.pullback i).obj L) (schemePullbackLineChart i L U b)
    (i ⁻¹ᵁ V) (fun _ hx => h hx)).injective
  unfold schemeLineMorphismCoefficient
  rw [LinearEquiv.apply_symm_apply, ← ha]
  exact hn.symm.trans hb

/-- A morphism of sheaves is a global section of its actual Hom sheaf. -/
def schemeLineMorphismSection (φ : A ⟶ L) : Γ(moduleHomSheaf A L rc,⊤) :=
  (moduleHomOverEquiv A L rc ⊤).symm (φ.over ⊤)

/-- In the Hom-line frame coming from a frame of the source and target,
the local equation of the Hom section is the single matrix entry. -/
theorem schemeLineMorphismSection_equation (φ : A ⟶ L) {U : X.Opens}
    (a : (O).over U ≅ A.over U) (b : (O).over U ≅ L.over U) (V : X.Opens) (h : V ≤ U) :
    sectionLocalEquation (moduleHomSheaf A L rc) (schemeLineMorphismSection φ)
      (b ≪≫ (schemeModuleHomFrameIso A L rc a).symm) V h =
      schemeLineMorphismCoefficient φ a b V h := by
  change (moduleLineFrameAt L b V h).symm
    (moduleHomEval A L rc V V le_rfl
      ((moduleHomSheaf A L rc).val.map (homOfLE le_top).op (schemeLineMorphismSection φ))
      (moduleLineFrameAt A a V h 1)) = _
  rw [moduleHom_restrict]
  rfl

/-- The relative coefficient restricts as an ordinary regular function. -/
theorem schemeLineMorphismCoefficient_restrict (φ : A ⟶ L) {U V W : X.Opens}
    (a : (O).over U ≅ A.over U) (b : (O).over U ≅ L.over U) (h : W ≤ V) (k : V ≤ U) :
    X.presheaf.map (homOfLE h).op (schemeLineMorphismCoefficient φ a b V k) =
      schemeLineMorphismCoefficient φ a b W (h.trans k) := by
  rw [← schemeLineMorphismSection_equation, ← schemeLineMorphismSection_equation,
    sectionLocalEquation_restrict]

/-- The pullback coefficient on any smaller open is the image under the
actual restriction-of-sections homomorphism for that open. -/
theorem schemeLineMorphismCoefficient_pullback_appLE (i : Y ⟶ X) (φ : A ⟶ L) {U : X.Opens}
    (a : (O).over U ≅ A.over U) (b : (O).over U ≅ L.over U)
    (V : Y.Opens) (h : V ≤ i ⁻¹ᵁ U) :
    schemeLineMorphismCoefficient ((Scheme.Modules.pullback i).map φ)
      (schemePullbackLineChart i A U a) (schemePullbackLineChart i L U b) V h =
      i.appLE U V h (schemeLineMorphismCoefficient φ a b U le_rfl) := by
  change _ = Y.presheaf.map (homOfLE h).op (i.app U _)
  rw [← schemeLineMorphismCoefficient_pullback i φ a b le_rfl, schemeLineMorphismCoefficient_restrict]

/-- The zero ideal of a morphism of two lines is the zero ideal of its
canonical section of the Hom line. -/
def schemeLineMorphismZeroIdeal [IsNoetherian X] (φ : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) : X.IdealSheafData := by
  let F := moduleHomSheaf A L rc
  have hl := schemeLineCharts_internalHom A L hA hL
  let U := (exists_finite_lineCharts F hl).choose_spec.choose
  have hU := (exists_finite_lineCharts F hl).choose_spec.choose_spec.1
  let e := (exists_finite_lineCharts F hl).choose_spec.choose_spec.2.some
  exact schemeSectionZeroIdeal (schemeSectionDualEvaluation F (schemeLineMorphismSection φ)) U
    (fun i => schemeDualLineFrameIso F (e i)) hU

/-- Any finite genuine chart cover of the Hom line computes the same zero
ideal for the given two-line morphism. -/
theorem schemeLineMorphismZeroIdeal_eq_on_charts [IsNoetherian X]
    (φ : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L)
    {ι : Type u} [Finite ι] (U : ι → X.Opens) [∀ i, QuasiCompact (U i).ι]
    (e : ∀ i, (O).over (U i) ≅ (moduleHomSheaf A L rc).over (U i)) (hU : iSup U = ⊤) :
    schemeLineMorphismZeroIdeal φ hA hL =
      schemeSectionZeroIdeal (schemeSectionDualEvaluation _ (schemeLineMorphismSection φ)) U
        (fun i => schemeDualLineFrameIso _ (e i)) hU := by
  let F := moduleHomSheaf A L rc
  have hl := schemeLineCharts_internalHom A L hA hL
  let V := (exists_finite_lineCharts F hl).choose_spec.choose
  have hV := (exists_finite_lineCharts F hl).choose_spec.choose_spec.1
  let d := (exists_finite_lineCharts F hl).choose_spec.choose_spec.2.some
  exact schemeSectionZeroIdeal_cover_independent _ V U (fun i => schemeDualLineFrameIso F (d i))
    (fun i => schemeDualLineFrameIso F (e i)) hV hU

/-- The existing relative-evaluation zero ideal is the zero ideal of the
actual counit as a morphism of lines. -/
theorem schemeRelativeEvaluationZeroIdeal_eq_lineMorphismZeroIdeal [IsNoetherian X]
    (π : X ⟶ B) (J : X.Modules) (hJ : schemeLineCharts J)
    (hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J)) :
    schemeRelativeEvaluationZeroIdeal π J hJ hpush =
      schemeLineMorphismZeroIdeal (schemeRelativeEvaluation π J) (schemePullback_lineCharts π _ hpush) hJ := rfl

/-- On an affine subopen of any pair of frames, the intrinsic zero ideal is
generated by the single coefficient in those frames. -/
theorem schemeLineMorphismZeroIdeal_ideal_eq_span_of_le [IsNoetherian X] (φ : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) {U : X.Opens}
    (a : (O).over U ≅ A.over U) (b : (O).over U ≅ L.over U) (V : X.affineOpens) (h : V.1 ≤ U) :
    (schemeLineMorphismZeroIdeal φ hA hL).ideal V = Ideal.span {schemeLineMorphismCoefficient φ a b V.1 h} := by
  classical
  let F := moduleHomSheaf A L rc
  let s := schemeLineMorphismSection φ
  let H := schemeSectionDualEvaluation F s
  let frame := b ≪≫ (schemeModuleHomFrameIso A L rc a).symm
  have hl := schemeLineCharts_internalHom A L hA hL
  let t := (exists_finite_lineCharts F hl).choose
  let W : t → X.Opens := (exists_finite_lineCharts F hl).choose_spec.choose
  have hW : iSup W = ⊤ := (exists_finite_lineCharts F hl).choose_spec.choose_spec.1
  let e := (exists_finite_lineCharts F hl).choose_spec.choose_spec.2.some
  let V' : Option t → X.Opens := fun k => k.elim U W
  let e' (k : Option t) : (O).over (V' k) ≅ F.over (V' k) := by
    cases k with
    | none => exact frame
    | some i => exact e i
  have hc : iSup V' = ⊤ := by
    apply top_unique
    rw [← hW]
    exact iSup_le fun i => le_iSup V' (some i)
  rw [schemeLineMorphismZeroIdeal_eq_on_charts φ hA hL V' e' hc,
    schemeSectionZeroIdeal_ideal_of_le H V' _ hc none V h, schemeSectionDualEvaluation_imageIdeal F s frame V.1 h]
  exact congrArg (fun z : Γ(X,V.1) => Ideal.span {z}) (schemeLineMorphismSection_equation φ a b V.1 h)

/-- The zero ideal on a trivializing affine open is the principal ideal of
the single coefficient in any pair of frames on that open. -/
theorem schemeLineMorphismZeroIdeal_ideal_eq_span [IsNoetherian X] (φ : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) (U : X.affineOpens)
    (a : (O).over U.1 ≅ A.over U.1) (b : (O).over U.1 ≅ L.over U.1) :
    (schemeLineMorphismZeroIdeal φ hA hL).ideal U =
      Ideal.span {schemeLineMorphismCoefficient φ a b U.1 le_rfl} :=
  schemeLineMorphismZeroIdeal_ideal_eq_span_of_le φ hA hL a b U le_rfl

end Normalizer
