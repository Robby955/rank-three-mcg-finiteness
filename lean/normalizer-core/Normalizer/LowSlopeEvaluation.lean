import Normalizer.SaturatedLineChart
import Normalizer.SectionDegreeApplications
import Normalizer.LineStalk

/-! Evaluation below slope one on a smooth proper integral curve. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (p : X ⟶ Spec (.of K)) (G : X.Modules)

/-- The rank-one inequality used from semistability of slope zero (or maximal slope below
one): every line subsheaf with torsion-free quotient has nonpositive integral degree. -/
def schemeSaturatedLineDegreesNonpositive : Prop :=
  ∀ N : G.Submodule,
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ N.toSheafOfModules.over U)) →
    (∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x) ((Scheme.Modules.presheaf (cokernel N.ι)).stalk x)) →
    schemeCohomologicalLineDegree p N.toSheafOfModules ≤ 0

variable [IsIntegral X] [IsAlgClosed K] [IsProper p] [Smooth p]
  (hdim : topologicalKrullDim X ≤ 1) {I : Type u} [Fintype I] {n : ℕ} (k : I ≃ Fin (n+1))
  (hcharts : ∀ y : X, ∃ U : X.Opens, y ∈ U ∧
    Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U))

include k hcharts hdim in
/-- A zero in any fiber of a nonzero section forces strictly positive degree for
the actual saturated image line. -/
theorem properSmoothCurve_saturatedSection_degree_pos_of_fiber_zero
    (s : Γ(G, ⊤)) (hs : s ≠ 0) (x : X)
    (b : Module.Basis (Fin (n+1)) (X.presheaf.stalk x) (G.presheaf.stalk x))
    (hz : schemeSectionFiberCoordinates G x b s = 0) :
    0 < schemeCohomologicalLineDegree p (schemeSaturatedSectionImage G s).toSheafOfModules := by
  classical
  let N := schemeSaturatedSectionImage G s
  let L : X.Modules := N.toSheafOfModules
  let t := schemeSaturatedSectionLift G s
  have ht : t ≠ 0 := fun h => hs (by
    exact congrArg (fun z : N.obj (op ⊤) => z.val) h)
  choose U hU e using smoothCurve_saturatedSectionImage_lineCharts G s k p hdim hcharts hs
  have := properScheme_isNoetherian_overField p
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X))
    (fun y => (U y).isOpen) (by intro y _; exact Set.mem_iUnion.mpr ⟨y, hU y⟩)
  let V (a : T) := U a
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨a, ha, hy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hy⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  let a : T := ⟨y, hy⟩
  let frame (a : T) := (e a).some
  apply properSmoothCurve_section_degree_pos_of_vanishing p L t V frame hV ht hdim a (V a) le_rfl x hx
  intro hu
  obtain ⟨d, w, l, hd, hnu, hfac, hl, hw⟩ := smoothCurve_vanishing_section_stalk_saturation
    p hdim G x b s (bundleSection_germ_ne_zero k G hcharts s hs x) hz
  have hw' : w ∈ (schemeModuleStalkMap N.ι x).range :=
    (schemeSaturatedSectionImage_stalk G s x w).2 ((hw w).1 (Submodule.mem_span_singleton_self _))
  rw [schemeLineStalk_range G N x (V a) hx (frame a)] at hw'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw'
  let z := schemeLineFrameGerm G N x (V a) hx (frame a)
  have he := congrArg (fun m : Γ(L, V a) => G.presheaf.germ (V a) x hx m.val)
    (sectionLocalEquation_smul_frame L t (frame a) (V a) le_rfl)
  change G.presheaf.germ (V a) x hx (sectionLocalEquation L t (frame a) (V a) le_rfl •
    (lineTrivializationAt G N (frame a) (V a) le_rfl 1).val) =
      G.presheaf.germ (V a) x hx (G.presheaf.map (homOfLE le_top).op s) at he
  rw [schemeModule_germ_smul, TopCat.Presheaf.germ_res_apply] at he
  have hz' : z = (↑(hu.unit⁻¹) : X.presheaf.stalk x) • G.presheaf.germ ⊤ x trivial s := by
    rw [← he, smul_smul]
    change z = (↑(hu.unit⁻¹) * ↑hu.unit : X.presheaf.stalk x) • z
    simp
  change c • z = w at hc
  have he' := congrArg l hc
  rw [hz', hfac, map_smul, map_smul, map_smul, hl] at he'
  apply hnu
  apply isUnit_iff_dvd_one.mpr
  refine ⟨c * ↑(hu.unit⁻¹), ?_⟩
  simpa only [smul_eq_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using he'.symm

include k hcharts hdim in
/-- The rank-one degree bound rules out a zero of any nonzero global section. -/
theorem properSmoothCurve_section_fiber_ne_zero_of_line_degree_bound
    (hbound : schemeSaturatedLineDegreesNonpositive p G) (s : Γ(G, ⊤)) (hs : s ≠ 0) (x : X)
    (b : Module.Basis (Fin (n+1)) (X.presheaf.stalk x) (G.presheaf.stalk x)) :
    schemeSectionFiberCoordinates G x b s ≠ 0 := by
  intro hz
  exact (not_lt_of_ge (hbound (schemeSaturatedSectionImage G s)
    (smoothCurve_saturatedSectionImage_lineCharts G s k p hdim hcharts hs)
    (schemeSaturatedSectionImage_quotient_torsionFree G s)))
      (properSmoothCurve_saturatedSection_degree_pos_of_fiber_zero p G hdim k hcharts s hs x b hz)

include k hcharts hdim in
/-- Under the rank-one degree bound, n independent global sections in rank n+1 give
a short exact evaluation sequence with the determinant as quotient. -/
theorem properSmoothCurve_corankOneEvaluation_of_line_degree_bound
    (hbound : schemeSaturatedLineDegreesNonpositive p G) (s : Fin n → Γ(G, ⊤))
    {J : Type u} [Fintype J] (j : J ≃ Fin n)
    (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent K s) :
    (schemeCorankOneEvaluationComplex G s j).ShortExact := by
  apply schemeCorankOneEvaluation_shortExact_of_closedPoint_nonvanishing p G k s j hs
  intro x _
  obtain ⟨U, hx, ⟨e⟩⟩ := hcharts x
  refine ⟨U, hx, e, fun t ht => ?_⟩
  by_contra h
  exact properSmoothCurve_section_fiber_ne_zero_of_line_degree_bound p G hdim k hcharts
    hbound t h x _ ht

include hdim in
/-- The rank-seven, six-section evaluation sequence in the genus-five (2,10) branch.
The quotient has actual line charts and inherits the assumed zero degree of the determinant. -/
theorem rankSeven_sixSection_evaluation {I J : Type u} [Fintype I] [Fintype J]
    (k : I ≃ Fin 7) (j : J ≃ Fin 6)
    (hcharts : ∀ y : X, ∃ U : X.Opens, y ∈ U ∧
      Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U))
    (hbound : schemeSaturatedLineDegreesNonpositive p G)
    (s : Fin 6 → Γ(G, ⊤)) (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent K s)
    (hdeg : schemeCohomologicalLineDegree p (schemeExteriorSheaf G 7) = 0) :
    let S := schemeCorankOneEvaluationComplex G s j
    S.ShortExact ∧ (∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ S.X₃.over U)) ∧
      schemeCohomologicalLineDegree p S.X₃ = 0 := by
  refine ⟨properSmoothCurve_corankOneEvaluation_of_line_degree_bound p G hdim k hcharts hbound s j hs,
    fun x => ?_, hdeg⟩
  obtain ⟨U, hx, ⟨e⟩⟩ := hcharts x
  exact ⟨U, hx, ⟨bundleTopExteriorSheafIsoOver k e⟩⟩

end Normalizer
