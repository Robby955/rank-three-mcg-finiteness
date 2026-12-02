import Normalizer.CurveEulerModification
import Normalizer.ScalarLineCokernel
import Normalizer.LineCommonSection
import Normalizer.FiniteTwistDegree
import Normalizer.DegreeTwoBracketKernel

/-! Additivity of cohomological line degree under twisting on smooth proper curves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p]
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- Local triviality of rank one, expressed using actual scheme opens and sheaf isomorphisms. -/
abbrev schemeLineCharts (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ L.over U)

/-- An inclusion of two line bundles has a quotient isomorphic to the structure module
of a finite closed subscheme. The isomorphism need not be canonical. -/
theorem properCurve_lineMono_cokernel_finiteClosedStructure (hdim : topologicalKrullDim X ≤ 1)
    {A B : X.Modules} (f : A ⟶ B) [Mono f] (hA : schemeLineCharts A) (hB : schemeLineCharts B) :
    ∃ (D : Scheme.{u}) (i : D ⟶ X), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
      Nonempty (cokernel f ≅ (Scheme.Modules.pushforward i).obj
        (SheafOfModules.unit D.ringCatSheaf)) :=
  lineMono_cokernel_finiteClosedStructure_of_scalar p A B f hA hB
    (fun L hL g _ => properCurve_scalarMono_cokernel_finiteClosedStructure p hdim L hL g)

omit [IsIntegral X] in
private theorem lineCokernel_shortExact {A B : X.Modules} (f : A ⟶ B) [Mono f] :
    (ShortComplex.cokernelSequence f).ShortExact :=
  { exact := ShortComplex.exact_cokernel f
    mono_f := inferInstanceAs (Mono f)
    epi_g := inferInstanceAs (Epi (cokernel.π f)) }

private theorem lineCokernel_acyclic (hdim : topologicalKrullDim X ≤ 1)
    {A B : X.Modules} (f : A ⟶ B) [Mono f] (hA : schemeLineCharts A) (hB : schemeLineCharts B) :
    schemeFiniteAcyclicCohomology p (cokernel f) := by
  obtain ⟨D, i, _, _, ⟨e⟩⟩ := properCurve_lineMono_cokernel_finiteClosedStructure p hdim f hA hB
  exact schemeFiniteAcyclicCohomology_of_iso p e.symm (finiteClosedStructurePushforward_cohomology i p)

variable [IsAlgClosed k] [Smooth p]

/-- Finiteness of H⁰ and H¹ and higher vanishing for every locally trivial line,
including lines without a global section. -/
theorem properSmoothCurve_line_finiteCurveCohomology (hdim : topologicalKrullDim X ≤ 1)
    (Q : X.Modules) (hQ : schemeLineCharts Q) : schemeFiniteCurveCohomology p Q := by
  obtain ⟨A, i, j, _, _, hA⟩ := smoothCurve_exists_common_subline Q p hdim hQ
  have hi := schemeFiniteCurveCohomology_iff_of_acyclic_quotient p _
    (lineCokernel_shortExact i) (lineCokernel_acyclic p hdim i hA (fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩))
  have hj := schemeFiniteCurveCohomology_iff_of_acyclic_quotient p _
    (lineCokernel_shortExact j) (lineCokernel_acyclic p hdim j hA hQ)
  exact hj.mp (hi.mpr (properSmoothCurve_unit_finiteCurveCohomology p hdim))

omit [IsIntegral X] in
/-- The internal Hom of two locally trivial lines is locally trivial of rank one. -/
theorem schemeLineCharts_internalHom (M A : X.Modules) (hM : schemeLineCharts M) (hA : schemeLineCharts A) :
    schemeLineCharts (moduleHomSheaf M A rc) := by
  intro x
  obtain ⟨V, hxV, ⟨e⟩⟩ := hM x
  obtain ⟨W, hxW, ⟨d⟩⟩ := hA x
  exact ⟨V ⊓ W, ⟨hxV, hxW⟩, ⟨schemeLineChartRestrict inf_le_right d ≪≫
    (schemeModuleHomFrameIso M A rc (schemeLineChartRestrict inf_le_left e)).symm⟩⟩

private theorem lineTwist_euler_difference (hdim : topologicalKrullDim X ≤ 1)
    (M : X.Modules) (hM : schemeLineCharts M) {A B : X.Modules}
    (f : A ⟶ B) [Mono f] (hA : schemeLineCharts A) (hB : schemeLineCharts B) :
    schemeModuleCohomologyEuler p (moduleHomSheaf M B rc) -
      schemeModuleCohomologyEuler p (moduleHomSheaf M A rc) =
    schemeModuleCohomologyEuler p B - schemeModuleCohomologyEuler p A := by
  obtain ⟨D, i, _, _, ⟨e⟩⟩ := properCurve_lineMono_cokernel_finiteClosedStructure p hdim f hA hB
  let t := moduleHomPost M rc f
  have : Mono t := moduleHomPost_mono M rc f
  let iso := lineTwistCokernelIso_of_finiteClosed M rc hM p f i _ e
  have ht := schemeFiniteAcyclicCohomology_of_iso p e.symm (finiteClosedStructurePushforward_cohomology i p)
  have h₁ := schemeEuler_difference_of_acyclic_quotient p _ (lineCokernel_shortExact f)
    (properSmoothCurve_line_finiteCurveCohomology p hdim A hA) ht
  have h₂ := schemeEuler_difference_of_acyclic_quotient p _ (lineCokernel_shortExact t)
    (properSmoothCurve_line_finiteCurveCohomology p hdim _ (schemeLineCharts_internalHom M A hM hA))
    (schemeFiniteAcyclicCohomology_of_iso p iso.symm ht)
  let := schemeModuleCohomologyModule p (cokernel (moduleHomPost M rc f)) 0
  let := schemeModuleCohomologyModule p (cokernel f) 0
  exact h₂.trans ((congrArg (fun n : ℕ => (n : ℤ))
    (schemeModuleCohomologyIsoLinear p iso 0).finrank_eq).trans h₁.symm)

/-- The degree of Hom(M,Q) is the sum of the degrees of the dual of M and Q.
No section or effectivity assumption is needed on either line. -/
theorem properSmoothCurve_lineHom_degree (hdim : topologicalKrullDim X ≤ 1)
    (M Q : X.Modules) (hM : schemeLineCharts M) (hQ : schemeLineCharts Q) :
    schemeCohomologicalLineDegree p (moduleHomSheaf M Q rc) =
      schemeCohomologicalLineDegree p (schemeDualSheaf M) + schemeCohomologicalLineDegree p Q := by
  obtain ⟨A, i, j, _, _, hA⟩ := smoothCurve_exists_common_subline Q p hdim hQ
  have hi := lineTwist_euler_difference p hdim M hM i hA (fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩)
  have hj := lineTwist_euler_difference p hdim M hM j hA hQ
  unfold schemeCohomologicalLineDegree
  change schemeModuleCohomologyEuler p (moduleHomSheaf M Q rc) - _ =
    (schemeModuleCohomologyEuler p (moduleHomSheaf M O rc) - _) + _
  omega

end Normalizer
