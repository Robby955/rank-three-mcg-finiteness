import Normalizer.PrincipalPartsVanishing
import Normalizer.LineCokernelBaseChange
import Normalizer.RankSevenBracketExclusion
import Normalizer.RelativeHodgeSection

/-! Nonspeciality of high-degree lines from one acyclic line of degree g − 1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]
    (q : C ⟶ Spec (.of k)) [IsProper q] [Smooth q] (dimC : topologicalKrullDim C ≤ 1)
local notation "O" => (SheafOfModules.unit C.ringCatSheaf : C.Modules)
local notation "rc" => (fun V a b => @mul_comm (C.presheaf.obj V) _ a b)

include dimC in
/-- The degree of Hom between two line bundles is target degree minus source degree. -/
theorem properSmoothCurve_hom_degree_sub (A L : C.Modules) (hA : schemeLineCharts A) (hL : schemeLineCharts L) :
    schemeCohomologicalLineDegree q (moduleHomSheaf A L rc) =
      schemeCohomologicalLineDegree q L - schemeCohomologicalLineDegree q A := by
  have := properScheme_isNoetherian_overField q
  obtain ⟨_,U,hu,⟨e⟩⟩ := exists_finite_lineCharts A hA
  have hs := schemeCohomologicalLineDegree_iso q (moduleHomLineScalarIso A rc U hu e)
  have h₁ := properSmoothCurve_lineHom_degree q dimC A A hA hA
  have h₂ := properSmoothCurve_lineHom_degree q dimC A L hA hL
  have hz : schemeCohomologicalLineDegree q O = 0 := sub_self _
  omega

include dimC in
/-- A line of degree at least the genus has a nonzero section, by its Euler
characteristic and finite curve cohomology. -/
theorem properSmoothCurve_exists_section_of_genus_le_degree (L : C.Modules) (hL : schemeLineCharts L)
    (hd : (schemeCurveCohomologyDimension q O 1 : ℤ) ≤ schemeCohomologicalLineDegree q L) :
    ∃ s : Γ(L,⊤), s ≠ 0 := by
  let := schemeModuleCohomologyModule q O 0
  let := schemeModuleCohomologyModule q O 1
  let := schemeModuleCohomologyModule q L 0
  let := schemeModuleCohomologyModule q L 1
  let := schemeGlobalSectionsModuleOfMorphism q L
  obtain ⟨h₀,h₁,hv⟩ := properSmoothCurve_line_finiteCurveCohomology q dimC L hL
  obtain ⟨o₀,o₁,ov⟩ := properSmoothCurve_unit_finiteCurveCohomology q dimC
  change (Module.finrank k (Sheaf.H ((schemeModulesToAbelianSheaves C).obj O) 1) : ℤ) ≤
    schemeModuleCohomologyEuler q L - schemeModuleCohomologyEuler q O at hd
  rw [schemeModuleCohomologyEuler_eq_zero_sub_one q L h₀ h₁ hv,
    schemeModuleCohomologyEuler_eq_zero_sub_one q O o₀ o₁ ov,properScheme_structureH0_finrank q,
    (schemeModuleCohomologyEquiv₀ q L).finrank_eq] at hd
  have h : 0 < Module.finrank k Γ(L,⊤) := by omega
  have : Nontrivial Γ(L,⊤) := (Module.nontrivial_of_finrank_pos h)
  exact exists_ne 0

include dimC in
/-- If a source line has vanishing H¹, any line at least g degrees higher
has vanishing H¹. A nonzero map into the target exists, and its quotient has finite support. -/
theorem properSmoothCurve_H1_vanish_of_degree_gap (A L : C.Modules) (hA : schemeLineCharts A)
    (hL : schemeLineCharts L) (ha : Subsingleton (schemeModuleCohomologyGraded q A 1))
    (gap : (schemeCurveCohomologyDimension q O 1 : ℤ) ≤
      schemeCohomologicalLineDegree q L - schemeCohomologicalLineDegree q A) :
    Subsingleton (schemeModuleCohomologyGraded q L 1) := by
  let H := moduleHomSheaf A L rc
  have he := properSmoothCurve_hom_degree_sub q dimC A L hA hL
  obtain ⟨s,hs⟩ := properSmoothCurve_exists_section_of_genus_le_degree q dimC H
    (schemeLineCharts_internalHom A L hA hL) (he.symm ▸ gap)
  let e := schemeRelativeHomGlobalSectionsEquiv (𝟙 C) A L
  let f : A ⟶ L := e s
  have hf : f ≠ 0 := fun h => hs (e.injective (h.trans (map_zero e).symm))
  have : Mono f := schemeLineMorphism_mono_of_ne_zero f hA hL hf
  obtain ⟨D,i,_,_,⟨u⟩⟩ := properCurve_lineMono_cokernel_finiteClosedStructure q dimC f hA hL
  let S := ShortComplex.cokernelSequence f
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f
                              mono_f := inferInstanceAs (Mono f)
                              epi_g := inferInstanceAs (Epi (cokernel.π f)) }
  have hc := schemeFiniteAcyclicCohomology_of_iso q u.symm (finiteClosedStructurePushforward_cohomology i q)
  apply (schemeShortExact_H1_subsingleton_iff_boundary_surjective q S hS (hc.2 0)).mpr
  exact fun x => ⟨0,ha.elim _ _⟩

include dimC in
/-- An acyclic line of degree g−1 supplies the usual 2g−1 vanishing threshold. -/
theorem properSmoothCurve_H1_vanish_of_acyclic_testLine (A L : C.Modules) (hA : schemeLineCharts A)
    (hL : schemeLineCharts L) (ha : Subsingleton (schemeModuleCohomologyGraded q A 1))
    (hdegree : schemeCohomologicalLineDegree q A = (schemeCurveCohomologyDimension q O 1 : ℤ) - 1)
    (hLdegree : 2 * (schemeCurveCohomologyDimension q O 1 : ℤ) - 1 ≤ schemeCohomologicalLineDegree q L) :
    Subsingleton (schemeModuleCohomologyGraded q L 1) :=
  properSmoothCurve_H1_vanish_of_degree_gap q dimC A L hA hL ha (by omega)

end Normalizer
