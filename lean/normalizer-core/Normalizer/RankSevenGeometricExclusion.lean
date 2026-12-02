import Normalizer.RankSevenBracketExclusion
import Normalizer.LineDegreeAdditivity
import Normalizer.PositiveGenusGonality

/-! The rank-seven section bound from the degrees of the line and determinant
and a geometric lower bound for finite maps to the projective line. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] [IsAlgClosed k]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [CharZero X.functionField]
  (E : X.Modules) (I : E.Submodule) [Subsingleton Γ(E, ⊤)]
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m s : E.val.obj V),
    E.val.map f (action V m s) = action W (E.val.map f m) (E.val.map f s))
  (jacobi : ∀ V (a b m : E.val.obj V), action V m (action V b a) =
    action V (action V m b) a - action V (action V m a) b)
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (alternating : ∀ V (z : E.val.obj V), action V z z = 0)
  (e : E.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] SlThree X.functionField)
  (he : ∀ (V : X.Opens) (hx : genericPoint X ∈ V) (m s : Γ(E, V)),
    e (E.presheaf.germ V (genericPoint X) hx (action (op V) m s)) =
      ⁅e (E.presheaf.germ V (genericPoint X) hx s), e (E.presheaf.germ V (genericPoint X) hx m)⁆)

local notation "G" => ambientQuotientSheaf E I
local notation "M" => I.toSheafOfModules

variable (hM : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ I.toSheafOfModules.over V))
  {ι : Type u} [Fintype ι] (seven : ι ≃ Fin 7)
  (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
    Nonempty ((schemeTrivialBundle X ι).over V ≅ (ambientQuotientSheaf E I).over V))
  (hbound : schemeSaturatedLineDegreesNonpositive p (ambientQuotientSheaf E I)) (dimX : topologicalKrullDim X ≤ 1)
  (hdegL : schemeCohomologicalLineDegree p (schemeDualSheaf I.toSheafOfModules) = 2)
  (hdet : schemeCohomologicalLineDegree p (schemeExteriorSheaf (ambientQuotientSheaf E I) 7) ≤ 0)

include action_res jacobi skew alternating e he hM seven charts hbound dimX hdegL hdet in
/-- Six independent sections of the rank-seven quotient contradict the
degree-two bracket obstruction. The determinant may be sectionless. -/
theorem rankSeven_degreeTwoBracket_exclusion_of_no_small_pole
    (hgon : schemeNoSmallPoleFunction p) (s : Fin 6 → Γ(G, ⊤))
    (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent k s) : False := by
  have := properScheme_isNoetherian_overField p
  obtain ⟨_, U, hU, ⟨frame⟩⟩ := exists_finite_lineCharts M hM
  have hQ (x : X) : ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (schemeExteriorSheaf G 7).over V) := by
    obtain ⟨V, hx, ⟨v⟩⟩ := charts x
    exact ⟨V, hx, ⟨bundleTopExteriorSheafIsoOver seven v⟩⟩
  have hadd := properSmoothCurve_lineHom_degree p dimX M (schemeExteriorSheaf G 7) hM hQ
  exact rankSeven_degreeTwoBracket_exclusion p E I action action_res jacobi skew alternating U hU
    frame e he seven charts hbound s hs dimX hgon
    hdegL (by omega)

include action_res jacobi skew alternating e he hM seven charts hbound dimX hdegL hdet in
/-- The rank-seven quotient has a finite-dimensional space of global sections
of dimension at most five under the geometric gonality and degree hypotheses. -/
private theorem rankSeven_section_bound (hgon : schemeNoSmallPoleFunction p) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.Finite k Γ(G, ⊤) ∧ Module.finrank k Γ(G, ⊤) ≤ 5 := by
  let := schemeGlobalSectionsModuleOfMorphism p G
  have noSix := rankSeven_degreeTwoBracket_exclusion_of_no_small_pole p E I action action_res
    jacobi skew alternating e he hM seven charts hbound dimX hdegL hdet hgon
  have hr : Module.rank k Γ(G, ⊤) < (6 : ℕ) := by
    apply lt_of_not_ge
    intro h
    obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_rank h
    exact noSix s hs
  refine ⟨Module.rank_lt_aleph0_iff.mp (hr.trans Cardinal.natCast_lt_aleph0), ?_⟩
  by_contra! h
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank (show 6 ≤ Module.finrank k Γ(G, ⊤) by omega)
  exact noSix s hs

include action_res jacobi skew alternating e he hM seven charts hbound dimX hdegL hdet in
/-- The customary lower bound on the degree of each nonconstant rational
function forces the rank-seven quotient to have at most five sections. -/
theorem rankSeven_globalSections_finrank_le_five_of_functionFieldGonality
    (hgon : schemeFunctionFieldGonalityAtLeastThree p) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.Finite k Γ(G, ⊤) ∧ Module.finrank k Γ(G, ⊤) ≤ 5 :=
  rankSeven_section_bound p E I action action_res jacobi skew alternating e he hM seven charts
    hbound dimX hdegL hdet (schemeNoSmallPoleFunction_of_functionFieldGonality p dimX hgon)

include action_res jacobi skew alternating e he hM seven charts hbound dimX hdegL hdet in
/-- The same upper bound follows from the lengths of the fibres at infinity
of nonconstant finite maps to the projective line. -/
theorem rankSeven_globalSections_finrank_le_five_of_geometric_gonality
    (hgon : schemeProjectiveLineGonalityAtLeastThree p) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.Finite k Γ(G, ⊤) ∧ Module.finrank k Γ(G, ⊤) ≤ 5 :=
  rankSeven_section_bound p E I action action_res jacobi skew alternating e he hM seven charts
    hbound dimX hdegL hdet (schemeNoSmallPoleFunction_of_projectiveLineGonality p dimX hgon)

include action_res jacobi skew alternating e he hM seven charts hbound dimX hdegL hdet in
/-- On a positive-genus nonhyperelliptic curve, the degree-two branch has
at most five global sections. Nonhyperellipticity is expressed by excluding
quadratic extensions of rational function fields. -/
theorem rankSeven_globalSections_finrank_le_five_of_nonhyperelliptic
    (hg : Nontrivial (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
      (SheafOfModules.unit X.ringCatSheaf)) 1))
    (hnh : ∀ t : X.functionField, (∀ a : k, t ≠ schemeFunctionFieldConstantMap p a) →
      schemeFunctionFieldDegree p t ≠ 2) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.Finite k Γ(G, ⊤) ∧ Module.finrank k Γ(G, ⊤) ≤ 5 :=
  rankSeven_globalSections_finrank_le_five_of_functionFieldGonality p E I action action_res jacobi
    skew alternating e he hM seven charts hbound dimX hdegL hdet
    (schemeFunctionFieldGonality_of_positiveGenus_noDegreeTwo p dimX hg hnh)

end Normalizer
