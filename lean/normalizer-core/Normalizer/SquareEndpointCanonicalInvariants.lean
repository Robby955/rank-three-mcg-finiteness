import Normalizer.SquareEndpointParabolic
import Normalizer.BracketCoefficientLines
import Normalizer.WeightedFibreHN

/-! The numerical invariants of the canonical line follow by applying
the two Serre pairings to the structure sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer

open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] [IsAlgClosed k]
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- The canonical line has g global sections and degree 2g−2. The duality
assumption is evaluated only at the structure sheaf. -/
theorem schemeEndpoint_canonical_invariants (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (dimX : topologicalKrullDim X ≤ 1) (ω : X.Modules) (line : schemeLineCharts ω)
    (g : ℕ) (genus : schemeModuleCohomologyEuler p O = 1 - (g : ℤ))
    (serreUnit : SchemeEndpointSerrePairings p O (moduleHomSheaf O ω rc)) :
    squareEndpointH0 p ω = g ∧ schemeCurveBundleDegree p ω = 2*(g : ℤ)-2 := by
  let D : X.Modules := moduleHomSheaf O ω rc
  let e : D ≅ ω := schemeUnitSourceHomIso ω
  have unitLine : schemeLineCharts O := fun _ => ⟨⊤,trivial,⟨Iso.refl _⟩⟩
  have dualLine : schemeLineCharts D := schemeLineCharts_internalHom O ω unitLine line
  have unitFinite := properSmoothCurve_unit_finiteCurveCohomology p dimX
  have dualFinite := properSmoothCurve_line_finiteCurveCohomology p dimX D dualLine
  have rankUnit := schemeGenericBundleRank_eq_one_of_lineCharts O unitLine
  have rankDual := schemeGenericBundleRank_eq_one_of_lineCharts D dualLine
  have eqn := schemeEndpoint_serre_dual_degree p g genus unitFinite dualFinite
    (rankDual.trans rankUnit.symm) serreUnit
  have degUnit : schemeCurveBundleDegree p O = 0 := by
    simp [schemeCurveBundleDegree,rankUnit]
  rw [degUnit, add_zero, rankUnit, Nat.cast_one, mul_one, schemeCurveBundleDegree_iso p e] at eqn
  refine ⟨?_,eqn⟩
  have euler := schemeModuleCohomologyEuler_eq_zero_sub_one p O unitFinite.1 unitFinite.2.1 unitFinite.2.2
  change schemeModuleCohomologyEuler p O = (schemeCurveCohomologyDimension p O 0 : ℤ) -
    schemeCurveCohomologyDimension p O 1 at euler
  have unitH₀ : schemeCurveCohomologyDimension p O 0 = 1 := properScheme_structureH0_finrank p
  rw [genus, unitH₀] at euler
  have h₁ : schemeCurveCohomologyDimension p O 1 = g := by omega
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p D 0
  let := schemeModuleCohomologyModule p ω 0
  let := schemeGlobalSectionsModuleOfMorphism p ω
  let := dualFinite.1
  have duality : schemeCurveCohomologyDimension p O 1 = schemeCurveCohomologyDimension p D 0 :=
    serreUnit.one.some.finrank_eq.trans (Subspace.dual_finrank_eq (K := k))
  exact (schemeModuleCohomologyEquiv₀ p ω).finrank_eq.symm.trans
    ((schemeModuleCohomologyIsoLinear p e 0).finrank_eq.symm.trans (duality.symm.trans h₁))

end Normalizer
