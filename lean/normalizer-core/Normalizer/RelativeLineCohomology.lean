import Normalizer.LineDegreeAdditivity
import Normalizer.PositiveGenusGonality
import Normalizer.SimultaneousGoodFibre
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.LocallyConstant.Basic

/-! Section and cohomology dimensions of a generically effective degree-one
relative line on all geometric fibres of a smooth proper curve family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

/-- The dimension of actual sheaf cohomology over the specified base field. -/
def schemeCurveCohomologyDimension {C : Scheme.{u}} {k : Type u} [Field k]
    (p : C ⟶ Spec (.of k)) (F : C.Modules) (n : ℕ) : ℕ :=
  Module.finrank k ((schemeModuleCohomologyGraded p F) n)

private theorem degreeOne_h0_h1 {C : Scheme.{u}} [IsIntegral C] {k : Type u}
    [Field k] [IsAlgClosed k] (p : C ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (dimC : topologicalKrullDim C ≤ 1) (J : C.Modules) (hJ : schemeLineCharts J)
    (hg : 0 < schemeCurveCohomologyDimension p (SheafOfModules.unit C.ringCatSheaf) 1)
    (hd : schemeCohomologicalLineDegree p J = 1)
    (hpos : 0 < schemeCurveCohomologyDimension p J 0) :
    schemeCurveCohomologyDimension p J 0 = 1 ∧
      schemeCurveCohomologyDimension p J 1 + 1 =
        schemeCurveCohomologyDimension p (SheafOfModules.unit C.ringCatSheaf) 1 := by
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p J 0
  let := schemeModuleCohomologyModule p J 1
  let := schemeGlobalSectionsModuleOfMorphism p J
  obtain ⟨o₀,o₁,ov⟩ := properSmoothCurve_unit_finiteCurveCohomology p dimC
  obtain ⟨j₀,j₁,jv⟩ := properSmoothCurve_line_finiteCurveCohomology p dimC J hJ
  have hn : Nontrivial (Sheaf.H ((schemeModulesToAbelianSheaves C).obj O) 1) :=
    Module.finrank_pos_iff.mp hg
  have hle := properSmoothCurve_degreeOne_lineSections_finrank_le_one_of_positiveGenus
    J hJ p dimC hn hd.le
  have hzero : schemeCurveCohomologyDimension p J 0 = 1 := by
    have hcmp : schemeCurveCohomologyDimension p J 0 = Module.finrank k Γ(J, ⊤) :=
      (schemeModuleCohomologyEquiv₀ p J).finrank_eq
    omega
  refine ⟨hzero, ?_⟩
  change schemeModuleCohomologyEuler p J - schemeModuleCohomologyEuler p O = 1 at hd
  rw [schemeModuleCohomologyEuler_eq_zero_sub_one p J j₀ j₁ jv,
    schemeModuleCohomologyEuler_eq_zero_sub_one p O o₀ o₁ ov, properScheme_structureH0_finrank p] at hd
  change (schemeCurveCohomologyDimension p J 0 : ℤ) - schemeCurveCohomologyDimension p J 1 -
    (1 - schemeCurveCohomologyDimension p O 1) = 1 at hd
  change _ = schemeCurveCohomologyDimension p O 1
  omega

variable {X B : Scheme.{u}}

/-- The geometric point above a scheme point, using the algebraic closure of
its residue field. -/
def schemeGeometricPointAt (B : Scheme.{u}) (b : B) :
    Spec (.of (AlgebraicClosure (B.residueField b))) ⟶ B :=
  Spec.map (CommRingCat.ofHom (algebraMap (B.residueField b) (AlgebraicClosure (B.residueField b)))) ≫
    B.fromSpecResidueField b

/-- The actual geometric fibre of a family at a point of its base. -/
abbrev schemeGeometricFibreAt (π : X ⟶ B) (b : B) := pullback π (schemeGeometricPointAt B b)

/-- The structure map of the geometric fibre to its algebraically closed field. -/
abbrev schemeGeometricFibreMap (π : X ⟶ B) (b : B) :
    schemeGeometricFibreAt π b ⟶ Spec (.of (AlgebraicClosure (B.residueField b))) :=
  pullback.snd π (schemeGeometricPointAt B b)

/-- The pullback of the given global sheaf to its geometric fibre. -/
abbrev schemeGeometricFibreModule (π : X ⟶ B) (J : X.Modules) (b : B) :
    (schemeGeometricFibreAt π b).Modules :=
  (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b))).obj J

/-- The dimension of a fibre cohomology group for one specified global sheaf. -/
def schemeGeometricFibreCohomologyDimension (π : X ⟶ B) (J : X.Modules) (n : ℕ) (b : B) : ℕ :=
  schemeCurveCohomologyDimension (schemeGeometricFibreMap π b) (schemeGeometricFibreModule π J b) n

/-- The genus of the actual geometric fibre, measured by first structure-sheaf cohomology. -/
def schemeGeometricFibreGenus (π : X ⟶ B) (b : B) : ℕ :=
  schemeCurveCohomologyDimension (schemeGeometricFibreMap π b)
    (SheafOfModules.unit (schemeGeometricFibreAt π b).ringCatSheaf) 1

/-- The cohomological degree of the pullback of the specified global line. -/
def schemeGeometricFibreLineDegree (π : X ⟶ B) (J : X.Modules) (b : B) : ℤ :=
  schemeCohomologicalLineDegree (schemeGeometricFibreMap π b) (schemeGeometricFibreModule π J b)

/-- A degree-one relative line with a section on the geometric generic fibre
has one section on each geometric fibre, and its first cohomology has
dimension one less than the fibre genus. The input semicontinuity and local
degree constancy concern the actual pullbacks of this single global line. -/
theorem properSmoothFamily_effectiveDegreeOneLine_geometricFibreCohomology
    [IsIntegral B] (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (J : X.Modules) (hJ : schemeLineCharts J)
    (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b)
    (usc : UpperSemicontinuous (schemeGeometricFibreCohomologyDimension π J 0))
    (degree_locally_constant : IsLocallyConstant (schemeGeometricFibreLineDegree π J))
    (degree_generic : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0) (b : B) :
    schemeGeometricFibreCohomologyDimension π J 0 b = 1 ∧
      schemeGeometricFibreCohomologyDimension π J 1 b + 1 = schemeGeometricFibreGenus π b := by
  have hi (a : B) : IsIntegral (schemeGeometricFibreAt π a) :=
    GeometricallyIntegral.geometrically_isIntegral (f := π) (schemeGeometricPointAt B a)
      (pullback.fst _ _) (pullback.snd _ _) (.of_hasPullback _ _)
  have hl (a : B) : schemeLineCharts (schemeGeometricFibreModule π J a) :=
    schemePullback_lineCharts _ J hJ
  let η := genericPoint B
  let C := schemeGeometricFibreAt π η
  let L := schemeGeometricFibreModule π J η
  let q := schemeGeometricFibreMap π η
  let K := AlgebraicClosure (B.residueField η)
  let := schemeModuleCohomologyModule q L 0
  let := schemeGlobalSectionsModuleOfMorphism q L
  have hfin := (properSmoothCurve_line_finiteCurveCohomology q (dimC η) L (hl η)).1
  have : Module.Finite K Γ(L, ⊤) := Module.Finite.equiv (schemeModuleCohomologyEquiv₀ q L)
  have hpos : 0 < schemeGeometricFibreCohomologyDimension π J 0 η := by
    change 0 < Module.finrank K (Sheaf.H ((schemeModulesToAbelianSheaves C).obj L) 0)
    rw [(schemeModuleCohomologyEquiv₀ q L).finrank_eq]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr effective
  have hb := genericPoint_le_of_upperSemicontinuous _ usc b
  exact degreeOne_h0_h1 (schemeGeometricFibreMap π b) (dimC b) _ (hl b) (genus b)
    ((degree_locally_constant.apply_eq_of_preconnectedSpace b η).trans degree_generic)
    (lt_of_lt_of_le hpos hb)

end Normalizer
