import Normalizer.RelativeDirectImageLine
import Normalizer.RankSevenBracketExclusion

/-! A line pulled up from the base is trivial on the whole geometric fibre. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {X B : Scheme.{u}}

private def homOfTop {P Q : X.Modules} (f : P.over ⊤ ⟶ Q.over ⊤) : P ⟶ Q where
  val := {
    app := fun V => f.val.app (op (Over.mk (homOfLE (show V.unop ≤ ⊤ from le_top))))
    naturality := by
      intro V W i
      let g : Over.mk (homOfLE (show W.unop ≤ ⊤ from le_top)) ⟶
          Over.mk (homOfLE (show V.unop ≤ ⊤ from le_top)) := Over.homMk i.unop
      exact f.val.naturality g.op }

/-- A frame is a global isomorphism when its chart is the entire scheme. -/
def schemeIsoOfTopChart {P Q : X.Modules} (e : P.over ⊤ ≅ Q.over ⊤) : P ≅ Q where
  hom := homOfTop e.hom
  inv := homOfTop e.inv
  hom_inv_id := by
    ext V s
    let F := SheafOfModules.evaluation (X.ringCatSheaf.over ⊤) (op (Over.mk (homOfLE (show V ≤ ⊤ from le_top))))
    exact (F.mapIso e).toLinearEquiv.symm_apply_apply s
  inv_hom_id := by
    ext V s
    let F := SheafOfModules.evaluation (X.ringCatSheaf.over ⊤) (op (Over.mk (homOfLE (show V ≤ ⊤ from le_top))))
    exact (F.mapIso e).toLinearEquiv.apply_symm_apply s

/-- A line over a field has a global frame, obtained by taking the chart
at the unique point of its spectrum. -/
theorem schemeLineOnField_exists_frame {k : Type u} [Field k]
    (P : (Spec (.of k)).Modules) (hP : schemeLineCharts P) :
    Nonempty (SheafOfModules.unit (Spec (.of k)).ringCatSheaf ≅ P) := by
  obtain ⟨U,hx,⟨e⟩⟩ := hP default
  have h : U = ⊤ := top_unique fun x _ => (Subsingleton.elim (default : Spec (.of k)) x) ▸ hx
  subst U
  exact ⟨schemeIsoOfTopChart e⟩

/-- The pullback of a base line is globally trivial on the full geometric
fibre, even when the line has no global frame on the base. -/
theorem schemeGeometricFibre_baseLine_exists_frame (π : X ⟶ B) (P : B.Modules)
    (hP : schemeLineCharts P) (b : B) :
    Nonempty (SheafOfModules.unit (schemeGeometricFibreAt π b).ringCatSheaf ≅
      schemeGeometricFibreModule π ((Scheme.Modules.pullback π).obj P) b) := by
  let t := schemeGeometricPointAt B b
  let q := schemeGeometricFibreMap π b
  let i := Limits.pullback.fst π t
  obtain ⟨e⟩ := schemeLineOnField_exists_frame ((Scheme.Modules.pullback t).obj P)
    (schemePullback_lineCharts t P hP)
  exact ⟨(asIso (SheafOfModules.pullbackObjUnitToUnit q.toRingCatSheafHom)).symm ≪≫
    (Scheme.Modules.pullback q).mapIso e ≪≫ (Scheme.Modules.pullbackComp q t).app P ≪≫
    (Scheme.Modules.pullbackCongr (Limits.pullback.condition (f := π) (g := t)).symm).app P ≪≫
    (Scheme.Modules.pullbackComp i π).symm.app P⟩

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- On a curve a line of homomorphisms from a globally trivial line has
the same degree as its target. -/
theorem schemeLineHom_degree_of_sourceFrame {k : Type u} [Field k] (q : X ⟶ Spec (.of k))
    (A J : X.Modules) (e : O ≅ A) :
    schemeCohomologicalLineDegree q (moduleHomSheaf A J rc) = schemeCohomologicalLineDegree q J :=
  schemeCohomologicalLineDegree_iso q (schemeIsoOfTopChart
    (schemeModuleHomFrameIso A J rc ((SheafOfModules.overFunctor X.ringCatSheaf ⊤).mapIso e)))

end Normalizer
