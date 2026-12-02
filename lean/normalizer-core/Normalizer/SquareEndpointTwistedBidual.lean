import Normalizer.SquareEndpointBundleDuality

/-! Evaluation of a finite vector bundle into its double dual with
coefficients in an invertible sheaf. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} (L ω : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

private def bidualEvalLocal (V W : X.Opens) (h : W ≤ V) (s : Γ(L, V)) :
    (moduleHomSheaf L ω rc).val.obj (op W) →ₗ[Γ(X, W)] Γ(ω, W) where
  toFun φ := moduleHomEval L ω rc
    W W le_rfl φ (L.presheaf.map (homOfLE h).op s)
  map_add' _ _ := rfl
  map_smul' a φ := by
    rw [moduleHomEval_smul]
    change X.presheaf.map (𝟙 (op W)) a • _ = a • _
    rw [X.presheaf.map_id]
    rfl

private def bidualSection (V : X.Opens) (s : Γ(L, V)) :
    (moduleHomSheaf (moduleHomSheaf L ω rc) ω rc).val.obj (op V) :=
  moduleHomMk (moduleHomSheaf L ω rc) ω
    rc V (fun W h ↦ bidualEvalLocal L ω V W h s) (by
      intro W Z h k φ
      change ω.presheaf.map (homOfLE k).op
        (moduleHomEval L ω rc
          W W le_rfl φ (L.presheaf.map (homOfLE h).op s)) = _
      have hn := moduleHomEval_natural L ω
        rc W W Z le_rfl k φ (L.presheaf.map (homOfLE h).op s)
      change _ = moduleHomEval L ω rc
        Z Z le_rfl ((moduleHomSheaf L _ rc).val.map (homOfLE k).op φ)
          (L.presheaf.map (homOfLE (k.trans h)).op s)
      rw [moduleHom_restrict]
      change ω.presheaf.map (homOfLE k).op _ = _ at hn
      rw [hn]
      congr 1
      exact (L.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op s).symm)

/-- The canonical bidual map on actual sections. -/
private def schemeSquareTwistedBidualAt (V : X.Opens) :
    L.val.obj (op V) →ₗ[X.ringCatSheaf.obj.obj (op V)] (moduleHomSheaf (moduleHomSheaf L ω rc) ω rc).val.obj (op V) where
  toFun := bidualSection L ω V
  map_add' s t := by
    apply moduleHom_ext (moduleHomSheaf L ω rc) ω rc V
    intro W h φ
    change moduleHomEval L _ rc W W le_rfl φ
      (L.presheaf.map (homOfLE h).op (s + t)) =
        moduleHomEval L _ rc W W le_rfl φ
          (L.presheaf.map (homOfLE h).op s) +
        moduleHomEval L _ rc W W le_rfl φ
          (L.presheaf.map (homOfLE h).op t)
    rw [map_add, map_add]
  map_smul' a s := by
    apply moduleHom_ext (moduleHomSheaf L ω rc) ω rc V
    intro W h φ
    rw [moduleHomEval_smul]
    change moduleHomEval L _ rc W W le_rfl φ
      (L.presheaf.map (homOfLE h).op (a • s)) = _
    rw [show L.presheaf.map (homOfLE h).op (a • s) =
      X.presheaf.map (homOfLE h).op a • L.presheaf.map (homOfLE h).op s from
        L.val.map_smul _ _ _, map_smul]
    rfl

set_option backward.isDefEq.respectTransparency true in
/-- The canonical bidual sheaf morphism is evaluation of local functionals. -/
def schemeSquareTwistedBidualMap : L ⟶ moduleHomSheaf (moduleHomSheaf L ω rc) ω rc :=
  schemeModuleSheafMapFromSections L (moduleHomSheaf (moduleHomSheaf L ω rc) ω rc)
    (fun V ↦ schemeSquareTwistedBidualAt L ω V.unop) (by
      intro V W f s
      apply moduleHom_ext (moduleHomSheaf L ω rc) ω rc W.unop
      intro Z h φ
      change moduleHomEval (moduleHomSheaf L ω rc) ω rc W.unop Z h
        (bidualSection L ω W.unop (L.presheaf.map f s)) φ =
          moduleHomEval (moduleHomSheaf L ω rc) ω rc W.unop Z h
            ((moduleHomSheaf (moduleHomSheaf L ω rc) ω rc).val.map f
              (bidualSection L ω V.unop s)) φ
      have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
      rw [hf]
      erw [moduleHom_restrict (moduleHomSheaf L ω rc)
        ω rc V.unop W.unop Z
          (leOfHom f.unop) h (bidualSection L ω V.unop s)]
      change moduleHomEval L _ rc Z Z le_rfl φ
        (L.presheaf.map (homOfLE h).op (L.presheaf.map _ s)) =
          moduleHomEval L _ rc Z Z le_rfl φ (L.presheaf.map _ s)
      congr 1
      exact (L.presheaf.map_comp_apply (homOfLE (leOfHom f.unop)).op
        (homOfLE h).op s).symm)

/-- Exact evaluation formula for the canonical bidual image, on every smaller open. -/
theorem schemeSquareTwistedBidualMap_eval (V W : X.Opens) (h : W ≤ V) (s : Γ(L, V))
    (φ : (moduleHomSheaf L ω rc).val.obj (op W)) :
    moduleHomEval (moduleHomSheaf L ω rc) ω
      rc V W h ((schemeSquareTwistedBidualMap L ω).val.app (op V) s) φ =
        moduleHomEval L ω rc
          W W le_rfl φ (L.presheaf.map (homOfLE h).op s) := rfl

/-- On a common bundle and line chart, double evaluation preserves all original coordinates. -/
theorem schemeSquareTwistedBidualMap_bijective {ι : Type u} [Fintype ι] {U V : X.Opens}
    (e : (schemeTrivialBundle X ι).over U ≅ L.over U)
    (l : (SheafOfModules.unit X.ringCatSheaf).over V ≅ ω.over V)
    (Z : X.Opens) (hu : Z ≤ U) (hv : Z ≤ V) :
    Function.Bijective ((schemeSquareTwistedBidualMap L ω).val.app (op Z)) := by
  let a := schemeBundleHomChart e l Z hu hv
  let b := schemeBundleHomChart a l Z le_rfl hv
  let c : Γ(moduleHomSheaf (moduleHomSheaf L ω rc) ω rc,Z) → (ι → Γ(X,Z)) :=
    (schemeTrivialCoordinates X ι Z) ∘ (schemeBundleChartAt b.symm Z le_rfl)
  let d : Γ(L,Z) → (ι → Γ(X,Z)) :=
    (schemeTrivialCoordinates X ι Z) ∘ (schemeBundleChartAt e.symm Z hu)
  have cb : Function.Bijective c := (schemeTrivialCoordinates X ι Z).bijective.comp
    (schemeBundleChartAt b.symm Z le_rfl).bijective
  have db : Function.Bijective d := (schemeTrivialCoordinates X ι Z).bijective.comp
    (schemeBundleChartAt e.symm Z hu).bijective
  have same : c ∘ (schemeSquareTwistedBidualMap L ω).val.app (op Z) = d := by
    funext s i
    simp only [Function.comp_apply, c, d, b, a]
    rw [schemeBundleHomChart_coordinates, schemeSquareTwistedBidualMap_eval,
      schemeBundleHomChart_basis]
    change (moduleLineFrameAt ω l Z hv).symm ((moduleLineFrameAt ω l Z hv) (((schemeTrivialProjection X ι i).val.app (op Z))
      ((schemeBundleChartAt e.symm Z hu) (L.presheaf.map (𝟙 (op Z)) s)))) = _
    rw [LinearEquiv.symm_apply_apply, L.presheaf.map_id]
    exact (schemeTrivialCoordinates_apply X ι Z _ i).symm
  have hc : Function.Bijective (c ∘ (schemeSquareTwistedBidualMap L ω).val.app (op Z)) := by
    rw [same]
    exact db
  exact (Function.Bijective.of_comp_iff' cb _).mp hc

/-- Evaluation identifies a finite locally free sheaf with its bidual relative to a line. -/
def schemeSquareTwistedBidualIso (line : schemeLineCharts ω) {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ L.over U)) :
    L ≅ moduleHomSheaf (moduleHomSheaf L ω rc) ω rc := by
  classical
  choose U hu e using charts
  choose V hv l using line
  have cover : iSup (fun x : X => U x ⊓ V x) = ⊤ := top_unique (fun x _ =>
    Opens.mem_iSup.mpr ⟨x,hu x,hv x⟩)
  have := moduleSheaf_isIso_of_cover (schemeSquareTwistedBidualMap L ω) _ cover (fun x Z j =>
    schemeSquareTwistedBidualMap_bijective L ω (e x).some (l x).some Z
      (j.trans inf_le_left) (j.trans inf_le_right))
  exact asIso (schemeSquareTwistedBidualMap L ω)

/-- An isomorphism of sources acts contravariantly on line-valued functionals. -/
def schemeModuleHomPrecomposeIso {A B : X.Modules} (e : A ≅ B) (K : X.Modules) :
    moduleHomSheaf B K rc ≅ moduleHomSheaf A K rc where
  hom := schemeModuleHomPrecompose e.hom K
  inv := schemeModuleHomPrecompose e.inv K
  hom_inv_id := by
    ext ⟨V⟩ s
    apply (moduleHomOverEquiv B K rc V).injective
    change (moduleHomOverEquiv B K rc V) ((moduleHomOverEquiv B K rc V).symm _) = _
    rw [Equiv.apply_symm_apply]
    change e.inv.over V ≫ (moduleHomOverEquiv A K rc V) ((moduleHomOverEquiv A K rc V).symm _) = _
    rw [Equiv.apply_symm_apply]
    change e.inv.over V ≫ e.hom.over V ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp (SheafOfModules.overFunctor _ V), e.inv_hom_id]
    exact (Category.id_comp _ : 𝟙 (B.over V) ≫ _ = _)
  inv_hom_id := by
    ext ⟨V⟩ s
    apply (moduleHomOverEquiv A K rc V).injective
    change (moduleHomOverEquiv A K rc V) ((moduleHomOverEquiv A K rc V).symm _) = _
    rw [Equiv.apply_symm_apply]
    change e.hom.over V ≫ (moduleHomOverEquiv B K rc V) ((moduleHomOverEquiv B K rc V).symm _) = _
    rw [Equiv.apply_symm_apply]
    change e.hom.over V ≫ e.inv.over V ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp (SheafOfModules.overFunctor _ V), e.hom_inv_id]
    exact (Category.id_comp _ : 𝟙 (A.over V) ≫ _ = _)

/-- The dual relative to ω of the actual twisted covector sheaf identifies canonically with E. -/
def schemeSquareEndpointSourceBidualIso (E ω : X.Modules) (line : schemeLineCharts ω)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U)) :
    E ≅ moduleHomSheaf (moduleTensorSheaf (schemeDualSheaf E) ω rc) ω rc :=
  schemeSquareTwistedBidualIso E ω line charts ≪≫
    schemeModuleHomPrecomposeIso (schemeCanonicalCovectorSheafIso E ω line) ω

/-- Dualizing a quotient of the covector bundle gives its canonical map back into E. -/
def schemeSquareEndpointQuotientDualInclusion (E ω : X.Modules) (line : schemeLineCharts ω)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    {Q : X.Modules} (q : moduleTensorSheaf (schemeDualSheaf E) ω rc ⟶ Q) :
    moduleHomSheaf Q ω rc ⟶ E :=
  schemeModuleHomPrecompose q ω ≫ (schemeSquareEndpointSourceBidualIso E ω line charts).inv

end Normalizer
