import Normalizer.RelativeLineClosure
import Normalizer.LineCokernelBaseChange

/-! Clearing the poles of a local frame on a locally factorial total space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {X : Scheme.{u}}
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)

private theorem over_isIso_of_bijective {A B : X.Modules} (f : A ⟶ B) (U : X.Opens)
    (bij : ∀ V : X.Opens, V ≤ U → Function.Bijective (f.app V)) : IsIso (f.over U) := by
  let F := SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U)
  let e : A.over U ≅ B.over U := F.preimageIso (PresheafOfModules.isoMk (fun V =>
    (LinearEquiv.ofBijective (f.val.app (op V.unop.left)).hom (bij V.unop.left V.unop.hom.le)).toModuleIso)
    (fun _ _ g => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      exact PresheafOfModules.naturality_apply f.val g.unop.left.op t))
  have h : e.hom = f.over U := by rfl
  rw [← h]
  infer_instance

private theorem over_isIso_of_hits_frame [IsIntegral X] {A L : X.Modules} (f : A ⟶ L)
    (hA : schemeLineCharts A) (hL : schemeLineCharts L) {U : X.Opens}
    (x : X) (hx : x ∈ U) (e : (O).over U ≅ L.over U) (a : Γ(A,U))
    (ha : f.app U a = moduleLineFrameAt L e U le_rfl 1) : IsIso (f.over U) := by
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  have hf : f ≠ 0 := by
    intro h
    have hz : f.app U a = 0 := h ▸ rfl
    have h10 : (1 : Γ(X,U)) = 0 := (moduleLineFrameAt L e U le_rfl).injective
      (ha.symm.trans (hz.trans (map_zero _).symm))
    exact one_ne_zero h10
  have := schemeLineMorphism_mono_of_ne_zero f hA hL hf
  apply over_isIso_of_bijective
  intro V h
  refine ⟨(ModuleCat.mono_iff_injective ((SheafOfModules.evaluation X.ringCatSheaf (op V)).map f)).mp inferInstance, ?_⟩
  intro t
  let c := moduleLineFrameAt L e V h
  let a' : Γ(A,V) := A.val.map (homOfLE h).op a
  have he : f.app V a' = c 1 := by
    change f.val.app (op V) (A.val.map (homOfLE h).op a) = _
    rw [PresheafOfModules.naturality_apply]
    change L.val.map (homOfLE h).op (f.app U a) = _
    rw [ha, moduleLineFrameAt_restrict, map_one]
  let r : Γ(X,V) := c.symm t
  refine ⟨r • a', ?_⟩
  rw [Scheme.Modules.Hom.app_smul, he, ← c.map_smul]
  simpa only [smul_eq_mul,mul_one] using c.apply_symm_apply t

private abbrev Idx := ULift.{u} Bool
private def components (L : X.Modules) (i : Idx.{u}) : X.Modules :=
  match i.down with | false => O | true => L

/-- Near any specified point of a locally factorial integral scheme, a line
and the structure sheaf have a common global subline whose two inclusions
are both isomorphisms on a neighbourhood of that point. -/
theorem schemeLocallyFactorial_commonLine_chart [IsIntegral X] [IsLocallyNoetherian X]
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (J : X.Modules) (hJ : schemeLineCharts J) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ (A : X.Modules) (f : A ⟶ O) (j : A ⟶ J),
      schemeLineCharts A ∧ IsIso (f.over U) ∧ IsIso (j.over U) := by
  classical
  let B := components J
  let E : X.Modules := ⨁ B
  let i : Idx.{u} := ⟨false⟩
  let k : Idx.{u} := ⟨true⟩
  have hik : i ≠ k := by decide
  have charts : ∀ y : X, ∃ V : X.Opens, y ∈ V ∧
      Nonempty ((schemeTrivialBundle X Idx.{u}).over V ≅ E.over V) := by
    intro y
    obtain ⟨V,hy,⟨d⟩⟩ := hJ y
    let F := SheafOfModules.overFunctor X.ringCatSheaf V
    have : F.Additive := ⟨rfl⟩
    have pres (D : Idx.{u} → X.Modules) : PreservesBiproduct D F := {
      preserves := fun hb => ⟨isBilimitOfTotal _ (by
        simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
        erw [← F.map_sum, ← F.map_id, IsBilimit.total hb])⟩ }

    have iso (b : Idx.{u}) : (F.obj (O)) ≅ F.obj (B b) := by
      rcases b with ⟨_ | _⟩
      · exact Iso.refl _
      · exact d
    exact ⟨V,hy,⟨F.mapBiproduct (fun _ : Idx.{u} => O) ≪≫ biproduct.mapIso iso ≪≫ (F.mapBiproduct B).symm⟩⟩
  obtain ⟨U,hx,⟨d⟩⟩ := hJ x
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  let η := genericPoint X
  have hη : η ∈ U := (genericPoint_specializes x).mem_open U.isOpen hx
  let z := moduleLineFrameAt J d U le_rfl 1
  let t : Γ(E,U) := (biproduct.ι B i).app U (1 : Γ(X,U)) + (biproduct.ι B k).app U z
  let fst : E ⟶ O := biproduct.π B i
  let snd : E ⟶ J := biproduct.π B k
  have hfst : fst.app U t = (1 : Γ(X,U)) := by
    dsimp only [t]
    rw [map_add]
    change ((biproduct.ι B i ≫ biproduct.π B i).val.app (op U)) _ +
      ((biproduct.ι B k ≫ biproduct.π B i).val.app (op U)) _ = _
    simp [hik.symm]
    exact add_zero _
  have hsnd : snd.app U t = z := by
    dsimp only [t]
    rw [map_add]
    change ((biproduct.ι B i ≫ biproduct.π B k).val.app (op U)) _ +
      ((biproduct.ι B k ≫ biproduct.π B k).val.app (op U)) _ = _
    simp [hik]
    exact zero_add _
  let v := E.presheaf.germ U η hη t
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun w => schemeUnitStalkEquiv η (schemeModuleStalkMap fst η w)) h
    change schemeUnitStalkEquiv η (schemeModuleStalkMap fst η (E.presheaf.germ U η hη t)) = _ at h'
    rw [schemeModuleStalkMap_germ, schemeUnitStalkEquiv_germ, hfst, map_one, map_zero, map_zero] at h'
    exact one_ne_zero h'
  let S := schemeGenericSubspaceClosure E (Submodule.span X.functionField {v})
  let A := S.toSheafOfModules
  have hA := schemeGenericLineClosure_lineCharts factorial charts v hv
  let f : A ⟶ O := S.ι ≫ fst
  let j : A ⟶ J := S.ι ≫ snd
  let a : Γ(A,U) := ⟨t, fun _ => Submodule.subset_span (Set.mem_singleton v)⟩
  have unitCharts : schemeLineCharts (O : X.Modules) := fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩
  exact ⟨U,hx,A,f,j,hA,over_isIso_of_hits_frame f hA unitCharts x hx (Iso.refl _) a hfst,
    over_isIso_of_hits_frame j hA hJ x hx d a hsnd⟩

end Normalizer
