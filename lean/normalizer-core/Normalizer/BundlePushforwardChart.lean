import Normalizer.AffinePushforwardChart
import Normalizer.GenericSubspaceClosure
import Normalizer.CurveBundleDegree

/-! Localization of vector-bundle sections over compact opens of an integral
scheme and affine coordinate charts for their direct images. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [IsIntegral X] (L : X.Modules)
    {I : Type u} [Fintype I] (charts : ∀ x : X, ∃ T : X.Opens, x ∈ T ∧
      Nonempty ((schemeTrivialBundle X I).over T ≅ L.over T))
local notation "η" => genericPoint X

include charts in
/-- A section of a vector bundle on an open of an integral scheme is
determined by its germ at the generic point. -/
theorem schemeBundle_sections_ext_generic {V : X.Opens} {s t : Γ(L,V)}
    (h : ∀ hη : η ∈ V, L.presheaf.germ V η hη s = L.presheaf.germ V η hη t) : s = t := by
  apply TopCat.Presheaf.section_ext ⟨L.presheaf,L.isSheaf⟩ V
  intro x hx
  obtain ⟨T,hxT,⟨e⟩⟩ := charts x
  apply schemeStalkToGeneric_injective_of_frame (Fintype.equivFin I) e x hxT
  rw [schemeStalkToGeneric_germ,schemeStalkToGeneric_germ]
  exact h _

private abbrev rr {U V : X.Opens} (h : V ≤ U) (r : Γ(X,U)) := X.presheaf.map (homOfLE h).op r

include charts in
private theorem affine_clear_to_generic {U : X.Opens} (r : Γ(X,U)) (w : Γ(L,X.basicOpen r))
    (hη : η ∈ X.basicOpen r) (T : X.affineOpens) (hT : T.1 ≤ U) :
    ∃ (n : ℕ) (v : Γ(L,T.1)), ∀ a : η ∈ T.1, L.presheaf.germ T.1 η a v =
      (X.presheaf.germ U η (X.basicOpen_le r hη) r)^n • L.presheaf.germ (X.basicOpen r) η hη w := by
  let f := rr hT r
  let W := X.basicOpen f
  have e : W = T.1 ⊓ X.basicOpen r := X.basicOpen_res r (homOfLE hT).op
  have i : W ≤ T.1 := X.basicOpen_le f
  have j : W ≤ X.basicOpen r := e.le.trans inf_le_right
  let := sectionScalars L i
  have := schemeFinitePresentation_of_bundleCharts L charts
  have := affineOpen_localizes L T.2 f i rfl
  obtain ⟨n,s,hs⟩ := IsLocalizedModule.Away.surj (sectionRestriction L i) f (L.val.map (homOfLE j).op w)
  refine ⟨n,s,fun a => ?_⟩
  have aW : η ∈ W := e.symm ▸ (show η ∈ T.1 ⊓ X.basicOpen r from ⟨a,hη⟩)
  have H := congrArg (L.presheaf.germ W η aW) hs
  change L.presheaf.germ W η aW ((X.presheaf.map (homOfLE i).op (f ^ n)) • L.val.map (homOfLE j).op w) =
    L.presheaf.germ W η aW (L.val.map (homOfLE i).op s) at H
  rw [schemeModule_germ_smul,TopCat.Presheaf.germ_res_apply, map_pow] at H
  change L.presheaf.germ T.1 η a s = _
  change _ • L.presheaf.germ W η aW (L.presheaf.map (homOfLE j).op w) = L.presheaf.germ W η aW (L.presheaf.map (homOfLE i).op s) at H
  simpa only [f,rr,TopCat.Presheaf.germ_res_apply] using H.symm

include charts in
/-- On a compact open, multiplying a section on a principal subopen by a
single power extends it over the original open. -/
theorem schemeBundle_clear_denominator {U : X.Opens} (hU : IsCompact (U : Set X))
    (r : Γ(X,U)) (w : Γ(L,X.basicOpen r)) :
    ∃ (n : ℕ) (s : Γ(L,U)), L.val.map (homOfLE (X.basicOpen_le r)).op s =
      rr (X.basicOpen_le r) (r^n) • w := by
  classical
  by_cases hη : η ∈ X.basicOpen r
  · obtain ⟨S,hfin,hs⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp ⟨hU,U.isOpen⟩
    let := hfin.fintype
    let V (i : S) := i.val.val
    have hc : U = iSup V := by ext1; simpa [V] using hs
    have hV (i : S) : V i ≤ U := hc ▸ le_iSup V i
    choose n z hz using fun i : S => affine_clear_to_generic L charts r w hη i.val (hV i)
    let m := Finset.univ.sup n
    let d (i : S) := rr (hV i) (r^(m-n i)) • z i
    let l := X.presheaf.germ U η (X.basicOpen_le r hη) r
    let v := L.presheaf.germ (X.basicOpen r) η hη w
    have hgen (i : S) (h : η ∈ V i) : L.presheaf.germ (V i) η h (d i) = l^m • v := by
      dsimp only [d,rr]
      rw [schemeModule_germ_smul,TopCat.Presheaf.germ_res_apply,map_pow,hz i h,smul_smul,← pow_add,
        Nat.sub_add_cancel (show n i ≤ m from Finset.le_sup (Finset.mem_univ i))]
    let P : TopCat.Sheaf AddCommGrpCat X := ⟨L.presheaf,L.isSheaf⟩
    have compat : TopCat.Presheaf.IsCompatible P.obj V d := by
      intro i j
      apply schemeBundle_sections_ext_generic L charts
      intro h
      change L.presheaf.germ _ η h (L.presheaf.map (homOfLE inf_le_left).op (d i)) =
        L.presheaf.germ _ η h (L.presheaf.map (homOfLE inf_le_right).op (d j))
      rw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,hgen,hgen]
    obtain ⟨s,hs,_⟩ := P.existsUnique_gluing' V U (fun i => homOfLE (hV i)) hc.le d compat
    refine ⟨m,s,schemeBundle_sections_ext_generic L charts fun a => ?_⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc ▸ X.basicOpen_le r hη)
    have eqn := congrArg (L.presheaf.germ (V i) η hi) (hs i)
    change L.presheaf.germ (V i) η hi (L.presheaf.map (homOfLE (hV i)).op s) = _ at eqn
    change L.presheaf.germ _ η a (L.presheaf.map _ s) = _
    rw [TopCat.Presheaf.germ_res_apply,schemeModule_germ_smul,TopCat.Presheaf.germ_res_apply,map_pow]
    exact ((L.presheaf.germ_res_apply (homOfLE (hV i)) η hi s).symm.trans eqn).trans (hgen i hi)
  · exact ⟨0,0,schemeBundle_sections_ext_generic L charts fun a => (hη a).elim⟩


include charts in
/-- Over a compact open, the actual restriction map of a vector bundle to a
principal subopen is the module localization at the defining function. -/
theorem schemeBundle_localizes_on_compact {U W : X.Opens} (hU : IsCompact (U : Set X))
    (r : Γ(X,U)) (h : W ≤ U) (hw : W = X.basicOpen r) :
    letI := sectionScalars L h
    IsLocalizedModule.Away r (sectionRestriction L h) := by
  subst W
  let := sectionScalars L h
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · exact (Module.End.isUnit_iff _).mpr (IsUnit.smul_bijective (β := Γ(L,X.basicOpen r)) (RingedSpace.isUnit_res_basicOpen X.toRingedSpace r))
  · intro w
    obtain ⟨n,s,hs⟩ := schemeBundle_clear_denominator L charts hU r w
    exact ⟨n,s,hs.symm⟩
  · intro s hs
    by_cases a : η ∈ X.basicOpen r
    · have hh := congrArg (L.presheaf.germ _ η a) hs
      change L.presheaf.germ _ η a (L.presheaf.map (homOfLE h).op s) = _ at hh
      rw [TopCat.Presheaf.germ_res_apply,map_zero] at hh
      have eqn : s = 0 := schemeBundle_sections_ext_generic L charts (fun _ => hh.trans (map_zero _).symm)
      exact ⟨0,by simp [eqn]⟩
    · have e : X.basicOpen r = ⊥ := bot_unique (fun y hy => (a ((genericPoint_specializes y).mem_open (X.basicOpen r).isOpen hy)).elim)
      obtain ⟨n,hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU r).mpr e
      exact ⟨n,by rw [hn,zero_smul]⟩

section DirectImage
variable {B : Scheme.{u}} (q : X ⟶ B) [QuasiCompact q]
include charts in
/-- The direct image of a bundle from an integral scheme localizes on
principal subopens of each affine base chart of a quasi-compact morphism. -/
theorem bundlePushforward_localizes {U W : B.Opens} (hU : IsAffineOpen U) (r : Γ(B,U))
    (h : W ≤ U) (hw : W = B.basicOpen r) :
    let P := (Scheme.Modules.pushforward q).obj L
    letI := sectionScalars P h
    IsLocalizedModule.Away r (sectionRestriction P h) := by
  let P := (Scheme.Modules.pushforward q).obj L
  let hr : q ⁻¹ᵁ W ≤ q ⁻¹ᵁ U := fun _ hx => h hx
  let := (q.app U).hom.toAlgebra
  let := sectionScalars P h
  let := sectionScalars L hr
  have loc := schemeBundle_localizes_on_compact L charts
    (q.isCompact_preimage hU.isCompact) (q.app U r) hr
    (hw ▸ q.preimage_basicOpen r)
  let : Module Γ(B,U) Γ(L,q ⁻¹ᵁ U) := inferInstanceAs (Module Γ(B,U) Γ((Scheme.Modules.pushforward q).obj L,U))
  let : Module Γ(B,U) Γ(L,q ⁻¹ᵁ W) := sectionScalars ((Scheme.Modules.pushforward q).obj L) h
  have : IsScalarTower Γ(B,U) Γ(X,q ⁻¹ᵁ U) Γ(L,q ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(B,U) Γ(X,q ⁻¹ᵁ U) Γ(L,q ⁻¹ᵁ W) := by
    apply IsScalarTower.of_algebraMap_smul
    intro c m
    change (X.presheaf.map (homOfLE hr).op) ((q.app U) c) • m =
      (q.app W) ((B.presheaf.map (homOfLE h).op) c) • m
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    exact congrArg (fun f : Γ(B,U) ⟶ Γ(X,q ⁻¹ᵁ W) => f c • m) (q.naturality (homOfLE h).op).symm
  exact IsLocalizedModule.restrictScalars_powers r (sectionRestriction L hr) (h := loc)

/-- On every affine chart, the direct image is the sheaf associated to the
actual section module. -/
def bundlePushforward_chartIso (U : B.affineOpens) :
    ((Scheme.Modules.pushforward q).obj L).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B,U.1) Γ((Scheme.Modules.pushforward q).obj L,U.1)) := by
  let P := (Scheme.Modules.pushforward q).obj L
  let M := P.restrict U.2.fromSpec
  have : IsIso M.fromTildeΓ := (isIso_fromTildeΓ_iff_isLocalizing M).mpr fun r =>
    (affineOpen_localizes_iff P U.2 r (B.basicOpen_le r) rfl).mp
      (bundlePushforward_localizes L charts q U.2 r (B.basicOpen_le r) rfl)
  exact (asIso M.fromTildeΓ).symm ≪≫ (tilde.functor _).mapIso (affineTopEquiv P U.2).toModuleIso
end DirectImage
end Normalizer
