import Normalizer.SheafStalkCokernel

/-! Simultaneous local lifting of a finite family of sections. -/
noncomputable section
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
/-- Stalk surjectivity supplies simultaneous lifts of finitely many prescribed
sections on one neighbourhood, including when the indexing type is empty. -/
theorem schemeSections_lift_near_of_surjective_stalkMap {X : Scheme.{u}} {E F : X.Modules}
    (q : E ⟶ F) (x : X) (surj : Function.Surjective (schemeModuleStalkMap q x))
    (U : X.Opens) (hx : x ∈ U) {ι : Type*} [Finite ι] (s : ι → Γ(F,U)) :
    ∃ (V : X.Opens) (_ : x ∈ V) (h : V ≤ U) (z : ι → Γ(E,V)),
      ∀ i, q.app V (z i) = F.presheaf.map (homOfLE h).op (s i) := by
  classical
  have lift (i : ι) : ∃ (V : X.Opens) (_ : x ∈ V) (h : V ≤ U) (a : Γ(E,V)),
      q.app V a = F.presheaf.map (homOfLE h).op (s i) := by
    obtain ⟨v,hv⟩ := surj (F.presheaf.germ U x hx (s i))
    obtain ⟨W,hw,a,rfl⟩ := E.presheaf.exists_germ_eq v
    rw [schemeModuleStalkMap_germ] at hv
    obtain ⟨Z,hz,j,k,hjk⟩ := F.presheaf.germ_eq x hw hx (q.app W a) (s i) hv
    exact ⟨Z,hz,leOfHom k,E.presheaf.map j.op a,
      (PresheafOfModules.naturality_apply q.val j.op a).trans hjk⟩
  choose W hw inc a eqn using lift
  let V := U ⊓ ⨅ i, W i
  have sub (i : ι) : V ≤ W i := inf_le_right.trans (iInf_le _ i)
  have mem : x ∈ V := ⟨hx,by change x ∈ ((⨅ i, W i : X.Opens) : Set X); rw [Opens.coe_iInf]; exact Set.mem_iInter.mpr hw⟩
  refine ⟨V,mem,inf_le_left,fun i => E.presheaf.map (homOfLE (sub i)).op (a i),fun i => ?_⟩
  refine (PresheafOfModules.naturality_apply q.val (homOfLE (sub i)).op (a i)).trans ?_
  change F.presheaf.map _ (q.app (W i) (a i)) = _
  rw [eqn,← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

end Normalizer
