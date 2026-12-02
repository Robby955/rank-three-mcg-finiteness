import Normalizer.SectionStalkSaturation
import Mathlib.Algebra.Module.Torsion.Basic

/-! The actual saturated image subsheaf of a single section on an integral scheme. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Opposite

private def saturatedSpan {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] (v : M) : Submodule R M :=
  let S := Submodule.span R {v}
  (Submodule.torsion R (M ⧸ S)).comap S.mkQ

private theorem mem_saturatedSpan {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] {v m : M} :
    m ∈ saturatedSpan (R := R) v ↔ ∃ (r : R), r ≠ 0 ∧ r • m ∈ Submodule.span R {v} := by
  let S := Submodule.span R {v}
  change S.mkQ m ∈ Submodule.torsion R (M ⧸ S) ↔ _
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, nonZeroDivisors.ne_zero r.property, ?_⟩
    apply (Submodule.Quotient.mk_eq_zero S).mp
    exact hr
  · rintro ⟨r, hr, hm⟩
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, (Submodule.Quotient.mk_eq_zero S).mpr hm⟩

universe u
variable {X : Scheme.{u}} [IsIntegral X] (G : X.Modules) (s : Γ(G, ⊤))

private def saturatedSectionPresheaf : G.val.Submodule where
  obj V := {
    carrier := {t | ∀ (x : X) (hx : x ∈ V.unop), G.presheaf.germ V.unop x hx t ∈
      saturatedSpan (R := X.presheaf.stalk x) (G.presheaf.germ ⊤ x trivial s)}
    zero_mem' := by intro x hx; rw [map_zero]; exact Submodule.zero_mem _
    add_mem' := by
      intro t v ht hv x hx
      rw [map_add]
      exact Submodule.add_mem _ (ht x hx) (hv x hx)
    smul_mem' := by
      intro r t ht x hx
      rw [schemeModule_germ_smul]
      exact Submodule.smul_mem _ _ (ht x hx) }
  map := by
    intro U V i t ht x hx
    change G.presheaf.germ V.unop x hx (G.presheaf.map i t) ∈ _
    exact (G.presheaf.germ_res_apply i.unop x hx t) ▸ ht x (i.unop.le hx)

/-- Sections whose germs lie in the saturation of the original section's span form a subsheaf. -/
def schemeSaturatedSectionImage : G.Submodule where
  toSubmodule := saturatedSectionPresheaf G s
  isSheaf := by
    intro U t ht x hx
    obtain ⟨V, i, hi, hV⟩ := ht x hx
    have h := hi x hV
    exact (G.presheaf.germ_res_apply i x hV t) ▸ h

/-- Membership in the saturated subsheaf is stalkwise divisibility by a nonzero scalar. -/
theorem schemeSaturatedSectionImage_mem (V : X.Opens) (t : Γ(G, V)) :
    t ∈ (schemeSaturatedSectionImage G s).obj (op V) ↔ ∀ (x : X) (hx : x ∈ V),
      ∃ r : X.presheaf.stalk x, r ≠ 0 ∧ r • G.presheaf.germ V x hx t ∈
        Submodule.span (X.presheaf.stalk x) {G.presheaf.germ ⊤ x trivial s} :=
  forall_congr' fun _ => forall_congr' fun _ => mem_saturatedSpan

/-- The original global section lifts to its saturated image. -/
def schemeSaturatedSectionLift : Γ((schemeSaturatedSectionImage G s).toSheafOfModules, ⊤) :=
  ⟨s, fun x _ => mem_saturatedSpan.mpr ⟨1, one_ne_zero, by
    rw [one_smul]; exact Submodule.mem_span_singleton_self _⟩⟩

/-- The lift maps back to the prescribed section under the actual inclusion. -/
theorem schemeSaturatedSectionLift_spec :
    (schemeSaturatedSectionImage G s).ι.val.app (op ⊤) (schemeSaturatedSectionLift G s) = s := rfl

/-- The stalk of the saturated image is the saturation of the stalk image. A local
relation can be represented on a neighborhood and its nonzero denominator stays
nonzero in all stalks of that neighborhood by integrality. -/
theorem schemeSaturatedSectionImage_stalk (x : X) (m : G.presheaf.stalk x) :
    m ∈ (schemeModuleStalkMap (schemeSaturatedSectionImage G s).ι x).range ↔
      ∃ r : X.presheaf.stalk x, r ≠ 0 ∧ r • m ∈
        Submodule.span (X.presheaf.stalk x) {G.presheaf.germ ⊤ x trivial s} := by
  let N := schemeSaturatedSectionImage G s
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨U, hx, t, rfl⟩ := (Scheme.Modules.presheaf N.toSheafOfModules).exists_germ_eq v
    rw [schemeModuleStalkMap_germ]
    exact mem_saturatedSpan.mp (t.property x hx)
  · rintro ⟨r, hr, hm⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    obtain ⟨U, hxU, t, rfl⟩ := G.presheaf.exists_germ_eq m
    obtain ⟨V, hVU, hxV, d, rfl⟩ := X.presheaf.exists_le_germ_eq r hxU
    obtain ⟨W, hxW, c, rfl⟩ := X.presheaf.exists_germ_eq a
    let tV := G.presheaf.map (homOfLE hVU).op t
    let sW := G.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op s
    have he : G.presheaf.germ W x hxW (c • sW) = G.presheaf.germ V x hxV (d • tV) := by
      simpa only [schemeModule_germ_smul, sW, tV, TopCat.Presheaf.germ_res_apply] using! ha
    obtain ⟨T, hxT, i, j, he⟩ := G.presheaf.germ_eq x hxW hxV _ _ he
    let b := G.presheaf.map j.op tV
    have hb : b ∈ N.obj (op T) := by
      intro y hy
      apply mem_saturatedSpan.mpr
      refine ⟨X.presheaf.germ V y (j.le hy) d, ?_, Submodule.mem_span_singleton.mpr
        ⟨X.presheaf.germ W y (i.le hy) c, ?_⟩⟩
      · intro hz
        obtain hd : d = 0 := (germ_injective_of_isIntegral X y (j.le hy))
          (hz.trans (map_zero _).symm)
        exact hr (hd ▸ map_zero _)
      · have h := congrArg (G.presheaf.germ T y hy) he
        simpa only [TopCat.Presheaf.germ_res_apply, schemeModule_germ_smul, sW, b] using h
    refine ⟨(Scheme.Modules.presheaf N.toSheafOfModules).germ T x hxT (⟨b, hb⟩ : N.obj (op T)), ?_⟩
    rw [schemeModuleStalkMap_germ]
    change G.presheaf.germ T x hxT (G.presheaf.map j.op tV) = _
    simp only [tV, TopCat.Presheaf.germ_res_apply]

/-- The actual quotient by the saturated image has torsion-free stalks. -/
theorem schemeSaturatedSectionImage_quotient_torsionFree (x : X) :
    Module.IsTorsionFree (X.presheaf.stalk x)
      ((Scheme.Modules.presheaf (Limits.cokernel (schemeSaturatedSectionImage G s).ι)).stalk x) := by
  let N := schemeSaturatedSectionImage G s
  have : Mono (X := (N.toSheafOfModules : X.Modules)) N.ι := inferInstanceAs (Mono N.ι)
  apply sheaf_cokernel_stalk_isTorsionFree_of_saturated
  intro r hr v hv
  obtain ⟨t, ht, hh⟩ := (schemeSaturatedSectionImage_stalk G s x _).1 hv
  exact (schemeSaturatedSectionImage_stalk G s x _).2
    ⟨t * r, mul_ne_zero ht hr, by simpa only [smul_smul] using hh⟩

end Normalizer
