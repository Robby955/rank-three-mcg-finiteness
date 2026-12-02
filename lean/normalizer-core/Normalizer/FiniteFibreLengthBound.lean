import Normalizer.CommonLineFibreDegree
import Normalizer.GeometricFibreLineFrame

/-! Uniform bounds on the geometric fibre lengths of finite morphisms from
finite module generators on the base. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TensorProduct
universe u

/-- A finite algebra over an affine base has one bound for the lengths of
all of its fibres over arbitrary field-valued points. -/
theorem finiteMorphism_affine_fieldFibreLength_bound {Z V : Scheme.{u}} [IsAffine V]
    (q : Z ⟶ V) [IsFinite q] :
    ∃ m : ℕ, ∀ {k : Type u} [Field k] (t : Spec (.of k) ⟶ V),
      schemeFieldFibreLength (pullback.snd q t) ≤ m := by
  have : IsAffine Z := isAffine_of_isAffineHom q
  let R := Γ(V,⊤)
  let A := Γ(Z,⊤)
  let := q.appTop.hom.toAlgebra
  have : Module.Finite R A := q.finite_appTop
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := A)
  refine ⟨m,?_⟩
  intro k _ t
  let F := pullback q t
  let j := pullback.fst q t
  let h := pullback.snd q t
  let E := Γ(F,⊤)
  let a := Scheme.ΓSpecIso (.of k)
  let g := t.appTop ≫ a.hom
  let := g.hom.toAlgebra
  let := schemeGlobalFunctionsAlgebra h
  let := j.appTop.hom.toAlgebra
  let := (q.appTop ≫ j.appTop).hom.toAlgebra
  have : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq' rfl
  have square : IsPushout g q.appTop (a.inv ≫ h.appTop) j.appTop :=
    (isPushout_appTop_of_isPullback (.of_hasPullback q t)).flip.of_iso
      (Iso.refl _) a (Iso.refl _) (Iso.refl _) (by simp [g]) (by simp) (by simp [h]) (by simp [j])
  have : IsScalarTower R k E := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom square.w.symm)
  have : Algebra.IsPushout R k A E := CommRingCat.isPushout_iff_isPushout.mp square
  let e := (Algebra.IsPushout.equiv R k A E).toLinearEquiv
  have hh := congrArg (fun T : Submodule R A => T.baseChange k) hs
  rw [Submodule.baseChange_span,Submodule.baseChange_top,← Set.range_comp] at hh
  have le := finrank_le_of_span_eq_top hh
  rw [Fintype.card_fin,e.finrank_eq] at le
  exact le

/-- On any affine open where a morphism becomes finite, lengths of its
geometric fibres are bounded by a single integer on the entire open. -/
theorem schemeGeometricFibreLength_bound_on_affine {B Z : Scheme.{u}} (q : Z ⟶ B)
    (V : B.affineOpens) [IsFinite (pullback.snd q V.2.fromSpec)] :
    ∃ m : ℕ, ∀ z : B, z ∈ V.1 → schemeFieldFibreLength (schemeGeometricFibreMap q z) ≤ m := by
  obtain ⟨m,hm⟩ := finiteMorphism_affine_fieldFibreLength_bound (pullback.snd q V.2.fromSpec)
  refine ⟨m, fun z hz => ?_⟩
  let t := schemeGeometricPointAt B z
  have incl : Set.range t ⊆ Set.range V.2.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨a,rfl⟩
    change t a ∈ V.1
    simpa [t, schemeGeometricPointAt_apply] using hz
  let s := IsOpenImmersion.lift V.2.fromSpec t incl
  have hs : s ≫ V.2.fromSpec = t := IsOpenImmersion.lift_fac _ _ _
  let e := pullbackLeftPullbackSndIso q V.2.fromSpec s
  have he := schemeFieldFibreLength_comp_iso e.hom (pullback.snd q (s ≫ V.2.fromSpec))
  rw [pullbackLeftPullbackSndIso_hom_snd] at he
  have ht := congrArg (fun r => schemeFieldFibreLength (pullback.snd q r)) hs
  exact (he.trans ht).symm.le.trans (hm s)


/-- Finite denominator divisors for local common-line presentations give a uniform
lower bound on all geometric fibre degrees, even without flatness of those divisors. -/
theorem schemeGeometricFibreLineDegree_bddBelow_of_local_commonLine {X B : Scheme.{u}} [IsNoetherian X]
    [CompactSpace B] (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (J : X.Modules) (hJ : schemeLineCharts J)
    (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (presentation : ∀ b : B, ∃ (V : B.affineOpens), b ∈ V.1 ∧
      ∃ (A : X.Modules) (f : A ⟶ SheafOfModules.unit X.ringCatSheaf) (j : A ⟶ J) (hA : schemeLineCharts A),
        IsFinite (pullback.snd ((schemeLineMorphismZeroIdeal f hA
          (fun _ => ⟨⊤,trivial,⟨Iso.refl _⟩⟩)).subschemeι ≫ π) V.2.fromSpec) ∧
        ∀ z : B, z ∈ V.1 →
          let F := Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B z))
          F.map f ≠ 0 ∧ F.map j ≠ 0) :
    ∃ m : ℕ, ∀ z : B, -(m : ℤ) ≤ schemeGeometricFibreLineDegree π J z := by
  classical
  let O := (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  have hO : schemeLineCharts O := fun _ => ⟨⊤,trivial,⟨Iso.refl _⟩⟩
  have loc (b : B) : ∃ (V : B.affineOpens), b ∈ V.1 ∧ ∃ m : ℕ,
      ∀ z : B, z ∈ V.1 → -(m : ℤ) ≤ schemeGeometricFibreLineDegree π J z := by
    obtain ⟨V,hb,A,f,j,hA,hfinite,h⟩ := presentation b
    let D := schemeLineMorphismZeroIdeal f hA hO
    obtain ⟨m,hm⟩ := schemeGeometricFibreLength_bound_on_affine (D.subschemeι ≫ π) V
    refine ⟨V,hb,m,fun z hz => ?_⟩
    obtain ⟨hf,hj⟩ := h z hz
    have he := schemeGeometricFibreLineDegree_sub_eq_zero_length π f hA hO z (dimC z) hf
    have hj' := schemeGeometricFibreLineDegree_sub_eq_zero_length π j hA hJ z (dimC z) hj
    have hun : schemeGeometricFibreLineDegree π O z = 0 := by
      let i := pullback.fst π (schemeGeometricPointAt B z)
      let q := schemeGeometricFibreMap π z
      let u : (Scheme.Modules.pullback i).obj O ≅ SheafOfModules.unit (schemeGeometricFibreAt π z).ringCatSheaf :=
        (schemeIsoOfTopChart (schemePullbackLineChart i O ⊤ (Iso.refl _))).symm
      exact (schemeCohomologicalLineDegree_iso q u).trans (sub_self _)
    rw [show schemeGeometricFibreLineDegree π (SheafOfModules.unit X.ringCatSheaf) z = 0 from hun] at he
    have hd := hm z hz
    change schemeFieldFibreLength (schemeGeometricFibreMap ((schemeLineMorphismZeroIdeal f hA hO).subschemeι ≫ π) z) ≤ m at hd
    omega
  choose V hV m hm using loc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun b => ((V b).1 : Set B))
    (fun b => (V b).1.isOpen) (fun b _ => Set.mem_iUnion.mpr ⟨b,hV b⟩)
  refine ⟨s.sup m,fun z => ?_⟩
  obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  have le := Finset.le_sup (f := m) ha
  have h := hm a z hz
  omega

end Normalizer
