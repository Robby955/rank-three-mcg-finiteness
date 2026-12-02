import Normalizer.HighDegreeCurveVanishing
import Normalizer.LineMorphismZeroPullback
import Normalizer.GeometricH0Specialization

/-! Computing changes in geometric-fibre degree from the zero subscheme
of a morphism of line bundles, independently of cohomology base change. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry
universe u

/-- The length, over its field of definition, of a finite scheme. -/
def schemeFieldFibreLength {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) : ℕ :=
  letI := schemeGlobalFunctionsAlgebra q
  Module.finrank k Γ(Y,⊤)

/-- An isomorphism over the ground field preserves the dimension of global functions. -/
theorem schemeFieldFibreLength_comp_iso {k : Type u} [Field k] {Y Z : Scheme.{u}} (i : Y ⟶ Z)
    [IsIso i] (q : Z ⟶ Spec (.of k)) : schemeFieldFibreLength (i ≫ q) = schemeFieldFibreLength q := by
  let := schemeGlobalFunctionsAlgebra q
  let := schemeGlobalFunctionsAlgebra (i ≫ q)
  let f : Γ(Z,⊤) →ₗ[k] Γ(Y,⊤) :=
    { toFun := i.appTop
      map_add' := i.appTop.hom.map_add
      map_smul' := fun a x => i.appTop.hom.map_mul (schemeConstantMap q a) x }
  have : IsIso i.appTop := inferInstanceAs (IsIso ((Scheme.Γ).map i.op))
  let e := LinearEquiv.ofBijective f ((asIso i.appTop).commRingCatIsoToRingEquiv.bijective)
  exact e.finrank_eq.symm

/-- The target degree minus the source degree of a nonzero map of lines on a
smooth proper integral curve equals the length of its actual zero scheme. -/
theorem properSmoothCurve_lineMorphism_degree_sub_eq_zero_length {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsNoetherian C] [IsIntegral C] (q : C ⟶ Spec (.of k)) [Smooth q] [IsProper q]
    (dimC : topologicalKrullDim C ≤ 1) {A L : C.Modules} (f : A ⟶ L) (hA : schemeLineCharts A)
    (hL : schemeLineCharts L) (hf : f ≠ 0) :
    schemeCohomologicalLineDegree q L - schemeCohomologicalLineDegree q A =
      (schemeFieldFibreLength ((schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ q) : ℤ) := by
  let H := moduleHomSheaf A L (fun V a b => @mul_comm (C.presheaf.obj V) _ a b)
  let s := schemeLineMorphismSection f
  have hs : s ≠ 0 := (schemeRelativeHomGlobalSectionsEquiv (𝟙 C) A L).symm.map_ne_zero_iff.mpr hf
  obtain ⟨ι,U,hu,⟨e⟩⟩ := exists_finite_lineCharts H (schemeLineCharts_internalHom A L hA hL)
  rw [← properSmoothCurve_hom_degree_sub q dimC A L hA hL,
    schemeLineMorphismZeroIdeal_eq_on_charts f hA hL U e hu]
  exact properSmoothCurve_section_degree_eq_length q H s U e hu hs dimC

/-- A geometric fibre of the actual zero subscheme computes the degree
increase wherever the pulled-back map of lines is nonzero. -/
theorem schemeGeometricFibreLineDegree_sub_eq_zero_length {X B : Scheme.{u}} [IsNoetherian X]
    (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
    {A L : X.Modules} (f : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L)
    (b : B) (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (hf : (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b))).map f ≠ 0) :
    schemeGeometricFibreLineDegree π L b - schemeGeometricFibreLineDegree π A b =
      (schemeFieldFibreLength (schemeGeometricFibreMap ((schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ π) b) : ℤ) := by
  let t := schemeGeometricPointAt B b
  let i := pullback.fst π t
  let q := schemeGeometricFibreMap π b
  let D := schemeLineMorphismZeroIdeal f hA hL
  have : IsIntegral (schemeGeometricFibreAt π b) :=
    GeometricallyIntegral.geometrically_isIntegral (f := π) _ i q (.of_hasPullback _ _)
  have := properScheme_isNoetherian_overField q
  have h := properSmoothCurve_lineMorphism_degree_sub_eq_zero_length q dimC _
    (schemePullback_lineCharts i A hA) (schemePullback_lineCharts i L hL) hf
  rw [← schemeLineMorphismZeroIdeal_comap i f hA hL] at h
  let e := D.comapIso i ≪≫ pullbackSymmetry i D.subschemeι ≪≫ pullbackRightPullbackFstIso π t D.subschemeι
  have comm : e.hom ≫ pullback.snd (D.subschemeι ≫ π) t = (D.comap i).subschemeι ≫ q := by simp [e,q,i,schemeGeometricFibreMap,t]
  exact h.trans (congrArg Int.ofNat (comm ▸ schemeFieldFibreLength_comp_iso e.hom _))


/-- Over a field the scheme-theoretic rank of a finite morphism is the
dimension of the whole ring of functions. -/
theorem finiteScheme_fieldFibreLength_eq_finrank {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [IsFinite q] (x : Spec (.of k)) :
    schemeFieldFibreLength q = q.finrank x := by
  have : IsAffine Y := isAffine_of_isAffineHom q
  let := schemeGlobalFunctionsAlgebra q
  have := finiteScheme_globalFunctions_finite q
  let f := CommRingCat.ofHom (schemeConstantMap q)
  have comm : Y.isoSpec.hom ≫ Spec.map f = q := by
    change Y.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop) = q
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Scheme.isoSpec_Spec_hom]
    simp
  have : IsFinite (Spec.map f) := (IsFinite.SpecMap_iff f).mpr (finiteScheme_constantMap_finite q)
  have : Flat (Spec.map f) := Flat.SpecMap_iff.mpr (show (schemeConstantMap q).Flat from inferInstanceAs (Module.Flat k Γ(Y,⊤)))
  calc
    schemeFieldFibreLength q = Module.rankAtStalk Γ(Y,⊤) x := by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl
    _ = (Spec.map f).finrank x := (Scheme.Hom.finrank_SpecMap_algebraMap k Γ(Y,⊤) x).symm
    _ = q.finrank x := by
      have e := congrFun (Scheme.Hom.finrank_comp_left_of_isIso Y.isoSpec.hom (Spec.map f)) x
      rw [comm] at e
      exact e.symm

/-- Finite flat zero divisors compute their degree jump by a locally constant
scheme rank. -/
theorem schemeGeometricFibreLineDegree_sub_eq_zero_rank {X B : Scheme.{u}} [IsNoetherian X]
    (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
    {A L : X.Modules} (f : A ⟶ L) (hA : schemeLineCharts A) (hL : schemeLineCharts L)
    (b : B) (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (hf : (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b))).map f ≠ 0)
    [IsFinite ((schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ π)]
    [Flat ((schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ π)] :
    schemeGeometricFibreLineDegree π L b - schemeGeometricFibreLineDegree π A b =
      (((schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ π).finrank b : ℤ) := by
  let q := (schemeLineMorphismZeroIdeal f hA hL).subschemeι ≫ π
  rw [schemeGeometricFibreLineDegree_sub_eq_zero_length π f hA hL b dimC hf,
    finiteScheme_fieldFibreLength_eq_finrank _ default, Scheme.Hom.finrank_pullback_snd,
    schemeGeometricPointAt_apply]

end Normalizer
