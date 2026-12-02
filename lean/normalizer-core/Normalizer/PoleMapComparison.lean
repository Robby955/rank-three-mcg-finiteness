import Normalizer.SmallPoleDivisors
import Normalizer.ProjectiveChartScalars
import Normalizer.CurveMapExistence

/-! Comparison of a polar bound with the infinity chart of a curve map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

omit [IsIntegral X] in
private theorem idealGerm_restrict (D : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) {x : X} (hx : x ∈ U.1) :
    (D.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (D.ideal V).map (X.presheaf.germ V.1 x (h hx)).hom := by
  rw [← D.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (fun g => (D.ideal V).map (CommRingCat.Hom.hom g))
    (X.presheaf.germ_res (homOfLE (show U.1 ≤ V.1 from h)) x hx)

/-- On an affine chart where the reciprocal of a rational function is regular,
the scheme cut out by the reciprocal is contained in every polar bound. -/
theorem schemePolesBoundedBy_ideal_le_reciprocal {f : X.functionField}
    {D : X.IdealSheafData} (hp : schemePolesBoundedBy f D)
    (W : X.affineOpens) [Nonempty W.1] (v : Γ(X, W.1))
    (hv : X.germToFunctionField W.1 v * f = 1) :
    D.ideal W ≤ Ideal.span {v} := by
  apply W.2.ideal_le_iff.mpr
  intro x hxW
  obtain ⟨V, hxV, hV⟩ := hp x
  obtain ⟨Z, hZ, hxZ, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (U := W.1 ⊓ V.1) (x := x) ⟨hxW, hxV⟩
  let A : X.affineOpens := ⟨Z, hZ⟩
  rw [← idealGerm_restrict D (U := A) (V := W) (hsub.trans inf_le_left) hxZ,
    idealGerm_restrict D (U := A) (V := V) (hsub.trans inf_le_right) hxZ,
    Ideal.map_span, Set.image_singleton, Ideal.map_le_iff_le_comap]
  intro a ha
  change X.presheaf.germ V.1 x hxV a ∈ Ideal.span {X.presheaf.germ W.1 x hxW v}
  rw [Ideal.mem_span_singleton]
  obtain ⟨b, hb⟩ := hV a ha
  let : Nonempty V.1 := ⟨⟨x, hxV⟩⟩
  change X.germToFunctionField V.1 b = f * X.germToFunctionField V.1 a at hb
  refine ⟨X.presheaf.germ V.1 x hxV b, ?_⟩
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  simp only [map_mul, X.algebraMap_germ_eq_germToFunctionField, hb, ← mul_assoc, hv, one_mul]

private theorem structureMap_factor {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) :
    q = Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (schemeConstantMap q)) := by
  change q = Y.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop)
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem chart_structureMap {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k))
    {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (schemeConstantAt q U)) := by
  conv_lhs => rw [structureMap_factor q, ← Category.assoc, hU.fromSpec_toSpecΓ, ← Spec.map_comp]
  rfl

private theorem generic_structureMap (p : X ⟶ Spec (.of k)) :
    X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (schemeFunctionFieldConstantMap p)) := by
  conv_lhs => rw [structureMap_factor p, ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ,
    ← Spec.map_comp]
  rfl

/-- Extend the affine coordinate specified in the function field and recover
that very coordinate on the inverse image of the standard chart. -/
theorem normalCurve_exists_map_with_chartCoordinate
    [IsLocallyNoetherian X] [∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)]
    (p : X ⟶ Spec (.of k)) (hdim : topologicalKrullDim X ≤ 1)
    (i : Fin 2) (t : X.functionField) :
    ∃ m : X ⟶ projectiveLine k, m ≫ projectiveLineToSpec k = p ∧
      ∃ h : genericPoint X ∈ m ⁻¹ᵁ projectiveLineChart k i,
        X.presheaf.germ _ (genericPoint X) h (m.app _ (projectiveLineChartRatio k i)) = t := by
  let C := projectiveLineChart k i
  let hC := projectiveLineChart_isAffine k i
  let φ : Γ(projectiveLine k, C) →+* X.functionField :=
    (Polynomial.eval₂RingHom (schemeFunctionFieldConstantMap p) t).comp
      (projectiveLineChartSectionsPolynomialEquiv k i).toRingHom
  let ψ := Spec.map (CommRingCat.ofHom φ) ≫ hC.fromSpec
  have hψ : ψ ≫ projectiveLineToSpec k = X.fromSpecStalk (genericPoint X) ≫ p := by
    rw [generic_structureMap]
    change (Spec.map (CommRingCat.ofHom φ) ≫ hC.fromSpec) ≫ _ = _
    rw [Category.assoc, chart_structureMap, ← Spec.map_comp]
    congr 1
    ext a
    change Polynomial.eval₂ _ t ((projectiveLineChartSectionsPolynomialEquiv k i)
      (schemeConstantAt (projectiveLineToSpec k) (projectiveLineChart k i) a)) = _
    rw [projectiveLineChart_polynomial_constant, Polynomial.eval₂_C]
    rfl
  have := projectiveLineToSpec_isProper k
  obtain ⟨m, ⟨hm, hη⟩, _⟩ := normalCurve_genericMap_existsUnique hdim p _ ψ hψ
  have hmη : m (genericPoint X) ∈ C := by
    rw [← Scheme.fromSpecStalk_closedPoint (X := X) (x := genericPoint X),
      ← Scheme.Hom.comp_apply, hη]
    exact hC.range_fromSpec.le ⟨_, rfl⟩
  refine ⟨m, hm, hmη, ?_⟩
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← hC.fromSpecStalk_eq_fromSpecStalk hmη, IsAffineOpen.fromSpecStalk,
    ← Spec.map_comp_assoc] at hη
  have hr := Spec.map_injective ((cancel_mono hC.fromSpec).mp hη)
  rw [Scheme.Hom.germ_stalkMap] at hr
  have he := congrArg (fun q : Γ(projectiveLine k, C) ⟶ X.functionField =>
    q (projectiveLineChartRatio k i)) hr
  have hX : projectiveLineChartSectionsPolynomialEquiv k i (projectiveLineChartRatio k i) =
      Polynomial.X := by
    change projectiveChartToPolynomial k i
      (projectiveLineChartSectionsEquiv k i ((projectiveLineChartSectionsEquiv k i).symm _)) = _
    rw [RingEquiv.apply_symm_apply, projectiveChartToPolynomial_coordinate]
  exact he.trans (by change Polynomial.eval₂ (schemeFunctionFieldConstantMap p) t
                            ((projectiveLineChartSectionsPolynomialEquiv k i) (projectiveLineChartRatio k i)) = t
                     rw [hX, Polynomial.eval₂_X])

/-- A nonconstant function gives a finite map with its specified affine coordinate. -/
theorem properSmoothCurve_exists_finite_map_with_chartCoordinate [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (hdim : topologicalKrullDim X ≤ 1)
    (i : Fin 2) (t : X.functionField) (ht : ∀ c : k, t ≠ schemeFunctionFieldConstantMap p c) :
    ∃ m : X ⟶ projectiveLine k, m ≫ projectiveLineToSpec k = p ∧ IsFinite m ∧
      (∃ x y : X, m x ≠ m y) ∧ ∃ h : genericPoint X ∈ m ⁻¹ᵁ projectiveLineChart k i,
        X.presheaf.germ _ (genericPoint X) h (m.app _ (projectiveLineChartRatio k i)) = t := by
  have := properScheme_isNoetherian_overField p
  have := smoothCurve_stalk_isIntegrallyClosed p hdim
  obtain ⟨m, hm, hη, hcoord⟩ := normalCurve_exists_map_with_chartCoordinate p hdim i t
  have hnc : ∃ x y : X, m x ≠ m y := by
    by_contra! hc
    have hall : m ⁻¹ᵁ projectiveLineChart k i = ⊤ := top_unique fun x _ => by
      change m x ∈ projectiveLineChart k i
      rw [hc x (genericPoint X)]
      exact hη
    let s := m.app _ (projectiveLineChartRatio k i)
    have hglobal (U : X.Opens) (hU : U = ⊤) (z : Γ(X, U)) (h : genericPoint X ∈ U) :
        ∃ c, X.presheaf.germ U (genericPoint X) h z = schemeFunctionFieldConstantMap p c := by
      subst U
      obtain ⟨c, rfl⟩ := (proper_global_function_constant p z).exists
      exact ⟨c, rfl⟩
    obtain ⟨c, hc'⟩ := hglobal _ hall s hη
    exact ht c (hcoord.symm.trans hc')
  have := projectiveLineToSpec_isProper k
  exact ⟨m, hm, properCurve_nonconstant_map_isFinite p _ m hm hdim hnc, hnc, hη, hcoord⟩

private theorem finiteScheme_restrict_surjective {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [IsFinite q] (U : Y.Opens) :
    Function.Surjective (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  have : DiscreteTopology Y := finiteScheme_discreteTopology q
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (isClosed_discrete _)
  have : IsAffine Y := isAffine_of_isAffineHom q
  have hs := (U.topIso.commRingCatIsoToRingEquiv.surjective).comp
    (U.ι.app_surjective ⊤ (isAffineOpen_top _))
  have he : Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op = U.ι.appTop ≫ U.topIso.hom := by
    change _ = Y.presheaf.map _ ≫ Y.presheaf.map _
    rw [← Y.presheaf.map_comp]
    rfl
  rw [he]
  exact hs

/-- The chart algebra cut out by a regular reciprocal has length bounded by
the full finite polar bound, even when the affine chart misses points of it. -/
theorem schemePolesBoundedBy_finrank_reciprocal_le (p : X ⟶ Spec (.of k))
    {f : X.functionField} {D : X.IdealSheafData} [IsFinite (D.subschemeι ≫ p)]
    (hp : schemePolesBoundedBy f D) (W : X.affineOpens) [Nonempty W.1]
    (v : Γ(X, W.1)) (hv : X.germToFunctionField W.1 v * f = 1) :
    letI := (schemeConstantAt p W.1).toAlgebra
    letI := schemeGlobalFunctionsAlgebra (D.subschemeι ≫ p)
    Module.finrank k (Γ(X, W.1) ⧸ Ideal.span {v}) ≤ Module.finrank k Γ(D.subscheme, ⊤) := by
  let := (schemeConstantAt p W.1).toAlgebra
  let := schemeGlobalFunctionsAlgebra (D.subschemeι ≫ p)
  let U := D.subschemeι ⁻¹ᵁ W.1
  let := (schemeConstantAt (D.subschemeι ≫ p) U).toAlgebra
  let r : Γ(X, W.1) →ₐ[k] Γ(D.subscheme, U) :=
    { (D.subschemeι.app W.1).hom with
      commutes' := fun c => (schemeConstantAt_comp D.subschemeι p W.1 c).symm }
  let g : Γ(D.subscheme, ⊤) →ₐ[k] Γ(D.subscheme, U) :=
    { (D.subscheme.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom with
      commutes' := fun _ => rfl }
  have hg : Function.Surjective g := finiteScheme_restrict_surjective (D.subschemeι ≫ p) U
  have hr : Function.Surjective r := D.subschemeι_app_surjective W
  have hk : RingHom.ker r.toRingHom ≤ Ideal.span {v} := by
    change RingHom.ker (D.subschemeι.app W.1).hom ≤ _
    rw [D.ker_subschemeι_app W]
    exact schemePolesBoundedBy_ideal_le_reciprocal hp W v hv
  let e := Ideal.quotientKerAlgEquivOfSurjective hr
  let j := Ideal.Quotient.factorₐ k hk
  have hj : Function.Surjective j := Ideal.Quotient.factor_surjective hk
  have := finiteScheme_globalFunctions_finite (D.subschemeι ≫ p)
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (j.comp (e.symm.toAlgHom.comp g)).toLinearMap) (hj.comp (e.symm.surjective.comp hg))

/-- The coordinate ring of the inverse image of the point at infinity is
the chart ring modulo the pulled-back affine parameter. This condition
asks that every nonconstant finite cover have fibre length at least three. -/
def schemeProjectiveLineGonalityAtLeastThree (p : X ⟶ Spec (.of k)) : Prop :=
  ∀ m : X ⟶ projectiveLine k, m ≫ projectiveLineToSpec k = p → IsFinite m →
    (∃ x y : X, m x ≠ m y) →
    let W := m ⁻¹ᵁ projectiveLineChart k 1
    letI := (schemeConstantAt p W).toAlgebra
    3 ≤ Module.finrank k
      (Γ(X, W) ⧸ Ideal.span {m.app _ (projectiveLineChartRatio k 1)})

/-- On a proper smooth integral curve over an algebraically closed field,
the geometric lower bound on finite projective-line maps rules out every
function whose poles are bounded by a subscheme of length at most two. -/
theorem schemeNoSmallPoleFunction_of_projectiveLineGonality [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (hdim : topologicalKrullDim X ≤ 1)
    (hgon : schemeProjectiveLineGonalityAtLeastThree p) : schemeNoSmallPoleFunction p := by
  intro D f hfin hlen hp
  by_contra! hf
  have hf0 : f ≠ 0 := by simpa using hf 0
  have ht : ∀ c : k, f⁻¹ ≠ schemeFunctionFieldConstantMap p c := by
    intro c hc
    apply hf c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨m, hm, hmfin, hnc, hη, hcoord⟩ :=
    properSmoothCurve_exists_finite_map_with_chartCoordinate p hdim 1 f⁻¹ ht
  let W : X.affineOpens := ⟨m ⁻¹ᵁ projectiveLineChart k 1,
    (projectiveLineChart_isAffine k 1).preimage m⟩
  let : Nonempty W.1 := ⟨⟨genericPoint X, hη⟩⟩
  let v := m.app _ (projectiveLineChartRatio k 1)
  have hv : X.germToFunctionField W.1 v * f = 1 := by
    change X.presheaf.germ W.1 (genericPoint X) hη v * f = 1
    rw [hcoord, inv_mul_cancel₀ hf0]
  have hle := schemePolesBoundedBy_finrank_reciprocal_le p hp W v hv
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (((hgon m hm hmfin hnc).trans hle).trans hlen)

end Normalizer
