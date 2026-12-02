import Normalizer.BundleCohomologyFiniteness
import Normalizer.RankSevenGeometricExclusion

/-! The rank-seven obstruction from intrinsic degree and nonnegative quotient degrees. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  schemeModulesToAbelianSheaves_additive LieRing.ofAssociativeRing
universe u
variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "H(" A "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) A) n

private def curveCohomologyFunctor (n : ℕ) : X.Modules ⥤ ModuleCat.{u} k where
  obj A := (schemeModuleCohomologyGraded p A) n
  map {A B} f := by
    letI := schemeModuleCohomologyModule p A n
    letI := schemeModuleCohomologyModule p B n
    exact ModuleCat.ofHom (schemeModuleCohomologyMap p f n)
  map_id A := by
    let := schemeModuleCohomologyModule p A n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Sheaf.H.map ((schemeModulesToAbelianSheaves X).map (𝟙 A)) n x = x
    rw [(schemeModulesToAbelianSheaves X).map_id A, Sheaf.H.map_id_apply]
  map_comp {A B C} f g := by
    let := schemeModuleCohomologyModule p A n
    let := schemeModuleCohomologyModule p B n
    let := schemeModuleCohomologyModule p C n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Sheaf.H.map ((schemeModulesToAbelianSheaves X).map (f ≫ g)) n x = _
    rw [Functor.map_comp, Sheaf.H.map_comp_apply]
    rfl

private instance (n : ℕ) : (curveCohomologyFunctor p n).Additive where
  map_add := by
    intro A B f g
    ext x
    change Sheaf.H.map ((schemeModulesToAbelianSheaves X).map (f + g)) n x = _
    rw [Functor.map_add, Sheaf.H.map_add_apply]
    rfl

/-- Cohomology of a finite trivial bundle is the corresponding power of
structure-sheaf cohomology, linearly over the base field in every degree. -/
def schemeTrivialBundleCohomologyCoordinates (I : Type u) [Fintype I] (n : ℕ) :
    letI := schemeModuleCohomologyModule p (schemeTrivialBundle X I) n
    letI := schemeModuleCohomologyModule p O n
    H(schemeTrivialBundle X I,n) ≃ₗ[k] (I → H(O,n)) := by
  letI := schemeModuleCohomologyModule p (schemeTrivialBundle X I) n
  letI := schemeModuleCohomologyModule p O n
  let F := curveCohomologyFunctor p n
  let B := fun _ : I => O
  letI : F.Additive := inferInstanceAs ((curveCohomologyFunctor p n).Additive)
  letI : PreservesBiproduct B F := ⟨fun hb => ⟨isBilimitOfTotal _ (by
    simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
    erw [← F.map_sum, ← F.map_id, IsBilimit.total hb])⟩⟩
  exact (F.mapBiproduct B ≪≫ biproduct.isoProduct (F.obj ∘ B) ≪≫
    ModuleCat.piIsoPi (F.obj ∘ B)).toLinearEquiv

/-- A finite trivial bundle inherits finite curve cohomology from the unit. -/
theorem schemeTrivialBundle_finiteCurveCohomology (I : Type u) [Fintype I]
    (hO : schemeFiniteCurveCohomology p O) :
    schemeFiniteCurveCohomology p (schemeTrivialBundle X I) := by
  let T := schemeTrivialBundle X I
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p T 0
  let := schemeModuleCohomologyModule p T 1
  obtain ⟨h₀, h₁, hv⟩ := hO
  refine ⟨Module.Finite.equiv (schemeTrivialBundleCohomologyCoordinates p I 0).symm,
    Module.Finite.equiv (schemeTrivialBundleCohomologyCoordinates p I 1).symm, ?_⟩
  intro n hn
  have := hv n hn
  exact (schemeTrivialBundleCohomologyCoordinates p I n).injective.subsingleton

/-- The intrinsic Euler degree of a finite trivial bundle is zero. -/
theorem schemeCurveBundleDegree_trivial [IsIntegral X] (I : Type u) [Fintype I]
    (hO : schemeFiniteCurveCohomology p O) : schemeCurveBundleDegree p (schemeTrivialBundle X I) = 0 := by
  classical
  let T := schemeTrivialBundle X I
  let := schemeModuleCohomologyModule p O 0
  let := schemeModuleCohomologyModule p O 1
  let := schemeModuleCohomologyModule p T 0
  let := schemeModuleCohomologyModule p T 1
  obtain ⟨t₀,t₁,tv⟩ := schemeTrivialBundle_finiteCurveCohomology p I hO
  obtain ⟨o₀,o₁,ov⟩ := hO
  have hr : schemeGenericBundleRank T = Fintype.card I :=
    (schemeTrivialStalkEquiv X I (genericPoint X)).symm.finrank_eq.trans (Module.finrank_pi _)
  change schemeModuleCohomologyEuler p T - (schemeGenericBundleRank T : ℤ) * schemeModuleCohomologyEuler p O = 0
  rw [hr, schemeModuleCohomologyEuler_eq_zero_sub_one p T t₀ t₁ tv,
    schemeModuleCohomologyEuler_eq_zero_sub_one p O o₀ o₁ ov,
    (schemeTrivialBundleCohomologyCoordinates p I 0).finrank_eq,
    (schemeTrivialBundleCohomologyCoordinates p I 1).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]
  ring

/-- With a corank-one trivial subbundle supplied by evaluation, the intrinsic
Euler degree of the bundle equals the cohomological degree of its actual top
exterior power. -/
theorem schemeCurveBundleDegree_eq_det_of_corankOneEvaluation [IsIntegral X]
    (G : X.Modules) {n : ℕ} (s : Fin n → Γ(G, ⊤)) {J : Type u} [Fintype J] (j : J ≃ Fin n)
    (hex : (schemeCorankOneEvaluationComplex G s j).ShortExact)
    (hO : schemeFiniteCurveCohomology p O) (hG : schemeFiniteCurveCohomology p G)
    (hfin : Module.Finite X.functionField (G.presheaf.stalk (genericPoint X)))
    (hd : schemeLineCharts (schemeExteriorSheaf G (n + 1))) :
    schemeCurveBundleDegree p G = schemeCohomologicalLineDegree p (schemeExteriorSheaf G (n + 1)) := by
  have hadd := schemeCurveBundleDegree_shortExact p _ hex
    (schemeTrivialBundle_finiteCurveCohomology p J hO) hG hfin
  change schemeCurveBundleDegree p G = schemeCurveBundleDegree p (schemeTrivialBundle X J) +
    schemeCurveBundleDegree p (schemeExteriorSheaf G (n + 1)) at hadd
  rwa [schemeCurveBundleDegree_trivial p J hO, zero_add, schemeCurveBundleDegree_eq_lineDegree p _ hd] at hadd

variable [IsIntegral X] [IsAlgClosed k] [IsProper p] [Smooth p] [CharZero X.functionField]
  (E : X.Modules) (I : E.Submodule) [Subsingleton Γ(E, ⊤)]
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m s : E.val.obj V),
    E.val.map f (action V m s) = action W (E.val.map f m) (E.val.map f s))
  (jacobi : ∀ V (a b m : E.val.obj V), action V m (action V b a) =
    action V (action V m b) a - action V (action V m a) b)
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (alternating : ∀ V (z : E.val.obj V), action V z z = 0)
  (e : E.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] SlThree X.functionField)
  (he : ∀ (V : X.Opens) (hx : genericPoint X ∈ V) (m s : Γ(E, V)),
    e (E.presheaf.germ V (genericPoint X) hx (action (op V) m s)) =
      ⁅e (E.presheaf.germ V (genericPoint X) hx s), e (E.presheaf.germ V (genericPoint X) hx m)⁆)

local notation "G" => ambientQuotientSheaf E I
local notation "M" => I.toSheafOfModules

variable (hM : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ I.toSheafOfModules.over V))
  {ι : Type u} [Fintype ι] (seven : ι ≃ Fin 7)
  (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
    Nonempty ((schemeTrivialBundle X ι).over V ≅ (ambientQuotientSheaf E I).over V))
  (dimX : topologicalKrullDim X ≤ 1)
  (hdegL : schemeCohomologicalLineDegree p (schemeDualSheaf I.toSheafOfModules) = 2)

include action_res jacobi skew alternating e he hM seven charts dimX hdegL in
/-- Under the intrinsic degree-zero and corank-one quotient-degree hypotheses,
the degree-two rank-seven branch has at most five sections. If six sections
existed, their evaluation sequence would force the determinant degree to
vanish. Proper-curve cohomology finiteness comes from the bundle charts. -/
theorem rankSeven_globalSections_finrank_le_five_of_nonnegativeQuotientDegrees
    (hdeg : schemeCurveBundleDegree p G = 0)
    (hQdeg : schemeCorankOneQuotientDegreesNonnegative p G)
    (hg : Nontrivial (H(O,1)))
    (hnh : ∀ t : X.functionField, (∀ a : k, t ≠ schemeFunctionFieldConstantMap p a) →
      schemeFunctionFieldDegree p t ≠ 2) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.Finite k Γ(G, ⊤) ∧ Module.finrank k Γ(G, ⊤) ≤ 5 := by
  let := schemeGlobalSectionsModuleOfMorphism p G
  let := schemeModuleCohomologyModule p G 0
  have := schemeFinitePresentation_of_bundleCharts G charts
  have h₀ := properSmoothCurve_ambientLineQuotient_H0_finite p dimX E I hM
  have h₁ := properSmoothCurve_bundle_H1_finite G p dimX charts
  have hG : schemeFiniteCurveCohomology p G :=
    ⟨h₀, h₁, properSmoothCurve_quasicoherent_higherCohomology_subsingleton p dimX G⟩
  have hbound := properSmoothCurve_ambientLineQuotient_saturatedLineDegreesNonpositive
    p dimX E I hM h₁ hdeg hQdeg
  refine ⟨Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p G), ?_⟩
  by_contra! h
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank (show 6 ≤ Module.finrank k Γ(G, ⊤) by omega)
  let six : ULift.{u} (Fin 6) ≃ Fin 6 := Equiv.ulift
  let S := schemeCorankOneEvaluationComplex G s six
  have hS : S.ShortExact := properSmoothCurve_corankOneEvaluation_of_line_degree_bound
    p G dimX seven charts hbound s six hs
  have hO := properSmoothCurve_unit_finiteCurveCohomology p dimX
  have hfin := sheaf_stalk_finite_of_finitePresentation G (genericPoint X)
  have hd : schemeLineCharts (schemeExteriorSheaf G 7) := by
    intro x
    obtain ⟨V, hxV, ⟨b⟩⟩ := charts x
    exact ⟨V, hxV, ⟨bundleTopExteriorSheafIsoOver seven b⟩⟩
  have hadd := schemeCurveBundleDegree_eq_det_of_corankOneEvaluation p G s six hS hO hG hfin hd
  rw [hdeg] at hadd
  have hle := (rankSeven_globalSections_finrank_le_five_of_nonhyperelliptic p E I action
    action_res jacobi skew alternating e he hM seven charts hbound dimX hdegL hadd.symm.le hg hnh).2
  omega

end Normalizer
