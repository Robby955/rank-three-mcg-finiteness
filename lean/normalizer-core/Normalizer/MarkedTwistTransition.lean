import Normalizer.MarkedTwistCohomologyModel
import Normalizer.DivisorSectionInclusion

/-! Increasing the pole order at the given section induces a surjection on fibre H¹. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
variable {X B : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

private def precomposeAt {L M : X.Modules} (f : L ⟶ M) (J : X.Modules) (V : X.Opens) :
    (moduleHomSheaf M J rc).val.obj (op V) →ₗ[X.ringCatSheaf.obj.obj (op V)]
      (moduleHomSheaf L J rc).val.obj (op V) where
  toFun s := (moduleHomOverEquiv L J rc V).symm (f.over V ≫ moduleHomOverEquiv M J rc V s)
  map_add' _ _ := by apply moduleHom_ext; intros; rfl
  map_smul' _ _ := by apply moduleHom_ext; intros; rfl

/-- Precomposition on the internal Hom sheaf, defined on every restriction. -/
def schemeModuleHomPrecompose {L M : X.Modules} (f : L ⟶ M) (J : X.Modules) :
    moduleHomSheaf M J rc ⟶ moduleHomSheaf L J rc where
  val := {
    app := fun V => ModuleCat.ofHom (precomposeAt f J V.unop)
    naturality := by
      intro V W g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply moduleHom_ext
      intro Z h z
      have hg : g = (homOfLE (leOfHom g.unop)).op := Subsingleton.elim _ _
      change moduleHomEval M J rc W.unop Z h ((moduleHomSheaf M J rc).val.map g s) (f.app Z z) =
        moduleHomEval L J rc W.unop Z h ((moduleHomSheaf L J rc).val.map g (precomposeAt f J V.unop s)) z
      rw [hg,moduleHom_restrict,moduleHom_restrict]
      rfl }

/-- Precomposition sends a local covector to its composition with the original morphism. -/
theorem schemeModuleHomPrecompose_eval {L M : X.Modules} (f : L ⟶ M) (J : X.Modules)
    (V W : X.Opens) (h : W ≤ V) (s : Γ(moduleHomSheaf M J rc,V)) (z : Γ(L,W)) :
    moduleHomEval L J rc V W h ((schemeModuleHomPrecompose f J).val.app (op V) s) z =
      moduleHomEval M J rc V W h s (f.app W z) := rfl

/-- Extension of allowed poles along an inclusion of effective divisors. Its action on
sections of the twist is restriction of a homomorphism on the ideal. -/
def schemeDivisorTwistTransition {D E : X.IdealSheafData} (h : E ≤ D) (J : X.Modules) :
    schemeDivisorTwist D J ⟶ schemeDivisorTwist E J :=
  schemeModuleHomPrecompose (schemeDivisorIdealInclusion h) J

/-- Allowing additional poles carries the canonical inclusion to the canonical inclusion. -/
theorem schemeDivisorTwistInclusion_transition {D E : X.IdealSheafData} (h : E ≤ D) (J : X.Modules) :
    schemeDivisorTwistInclusion D J ≫ schemeDivisorTwistTransition h J = schemeDivisorTwistInclusion E J := by
  ext V s
  apply moduleHom_ext
  intro W hW z
  let f := schemeDivisorIdealInclusion h
  change moduleHomEval _ J rc V W hW ((schemeDivisorTwistInclusion D J).app V s) (f.app W z) =
    moduleHomEval _ J rc V W hW ((schemeDivisorTwistInclusion E J).app V s) z
  simp only [schemeDivisorTwistInclusion, Scheme.Modules.Hom.app]
  have hcomp : f ≫ kernel.ι (closedSubschemeStructureMap D) = kernel.ι (closedSubschemeStructureMap E) :=
    kernel.lift_ι _ _ _
  have hval := congrArg (fun q : schemeEffectiveDivisorIdeal E ⟶ SheafOfModules.unit X.ringCatSheaf => q.app W z) hcomp
  exact congrArg (fun r : Γ(X,W) => r • J.val.map (homOfLE hW).op s) hval

/-- Increasing the multiplicity reverses inclusion of the actual ideal sheaf powers. -/
theorem schemeIdealSheaf_pow_le_pow {n m : ℕ} (D : X.IdealSheafData) (h : n ≤ m) : D ^ m ≤ D ^ n := by
  apply Scheme.IdealSheafData.le_def.mpr
  intro U
  exact Ideal.pow_le_pow_right h

private theorem lineMono_ne_zero [IsIntegral X] {A L : X.Modules} (hA : schemeLineCharts A)
    (f : A ⟶ L) [Mono f] : f ≠ 0 := by
  intro h
  obtain ⟨U,hU,⟨e⟩⟩ := hA (genericPoint X)
  have : Nonempty U := ⟨⟨_,hU⟩⟩
  let a := moduleLineFrameAt A e U le_rfl
  have hinj := (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation X.ringCatSheaf (op U)).map f)).mp inferInstance
  have ha : a 1 = 0 := hinj (by rw [h]; rfl)
  exact one_ne_zero (α := Γ(X,U)) ((a.map_eq_zero_iff).mp ha)

/-- Any monomorphism of lines on a proper integral curve surjects on first cohomology:
its cokernel is the structure module of a finite closed subscheme. -/
theorem properCurve_lineMono_H1_surjective {k : Type u} [Field k] [IsIntegral X]
    (q : X ⟶ Spec (.of k)) [IsProper q] (dimC : topologicalKrullDim X ≤ 1)
    {A M : X.Modules} (g : A ⟶ M) [Mono g] (hA : schemeLineCharts A) (hM : schemeLineCharts M) :
    Function.Surjective (schemeModuleCohomologyMap q g 1) := by
  let S := ShortComplex.cokernelSequence g
  have hS : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact g, mono_f := inferInstanceAs (Mono g), epi_g := inferInstanceAs (Epi (cokernel.π g)) }
  obtain ⟨D,j,_,_,⟨e⟩⟩ := properCurve_lineMono_cokernel_finiteClosedStructure q dimC g hA hM
  have hQ := schemeFiniteAcyclicCohomology_of_iso q e.symm (finiteClosedStructurePushforward_cohomology j q)
  intro x
  exact Abelian.Ext.covariant_sequence_exact₂ _ (schemeModulesToAbelianSheaves_shortExact S hS) x ((hQ.2 0).elim _ _)

variable [IsNoetherian X] [IsIntegral X] (π : X ⟶ B) [IsProper π] [GeometricallyIntegral π]
    [SmoothOfRelativeDimension 1 π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (J : X.Modules)
    (hJ : schemeLineCharts J) (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b)
local notation "T(" n ")" => schemeSmoothMarkedTwistSequence π p hp J hJ n

include hp hJ genus in
/-- On each geometric fibre, increasing the pole allowance from n to m surjects on H¹.
The transition has finite-support cokernel on the integral curve. -/
theorem schemeMarkedTwist_fibre_H1_surjective_of_le (b : B) (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    {n m : ℕ} (hnm : n ≤ m) :
    let q := schemeGeometricFibreMap π b
    let i := pullback.fst π (schemeGeometricPointAt B b)
    Function.Surjective (schemeModuleCohomologyMap q ((Scheme.Modules.pullback i).map
      (schemeDivisorTwistTransition (schemeIdealSheaf_pow_le_pow p.ker hnm) J)) 1) := by
  let C := schemeGeometricFibreAt π b
  let i := pullback.fst π (schemeGeometricPointAt B b)
  let q := schemeGeometricFibreMap π b
  let F := Scheme.Modules.pullback i
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral (f := π)
    (schemeGeometricPointAt B b) i q (.of_hasPullback _ _)
  let h := schemeIdealSheaf_pow_le_pow p.ker hnm
  let g := F.map (schemeDivisorTwistTransition h J)
  have charts (r : ℕ) : schemeLineCharts (F.obj (T(r)).X₂) :=
    schemePullback_lineCharts i _ (schemeDivisorTwist_lineCharts _ J (schemeEffectiveDivisorIdeal_pow_lineCharts _
      (smoothMarkedSection_ideal_lineCharts π p hp) r) hJ)
  have monoM : Mono (F.map (schemeDivisorTwistInclusion (p.ker ^ m) J)) :=
    ((smoothMarkedTwistSequence_exact π p hp J hJ m genus).2 b).mono_f
  have monoG : Mono g := by
    apply schemeLineMorphism_mono_of_ne_zero g (charts n) (charts m)
    intro hz
    apply lineMono_ne_zero (schemePullback_lineCharts i J hJ) (F.map (schemeDivisorTwistInclusion (p.ker ^ m) J))
    rw [← schemeDivisorTwistInclusion_transition h J,F.map_comp]
    exact (congrArg (fun f => F.map (schemeDivisorTwistInclusion (p.ker ^ n) J) ≫ f) hz).trans (by simp)
  exact properCurve_lineMono_H1_surjective q dimC g (charts n) (charts m)

include genus in
/-- Any exponent killing fibre H¹ also kills it at all larger exponents. -/
theorem schemeMarkedTwist_fibre_H1_vanishing_of_le (b : B) (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    {n m : ℕ} (hnm : n ≤ m)
    (hn : Subsingleton (schemeModuleCohomologyGraded (schemeGeometricFibreMap π b)
      (schemeGeometricFibreModule π (T(n)).X₂ b) 1)) :
    Subsingleton (schemeModuleCohomologyGraded (schemeGeometricFibreMap π b)
      (schemeGeometricFibreModule π (T(m)).X₂ b) 1) := by
  have onto := schemeMarkedTwist_fibre_H1_surjective_of_le π p hp J hJ genus b dimC hnm
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨c,rfl⟩ := onto y
  exact congrArg _ (hn.elim a c)

end Normalizer
