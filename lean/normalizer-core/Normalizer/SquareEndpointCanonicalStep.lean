import Normalizer.MarkedLineDirectImageFinite
import Normalizer.SquareEndpointSlopeFiltration
import Normalizer.SquareEndpointHighSlope
import Normalizer.SquareEndpointSaturationCohomology

/-! Quotients of a vector bundle by a canonical covector. The kernel is a
saturated subbundle of the original ambient sheaf. Equality in the estimate
for its quotient sections identifies the quotient with the canonical line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : X.Modules)
local notation "η" => genericPoint X
local notation "Space" => Submodule X.functionField (E.presheaf.stalk (genericPoint X))
local notation "sat" W => SheafOfModules.Submodule.toSheafOfModules (schemeGenericSubspaceClosure E W)
local notation "inc" => schemeEndpointSaturationInclusion E
local notation:max "ιs " W:max => SheafOfModules.Submodule.ι (schemeGenericSubspaceClosure E W)

private theorem stalk_comp {A B C : X.Modules} (a : A ⟶ B) (b : B ⟶ C) (v : A.presheaf.stalk η) :
    schemeModuleStalkMap (a ≫ b) η v = schemeModuleStalkMap b η (schemeModuleStalkMap a η v) := by
  obtain ⟨U,h,s,rfl⟩ := A.presheaf.exists_germ_eq v
  simp only [schemeModuleStalkMap_germ]
  rfl

private theorem stalk_of_zero_comp {A B C : X.Modules} (a : A ⟶ B) (b : B ⟶ C)
    (h : a ≫ b = 0) (v : A.presheaf.stalk η) :
    schemeModuleStalkMap b η (schemeModuleStalkMap a η v) = 0 := by
  rw [← stalk_comp, h]
  obtain ⟨U,hu,s,rfl⟩ := A.presheaf.exists_germ_eq v
  rw [schemeModuleStalkMap_germ]
  exact map_zero _

private theorem inc_ι {U W : Space} (h : U ≤ W) : inc h ≫ ιs W = ιs U :=
  schemeGenericSubspaceClosure_lift_ι ..

/-- The kernel of an epimorphism from a saturation to a bundle is a
saturation in the original ambient sheaf. -/
theorem schemeEndpoint_saturated_kernel (W : Space) {L : X.Modules}
    {I : Type u} [Fintype I]
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty ((schemeTrivialBundle X I).over V ≅ L.over V))
    (r : (sat W : X.Modules) ⟶ L) [Epi r] :
    ∃ (T : Space) (tw : T ≤ W) (h : inc tw ≫ r = 0),
      (ShortComplex.mk (inc tw) r h).ShortExact := by
  let j : (sat W : X.Modules) ⟶ E := ιs W
  let φ := schemeModuleStalkMap j η
  let ψ := schemeModuleStalkMap r η
  let T : Space := ψ.ker.map φ
  have tw : T ≤ W := by
    rw [← schemeGenericSubspaceClosure_generic_range E W]
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  have lands {B : X.Modules} (b : B ⟶ (sat W : X.Modules)) (hb : b ≫ r = 0) :
      (schemeModuleStalkMap (b ≫ j) η).range ≤ T := by
    rintro _ ⟨z,rfl⟩
    exact ⟨schemeModuleStalkMap b η z, stalk_of_zero_comp b r hb z, (stalk_comp b j z).symm⟩
  have hj : Mono j := inferInstanceAs (Mono (ιs W))
  have h : inc tw ≫ r = 0 := by
    apply schemeModuleHom_eq_zero_of_genericStalk_eq_zero charts
    apply LinearMap.ext
    intro v
    rw [stalk_comp]
    have mem : φ (schemeModuleStalkMap (inc tw) η v) ∈ T := by
      apply (schemeGenericSubspaceClosure_generic_range E T).le
      refine ⟨v,?_⟩
      rw [← inc_ι E tw]
      exact stalk_comp (inc tw) j v
    obtain ⟨z,hz,he⟩ := mem
    have eq := schemeModuleStalkMap_injective j η he
    exact eq ▸ hz
  let seq := ShortComplex.mk (inc tw) r h
  have kernel : IsLimit (KernelFork.ofι (inc tw) h) := by
    refine KernelFork.IsLimit.ofι' _ _ fun {B} b hb => ?_
    refine ⟨schemeGenericSubspaceClosure_lift E T (b ≫ j) (lands b hb), ?_⟩
    apply (cancel_mono j).mp
    rw [Category.assoc]
    change _ ≫ (inc tw ≫ ιs W) = _
    rw [inc_ι, schemeGenericSubspaceClosure_lift_ι]
  refine ⟨T,tw,h,?_⟩
  exact { exact := seq.exact_of_f_is_kernel kernel
          mono_f := inferInstanceAs (Mono (inc tw))
          epi_g := inferInstanceAs (Epi r) }

variable {k : Type u} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
local notation "d" => schemeCurveBundleDegree p
local notation "rk" => schemeGenericBundleRank (X := X)
local notation "h₀" => squareEndpointH0 p

/-- Global generation in the local ring at each point. -/
def schemeEndpointGeneratedBySections (K : X.Modules) : Prop :=
  ∀ x : X, Submodule.span (X.presheaf.stalk x) (Set.range (K.presheaf.germ ⊤ x trivial)) = ⊤

include p in
omit [IsIntegral X] [IsAlgClosed k] [IsProper p] [Smooth p] in
/-- A subsheaf of a globally generated sheaf with the same finite-dimensional
space of sections is the whole sheaf. -/
theorem schemeEndpoint_isIso_of_generated_equal_h0 {L K : X.Modules} (j : L ⟶ K) [Mono j]
    (generated : schemeEndpointGeneratedBySections K)
    (finite : letI := schemeGlobalSectionsModuleOfMorphism p K; Module.Finite k Γ(K,⊤))
    (equal : h₀ L = h₀ K) : IsIso j := by
  let := schemeGlobalSectionsModuleOfMorphism p L
  let := schemeGlobalSectionsModuleOfMorphism p K
  have := finite
  let f := schemeGlobalSectionsMap p j
  have inj : Function.Injective f := schemeModuleSections_injective_of_mono j
  have := Module.Finite.of_injective f inj
  have surj : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank equal).mp inj
  apply schemeModule_isIso_of_stalk_bijective
  intro x
  refine ⟨schemeModuleStalkMap_injective j x, LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← generated x]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  obtain ⟨t,rfl⟩ := surj s
  exact ⟨L.presheaf.germ ⊤ x trivial t, schemeModuleStalkMap_germ j x ⊤ trivial t⟩

variable {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (dimX : topologicalKrullDim X ≤ 1)

set_option maxHeartbeats 800000 in
include charts dimX in
/-- A nonzero first cohomology group of a saturated subbundle produces an
actual quotient line in the canonical line, with a smaller generic saturation
as kernel. Equality of section dimensions makes the line inclusion invertible. -/
theorem schemeEndpoint_canonical_step (W : Space) (K : X.Modules) (line : schemeLineCharts K)
    (generated : schemeEndpointGeneratedBySections K)
    (duality : letI := schemeModuleCohomologyModule p (sat W) 1
      ((sat W : X.Modules) ⟶ K) ≃ Module.Dual k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj (sat W)) 1))
    (nonzeroH1 : Nontrivial (Sheaf.H ((schemeModulesToAbelianSheaves X).obj (sat W)) 1)) :
    ∃ (U : Space) (smaller : U < W) (L : X.Modules) (r : (sat W : X.Modules) ⟶ L)
      (h : inc smaller.le ≫ r = 0), (ShortComplex.mk (inc smaller.le) r h).ShortExact ∧
      schemeLineCharts L ∧ rk (sat U) + 1 = rk (sat W) ∧ h₀ L ≤ h₀ K ∧
      (h₀ L = h₀ K → d L = d K) := by
  classical
  let M : X.Modules := sat W
  let := schemeModuleCohomologyModule p M 1
  let H := Sheaf.H ((schemeModulesToAbelianSheaves X).obj M) 1
  have : Module.Free k H := Module.Free.of_divisionRing ..
  have : Nontrivial (Module.Dual k H) := (Module.nontrivial_dual_iff k).mpr nonzeroH1
  have : Nontrivial (M ⟶ K) := duality.nontrivial
  obtain ⟨f,hf⟩ := exists_ne (0 : M ⟶ K)
  have := properScheme_isNoetherian_overField p
  have : M.IsFinitePresentation := schemeGenericSubspaceClosure_finitePresentation E W charts
  let L := cokernel (kernel.ι f)
  let r := cokernel.π (kernel.ι f)
  let j := kernelCokernelToTarget f
  have l := schemeSquareEndpoint_coimage_line p dimX f line hf
  have : Epi r := inferInstanceAs (Epi (cokernel.π (kernel.ι f)))
  obtain ⟨U,uw,h,ex⟩ := schemeEndpoint_saturated_kernel E W (schemeLineCharts_finiteFrame L l) r
  have fs := sheaf_stalk_finite_of_finitePresentation M η
  have rank : rk (sat U) + 1 = rk (sat W) := by
    have a : rk (sat U) + rk L = rk (sat W) := schemeGenericBundleRank_shortExact (ShortComplex.mk (inc uw) r h) ex fs
    rwa [schemeGenericBundleRank_eq_one_of_lineCharts L l] at a
  have ult : U < W := lt_of_le_of_ne uw fun same => by subst U; omega
  let := schemeGlobalSectionsModuleOfMorphism p L
  let := schemeGlobalSectionsModuleOfMorphism p K
  have fk := properCurve_lineSections_finite_of_lineCharts K p line dimX
  have : Mono j := kernelCokernelToTarget_mono f
  have bound : h₀ L ≤ h₀ K := LinearMap.finrank_le_finrank_of_injective (f := schemeGlobalSectionsMap p j)
    (schemeModuleSections_injective_of_mono j)
  refine ⟨U,ult,L,r,h,ex,l,rank,bound,fun eq => ?_⟩
  have := schemeEndpoint_isIso_of_generated_equal_h0 p j generated fk eq
  exact schemeCurveBundleDegree_iso p (asIso j)

end Normalizer
