import Normalizer.GeometricH0Specialization
import Normalizer.GeometricFibreLineFrame
import Normalizer.ModulePushforwardSections
import Mathlib.RingTheory.SimpleModule.Rank

/-! A nonzero specialization between two geometric H⁰ lines makes the canonical
base-change map an isomorphism of sheaves on the geometric point. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite
universe u

private theorem topGerm_bijective {C : Scheme.{u}} [Subsingleton C] (M : C.Modules) (x : C) :
    Function.Bijective (M.presheaf.germ ⊤ x trivial) := by
  have topOfMem {U : C.Opens} (h : x ∈ U) : U = ⊤ :=
    top_unique fun y _ => (Subsingleton.elim x y) ▸ h
  constructor
  · intro a b heq
    obtain ⟨U, hx, i, j, h⟩ := M.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial a b heq
    obtain rfl := topOfMem hx
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    have hj : j = 𝟙 _ := Subsingleton.elim _ _
    simpa [hi, hj] using h
  · intro a
    obtain ⟨U, hx, s, hs⟩ := M.presheaf.exists_germ_eq a
    obtain rfl := topOfMem hx
    exact ⟨s, hs⟩

/-- On a scheme with at most one point, a map of module sheaves that is
bijective on global sections is an isomorphism. -/
theorem schemeSinglePointModule_isIso_of_bijective_top {C : Scheme.{u}} [Subsingleton C]
    {M N : C.Modules} (f : M ⟶ N) (hf : Function.Bijective (f.val.app (op ⊤))) : IsIso f := by
  apply schemeModule_isIso_of_stalk_bijective
  intro x
  have heq : (schemeModuleStalkMap f x) ∘ (M.presheaf.germ ⊤ x trivial) =
      (N.presheaf.germ ⊤ x trivial) ∘ f.app ⊤ :=
    funext (schemeModuleStalkMap_germ f x ⊤ trivial)
  have both : Function.Bijective ((schemeModuleStalkMap f x) ∘ (M.presheaf.germ ⊤ x trivial)) :=
    heq ▸ (topGerm_bijective N x).comp hf
  exact (Function.Bijective.of_comp_iff _ (topGerm_bijective M x)).mp both

/-- When the relative direct image is a line, fibre H⁰ is one-dimensional,
and some actual germ specializes nontrivially, the canonical geometric
degree-zero base-change map is an isomorphism. -/
theorem schemeGeometricH0BaseChangeMap_isIso {B X : Scheme.{u}} (π : X ⟶ B) (J : X.Modules)
    (hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J)) (b : B)
    (hone : schemeGeometricFibreCohomologyDimension π J 0 b = 1)
    (hn : ∃ s, schemeGeometricH0Specialization π J b s ≠ 0) :
    IsIso (schemeH0BaseChangeMap π J (schemeGeometricPointAt B b)) := by
  let K := AlgebraicClosure (B.residueField b)
  let T := Spec (.of K)
  let idT : T ⟶ Spec (.of K) := 𝟙 _
  let t := schemeGeometricPointAt B b
  let q := schemeGeometricFibreMap π b
  let F := schemeGeometricFibreModule π J b
  let P := (Scheme.Modules.pushforward π).obj J
  let M := (Scheme.Modules.pullback t).obj P
  let N := (Scheme.Modules.pushforward q).obj F
  let O := SheafOfModules.unit T.ringCatSheaf
  let := schemeGlobalSectionsModuleOfMorphism idT O
  let := schemeGlobalSectionsModuleOfMorphism idT M
  let := schemeGlobalSectionsModuleOfMorphism idT N
  let := schemeGlobalSectionsModuleOfMorphism q F
  let := schemeModuleCohomologyModule q F 0
  let := schemeModuleCohomologyModule idT O 0
  obtain ⟨frame⟩ := schemeLineOnField_exists_frame M (schemePullback_lineCharts t P hpush)
  have hM : Module.finrank K Γ(M, ⊤) = 1 := by
    rw [← (schemeGlobalSectionsIso idT frame).finrank_eq, ← (schemeModuleCohomologyEquiv₀ idT O).finrank_eq]
    exact properScheme_structureH0_finrank idT
  have hF : Module.finrank K Γ(F, ⊤) = 1 :=
    (schemeModuleCohomologyEquiv₀ q F).finrank_eq.symm.trans hone
  have hNF : Module.finrank K Γ(N, ⊤) = Module.finrank K Γ(F, ⊤) := by
    simpa only [idT, Category.comp_id] using
      (schemeModulePushforwardGlobalSectionsEquiv q (𝟙 T) F).finrank_eq
  have : IsSimpleModule K Γ(M, ⊤) := isSimpleModule_iff_finrank_eq_one.mpr hM
  have : IsSimpleModule K Γ(N, ⊤) := isSimpleModule_iff_finrank_eq_one.mpr (hNF.trans hF)
  let f : M ⟶ N := schemeH0BaseChangeMap π J t
  let l : Γ(M, ⊤) →ₗ[K] Γ(N, ⊤) := schemeGlobalSectionsMap idT f
  have hl : l ≠ 0 := by
    obtain ⟨s, hs⟩ := hn
    intro h
    apply hs
    exact LinearMap.congr_fun h
      (schemePointPullbackStalkToGlobal t b (schemeGeometricPointAt_apply b) P s)
  have hb : Function.Bijective l := LinearMap.bijective_of_ne_zero hl
  exact schemeSinglePointModule_isIso_of_bijective_top f hb

end Normalizer
