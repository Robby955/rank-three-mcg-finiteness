import Normalizer.CorankOneEvaluation
import Normalizer.ProperGlobalCharacter
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Closed-point tests for evaluation of independent global sections. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry

universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] (p : X ⟶ Spec (.of K))

/-- The actual map from constants to the residue field is onto at a closed point. -/
theorem schemeClosedPoint_scalar_surjective [IsAlgClosed K] [LocallyOfFiniteType p]
    (x : X) (h : IsClosed ({x} : Set X)) :
    Function.Surjective ((IsLocalRing.residue (X.presheaf.stalk x)).comp
      ((X.presheaf.germ ⊤ x trivial).hom.comp (schemeConstantMap p))) := by
  let c := (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop
  have hc : X.toSpecΓ ≫ Spec.map c = p := by
    simp only [c, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom]
    simp
  have he : c ≫ X.presheaf.germ ⊤ x trivial ≫ X.residue x = (residueFieldIsoBase p x h).inv := by
    apply Spec.map_injective
    simp only [Spec.map_comp, SpecMap_residueFieldIsoBase_inv, Scheme.fromSpecResidueField,
      ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, hc]
  change Function.Surjective (c ≫ X.presheaf.germ ⊤ x trivial ≫ X.residue x)
  rw [he]
  exact ((ConcreteCategory.bijective_of_isIso _).2)

variable (G : X.Modules) {n : ℕ}

/-- Residues of a global section's germ in a stalk basis. A section vanishes in
the fiber precisely when this additive map sends the section to zero. -/
def schemeSectionFiberCoordinates (x : X)
    (b : Module.Basis (Fin (n+1)) (X.presheaf.stalk x) (G.presheaf.stalk x)) :
    Γ(G, ⊤) →+ (Fin (n+1) → IsLocalRing.ResidueField (X.presheaf.stalk x)) where
  toFun t l := IsLocalRing.residue _ (b.repr (G.presheaf.germ ⊤ x trivial t) l)
  map_zero' := by ext l; simp
  map_add' t v := by ext l; simp

private theorem independent_in_fiber [IsAlgClosed K] [LocallyOfFiniteType p]
    (s : Fin n → Γ(G, ⊤)) (hs : letI := schemeGlobalSectionsModuleOfMorphism p G
      LinearIndependent K s) (x : X) (hx : IsClosed ({x} : Set X))
    (b : Module.Basis (Fin (n+1)) (X.presheaf.stalk x) (G.presheaf.stalk x))
    (hn : ∀ t, schemeSectionFiberCoordinates G x b t = 0 → t = 0) :
    LinearIndependent (IsLocalRing.ResidueField (X.presheaf.stalk x))
      ((schemeSectionFiberCoordinates G x b) ∘ s) := by
  let := schemeGlobalSectionsModuleOfMorphism p G
  apply hs.map_of_surjective_injectiveₛ _ (schemeSectionFiberCoordinates G x b)
    (schemeClosedPoint_scalar_surjective p x hx) ((injective_iff_map_eq_zero _).2 hn)
  intro a t
  ext l
  change IsLocalRing.residue _ (b.repr (G.presheaf.germ ⊤ x trivial (schemeConstantMap p a • t)) l) =
    IsLocalRing.residue _ (X.presheaf.germ ⊤ x trivial (schemeConstantMap p a)) * _
  rw [schemeModule_germ_smul, map_smul]
  exact map_mul _ _ _

variable {I : Type u} [Fintype I] (k : I ≃ Fin (n+1)) {U : X.Opens}
  (e : (schemeTrivialBundle X I).over U ≅ G.over U)

private theorem coordinate_specializes {x y : X} (h : x ⤳ y) (hy : y ∈ U)
    (t : Γ(G, ⊤)) (l : Fin (n+1)) :
    X.presheaf.stalkSpecializes h ((schemeLocalFrameStalkBasis k e y hy).repr
      (G.presheaf.germ ⊤ y trivial t) l) =
    (schemeLocalFrameStalkBasis k e x (h.mem_open U.isOpen hy)).repr
      (G.presheaf.germ ⊤ x trivial t) l := by
  let a := G.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t
  have hg (z : X) (hz : z ∈ U) : G.presheaf.germ U z hz a = G.presheaf.germ ⊤ z trivial t :=
    G.presheaf.germ_res_apply _ z hz t
  rw [← hg y hy, ← hg x (h.mem_open U.isOpen hy), schemeLocalFrameStalkBasis_repr_germ k e y hy U le_rfl,
    schemeLocalFrameStalkBasis_repr_germ k e x _ U le_rfl]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_stalkSpecializes hy h) _

/-- If no nonzero global section vanishes in any closed fiber, the evaluation of
n independent global sections in a rank n+1 bundle has determinant-line quotient. -/
theorem schemeCorankOneEvaluation_shortExact_of_closedPoint_nonvanishing
    [IsAlgClosed K] [LocallyOfFiniteType p] (s : Fin n → Γ(G, ⊤))
    {J : Type u} [Fintype J] (j : J ≃ Fin n)
    (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent K s)
    (h : ∀ y : X, IsClosed ({y} : Set X) → ∃ (U : X.Opens) (hy : y ∈ U)
      (e : (schemeTrivialBundle X I).over U ≅ G.over U), ∀ t,
      schemeSectionFiberCoordinates G y (schemeLocalFrameStalkBasis k e y hy) t = 0 → t = 0) :
    (schemeCorankOneEvaluationComplex G s j).ShortExact := by
  have := LocallyOfFiniteType.jacobsonSpace p
  apply schemeCorankOneEvaluation_shortExact G s j k
  intro x
  obtain ⟨y, hyx, hy⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  have hxy := specializes_iff_mem_closure.mpr hyx
  obtain ⟨U, hyU, e, hn⟩ := h y hy
  let by' := schemeLocalFrameStalkBasis k e y hyU
  let v := fun i => G.presheaf.germ ⊤ y trivial (s i)
  obtain ⟨c, hc⟩ := exists_basis_with_tail_of_residue_independent by' v
    (independent_in_fiber p G s hs y hy by' hn)
  let f := (IsLocalRing.residue (X.presheaf.stalk x)).comp (X.presheaf.stalkSpecializes hxy).hom
  have hm : IsUnit (by'.toMatrix c) := (Matrix.isUnit_iff_isUnit_det _).2 (by'.isUnit_det c)
  have hi := (Matrix.linearIndependent_cols_iff_isUnit.mpr (hm.map f.mapMatrix)).comp
    Fin.succ (Fin.succ_injective n)
  refine ⟨U, hxy.mem_open U.isOpen hyU, e, ?_⟩
  convert hi using 1
  funext i l
  change _ = f (by'.repr (c i.succ) l)
  rw [hc]
  exact (congrArg (IsLocalRing.residue _) (coordinate_specializes G k e hxy hyU (s i) l)).symm

end Normalizer
