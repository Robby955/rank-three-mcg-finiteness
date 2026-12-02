import Normalizer.RankSevenBracketExclusion
import Normalizer.SectionDeterminantTrivialization

/-! Full-rank evaluation under the slope bound on a smooth proper curve. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
  (G : X.Modules) {I : Type u} [Fintype I] {n : ℕ} (k : I ≃ Fin (n + 1))

/-- Independent global sections stay independent over the residue field of a
closed point if evaluation there has zero kernel. The number of sections can
differ from the bundle rank. -/
theorem schemeClosedPoint_independentFiberCoordinates [IsAlgClosed K] [LocallyOfFiniteType p]
    {J : Type*} (s : J → Γ(G, ⊤))
    (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent K s)
    (y : X) (hy : IsClosed ({y} : Set X))
    (b : Module.Basis (Fin (n + 1)) (X.presheaf.stalk y) (G.presheaf.stalk y))
    (hn : ∀ t, schemeSectionFiberCoordinates G y b t = 0 → t = 0) :
    LinearIndependent (IsLocalRing.ResidueField (X.presheaf.stalk y))
      ((schemeSectionFiberCoordinates G y b) ∘ s) := by
  let := schemeGlobalSectionsModuleOfMorphism p G
  apply hs.map_of_surjective_injectiveₛ _ (schemeSectionFiberCoordinates G y b)
    (schemeClosedPoint_scalar_surjective p y hy) ((injective_iff_map_eq_zero _).2 hn)
  intro a t
  ext j
  change IsLocalRing.residue _ (b.repr (G.presheaf.germ ⊤ y trivial (schemeConstantMap p a • t)) j) =
    IsLocalRing.residue _ (X.presheaf.germ ⊤ y trivial (schemeConstantMap p a)) * _
  rw [schemeModule_germ_smul, map_smul]
  exact map_mul _ _ _

private theorem stalkMatrix_specializes [DecidableEq I] {x y : X} (h : x ⤳ y) {U : X.Opens} (hy : y ∈ U)
    (e : (schemeTrivialBundle X I).over U ≅ G.over U) (s : I → Γ(G, ⊤)) :
    let b (z : X) (hz : z ∈ U) := (schemeLocalFrameStalkBasis k e z hz).reindex k.symm
    (X.presheaf.stalkSpecializes h).hom.mapMatrix (schemeSectionStalkMatrix G I s y (b y hy)) =
      schemeSectionStalkMatrix G I s x (b x (h.mem_open U.isOpen hy)) := by
  classical
  ext i j
  let a := G.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s j)
  have hg (z : X) (hz : z ∈ U) : G.presheaf.germ U z hz a = G.presheaf.germ ⊤ z trivial (s j) :=
    G.presheaf.germ_res_apply _ z hz _
  change X.presheaf.stalkSpecializes h (((schemeLocalFrameStalkBasis k e y hy).reindex k.symm).repr
    (G.presheaf.germ ⊤ y trivial (s j)) i) = _
  simp only [schemeSectionStalkMatrix, frameCoordinateMatrix, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm]
  rw [← hg y hy, ← hg x (h.mem_open U.isOpen hy), schemeLocalFrameStalkBasis_repr_germ k e y hy U le_rfl,
    schemeLocalFrameStalkBasis_repr_germ k e x _ U le_rfl]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_stalkSpecializes hy h) _

variable [IsIntegral X] [IsAlgClosed K] [IsProper p] [Smooth p]

include k in
/-- Rank-many independent global sections of a bundle with nonpositive saturated
line degrees give a global trivialization by those very sections. This applies in
particular to the seven sections of the genus-five (3,11) branch. -/
theorem properSmoothCurve_fullRankEvaluation_isIso_of_line_degree_bound
    (dimX : topologicalKrullDim X ≤ 1)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U))
    (hbound : schemeSaturatedLineDegreesNonpositive p G) (s : I → Γ(G, ⊤))
    (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent K s) :
    IsIso (schemeSectionFrameMap G I s) := by
  classical
  have := LocallyOfFiniteType.jacobsonSpace p
  choose U hx e using fun x => charts x
  let b (x : X) := (schemeLocalFrameStalkBasis k (e x).some x (hx x)).reindex k.symm
  apply (schemeSectionFrameMap_isIso_iff_unit_det G I s b).2
  intro x
  obtain ⟨y, hyx, hy⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  have hxy := specializes_iff_mem_closure.mpr hyx
  let b₀ := schemeLocalFrameStalkBasis k (e y).some y (hx y)
  have hi := schemeClosedPoint_independentFiberCoordinates p G s hs y hy b₀ (fun t ht => by
    by_contra hn
    exact properSmoothCurve_section_fiber_ne_zero_of_line_degree_bound p G dimX k
      charts hbound t hn y b₀ ht)
  let κ := IsLocalRing.ResidueField (X.presheaf.stalk y)
  let reindex := LinearEquiv.funCongrLeft κ κ k
  have hm : IsUnit ((IsLocalRing.residue (X.presheaf.stalk y)).mapMatrix
      (schemeSectionStalkMatrix G I s y (b y))) := by
    apply Matrix.linearIndependent_cols_iff_isUnit.mp
    have hcol : ((IsLocalRing.residue (X.presheaf.stalk y)).mapMatrix
        (schemeSectionStalkMatrix G I s y (b y))).col =
        reindex.toLinearMap ∘ (schemeSectionFiberCoordinates G y b₀) ∘ s := by
      ext i j
      exact congrArg (IsLocalRing.residue (X.presheaf.stalk y)) (Module.Basis.repr_reindex_apply _ _ _ _)
    rw [hcol]
    exact hi.map' reindex.toLinearMap (LinearMap.ker_eq_bot.mpr reindex.injective)
  have hd : IsUnit (schemeSectionStalkMatrix G I s y (b y)).det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hm).ne_zero
  let b' := (schemeLocalFrameStalkBasis k (e y).some x (hxy.mem_open (U y).isOpen (hx y))).reindex k.symm
  apply (frameCoordinateMatrix_isUnit_det_basis_iff b' (b x) _).mp
  have he := stalkMatrix_specializes G k hxy (hx y) (e y).some s
  change IsUnit (schemeSectionStalkMatrix G I s x b').det
  rw [← he, ← RingHom.map_det]
  exact hd.map _

include k in
/-- On a smooth proper curve, the same slope bound makes the full space of
global sections finite-dimensional and bounds its dimension by the rank. -/
theorem properSmoothCurve_globalSections_finrank_le_of_line_degree_bound
    (dimX : topologicalKrullDim X ≤ 1)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U))
    (hbound : schemeSaturatedLineDegreesNonpositive p G) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.Finite K Γ(G, ⊤) ∧ Module.finrank K Γ(G, ⊤) ≤ n + 1 := by
  classical
  let := schemeGlobalSectionsModuleOfMorphism p G
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X)) isClosed_univ.isLocallyClosed
  obtain ⟨U, hyU, ⟨e⟩⟩ := charts y
  let b := schemeLocalFrameStalkBasis k e y hyU
  let B := Module.Free.chooseBasis K Γ(G, ⊤)
  have hi := schemeClosedPoint_independentFiberCoordinates p G B B.linearIndependent y hy b
    (fun t ht => by
      by_contra hn
      exact properSmoothCurve_section_fiber_ne_zero_of_line_degree_bound p G dimX k
        charts hbound t hn y b ht)
  have := hi.finite
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex K Γ(G, ⊤))
  refine ⟨Module.Finite.of_basis B, ?_⟩
  rw [Module.finrank_eq_card_basis B]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hi.fintype_card_le_finrank

include k in
/-- A bundle of positive rank with nonzero determinant degree admits strictly
fewer sections than its rank under the saturated-line degree bound. -/
theorem properSmoothCurve_globalSections_finrank_lt_of_det_degree_ne_zero
    (dimX : topologicalKrullDim X ≤ 1)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U))
    (hbound : schemeSaturatedLineDegreesNonpositive p G)
    (hdet : schemeCohomologicalLineDegree p (schemeExteriorSheaf G (n + 1)) ≠ 0) :
    letI := schemeGlobalSectionsModuleOfMorphism p G
    Module.finrank K Γ(G, ⊤) < n + 1 := by
  classical
  let := schemeGlobalSectionsModuleOfMorphism p G
  by_contra! h
  obtain ⟨s, hs⟩ := exists_linearIndependent_of_le_finrank h
  let s' := s ∘ k
  have := properSmoothCurve_fullRankEvaluation_isIso_of_line_degree_bound p G k
    dimX charts hbound s' (hs.comp k k.injective)
  have hdeg := schemeCohomologicalLineDegree_iso p
    (bundleTopExteriorSheafIso k (asIso (schemeSectionFrameMap G I s')))
  apply hdet
  rw [← hdeg, schemeCohomologicalLineDegree, sub_self]

end Normalizer
