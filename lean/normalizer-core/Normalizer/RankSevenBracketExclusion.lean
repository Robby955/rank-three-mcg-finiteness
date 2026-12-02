import Normalizer.DegreeTwoBracketKernel
import Normalizer.LowSlopeEvaluation

/-! Rank-seven evaluation and the degree-two bracket exclusion on the same ambient quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (.of k))

/-- Cohomological line degree is invariant under sheaf isomorphisms. -/
theorem schemeCohomologicalLineDegree_iso {A B : X.Modules} (e : A ≅ B) :
    schemeCohomologicalLineDegree p A = schemeCohomologicalLineDegree p B := by
  have hd (n : ℕ) : Module.finrank k (schemeModuleCohomologyGraded p A n) =
      Module.finrank k (schemeModuleCohomologyGraded p B n) := by
    let := schemeModuleCohomologyModule p A n
    let := schemeModuleCohomologyModule p B n
    let F := schemeModulesToAbelianSheaves X
    let iso := F.mapIso e
    let l : Sheaf.H (F.obj A) n ≃ₗ[k] Sheaf.H (F.obj B) n :=
      { schemeModuleCohomologyMap p e.hom n with
        invFun := schemeModuleCohomologyMap p e.inv n
        left_inv := fun x => by
          change Sheaf.H.map iso.inv n (Sheaf.H.map iso.hom n x) = x
          rw [← Sheaf.H.map_comp_apply, iso.hom_inv_id, Sheaf.H.map_id_apply]
        right_inv := fun y => by
          change Sheaf.H.map iso.hom n (Sheaf.H.map iso.inv n y) = y
          rw [← Sheaf.H.map_comp_apply, iso.inv_hom_id, Sheaf.H.map_id_apply] }
    exact l.finrank_eq
  unfold schemeCohomologicalLineDegree schemeModuleCohomologyEuler GradedObject.eulerChar
  simp only [hd]

/-- A nonzero section of a degree-zero line on a smooth proper integral curve
trivializes that line. In local coordinates its stalk maps multiply by units. -/
theorem properSmoothCurve_lineSection_isIso_of_degree_zero [IsIntegral X] [IsAlgClosed k]
    [IsProper p] [Smooth p] (Q : X.Modules) (t : Γ(Q, ⊤)) (ht : t ≠ 0)
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ Q.over V))
    (dimX : topologicalKrullDim X ≤ 1) (hQ : schemeCohomologicalLineDegree p Q = 0) :
    IsIso (schemeSectionHom Q t) := by
  classical
  have := properScheme_isNoetherian_overField p
  obtain ⟨_, U, hU, ⟨frame⟩⟩ := exists_finite_lineCharts Q charts
  apply schemeModule_isIso_of_stalk_bijective
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : X.Opens) from trivial))
  let c := (schemeLocalStalkEquiv (frame i).symm x hi).trans (schemeUnitStalkEquiv x)
  let d := X.presheaf.germ (U i) x hi (sectionLocalEquation Q t (frame i) (U i) le_rfl)
  have hd : IsUnit d := properSmoothCurve_section_unit_of_degree_nonpos p Q t U frame hU ht
    dimX hQ.le i (U i) le_rfl x hi
  apply (Function.Bijective.of_comp_iff' c.bijective _).mp
  have eqn : (fun z => c (schemeModuleStalkMap (schemeSectionHom Q t) x z)) =
      (fun z => schemeUnitStalkEquiv x z * d) := by
    funext z
    obtain ⟨V, h, hx, r, rfl⟩ := (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).exists_le_germ_eq z hi
    rw [schemeModuleStalkMap_germ, schemeUnitStalkEquiv_germ]
    change schemeUnitStalkEquiv x (schemeLocalStalkEquiv (frame i).symm x hi
      (Q.presheaf.germ V x hx ((schemeSectionHom Q t).val.app (op V) r))) = _
    rw [schemeLocalStalkEquiv_germ _ x hi V h hx, schemeUnitStalkEquiv_germ]
    change X.presheaf.germ V x hx ((frame i).inv.val.app (op (Over.mk (homOfLE h)))
      ((schemeSectionHom Q t).val.app (op V) r)) = _
    rw [schemeSectionHom_coordinate, map_mul]
    congr 1
    exact (congrArg (X.presheaf.germ V x hx)
      (sectionLocalEquation_restrict Q t (frame i) h le_rfl)).symm.trans
        (TopCat.Presheaf.germ_res_apply _ _ _ _ _)
  change Function.Bijective (fun z => c (schemeModuleStalkMap (schemeSectionHom Q t) x z))
  rw [eqn]
  exact (IsUnit.isUnit_iff_mulRight_bijective.mp hd).comp (schemeUnitStalkEquiv x).bijective

variable [IsIntegral X] [IsAlgClosed k] [IsProper p] [Smooth p] [CharZero X.functionField]
  (E : X.Modules) (I : E.Submodule) [Subsingleton Γ(E, ⊤)]
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m s : E.val.obj V),
    E.val.map f (action V m s) = action W (E.val.map f m) (E.val.map f s))
  (jacobi : ∀ V (a b m : E.val.obj V), action V m (action V b a) =
    action V (action V m b) a - action V (action V m a) b)
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (alternating : ∀ V (z : E.val.obj V), action V z z = 0)
  {α : Type u} [Finite α] (U : α → X.Opens) [∀ a, QuasiCompact (U a).ι] (hU : iSup U = ⊤)
  (triv : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ I.toSheafOfModules.over (U a))
  (e : E.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] SlThree X.functionField)
  (he : ∀ (V : X.Opens) (hx : genericPoint X ∈ V) (m s : Γ(E, V)),
    e (E.presheaf.germ V (genericPoint X) hx (action (op V) m s)) =
      ⁅e (E.presheaf.germ V (genericPoint X) hx s), e (E.presheaf.germ V (genericPoint X) hx m)⁆)
local notation "G" => ambientQuotientSheaf E I
local notation "M" => I.toSheafOfModules
local notation "rc" => fun V a b => @mul_comm (X.presheaf.obj V) _ a b

include U hU triv e he action_res jacobi skew alternating in
/-- The rank-seven branch with six independent sections is impossible under the
rank-one slope bound, the small-pole condition, and the stated degrees of the dual
line and the projected target. Evaluation and its line quotient are constructed. -/
theorem rankSeven_degreeTwoBracket_exclusion {ι : Type u} [Fintype ι] (seven : ι ≃ Fin 7)
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((schemeTrivialBundle X ι).over V ≅ (G).over V))
    (hbound : schemeSaturatedLineDegreesNonpositive p G)
    (s : Fin 6 → Γ(G, ⊤)) (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent k s)
    (dimX : topologicalKrullDim X ≤ 1) (hgon : schemeNoSmallPoleFunction p)
    (hdegL : schemeCohomologicalLineDegree p (schemeDualSheaf M) = 2)
    (hdegH : schemeCohomologicalLineDegree p (moduleHomSheaf M (schemeExteriorSheaf G 7) rc) ≤ 2) :
    False := by
  let six : ULift.{u} (Fin 6) ≃ Fin 6 := Equiv.ulift
  let S := schemeCorankOneEvaluationComplex G s six
  have hex : S.ShortExact := properSmoothCurve_corankOneEvaluation_of_line_degree_bound
    p G dimX seven charts hbound s six hs
  have : Mono S.f := hex.mono_f
  let l : cokernel S.f ≅ schemeExteriorSheaf G 7 :=
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso hex.gIsCokernel
  have hQ (x : X) : ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (cokernel S.f).over V) := by
    obtain ⟨V, hV, ⟨c⟩⟩ := charts x
    exact ⟨V, hV, ⟨bundleTopExteriorSheafIsoOver seven c ≪≫
      (SheafOfModules.overFunctor X.ringCatSheaf V).mapIso l.symm⟩⟩
  have lin (V) (r : X.ringCatSheaf.obj.obj V) (m z : E.val.obj V) :
      action V (r • m) z = r • action V m z := by
    rw [skew V z (r • m), map_smul, skew V m z]
    simp
  have habelian := lineSubsheaf_abelian_of_trivializations E I action action_res lin U hU triv alternating
  exact degreeTwoBracket_exclusion p E I action action_res skew rc
    habelian six S.f U hU triv hQ dimX hgon jacobi e he hdegL
    ((schemeCohomologicalLineDegree_iso p ((moduleHomFunctor M rc).mapIso l)).le.trans hdegH)

include U hU triv e he action_res jacobi skew alternating in
/-- If the degree-zero determinant has a nonzero section, the degree-two exclusion
needs only the degree of the dual line. The section identifies the determinant with
the structure sheaf and therefore identifies the projected target with the dual. -/
theorem rankSeven_degreeTwoBracket_exclusion_of_det_section {ι : Type u} [Fintype ι] (seven : ι ≃ Fin 7)
    (charts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((schemeTrivialBundle X ι).over V ≅ (G).over V))
    (hbound : schemeSaturatedLineDegreesNonpositive p G)
    (s : Fin 6 → Γ(G, ⊤)) (hs : letI := schemeGlobalSectionsModuleOfMorphism p G; LinearIndependent k s)
    (dimX : topologicalKrullDim X ≤ 1) (hgon : schemeNoSmallPoleFunction p)
    (hdegL : schemeCohomologicalLineDegree p (schemeDualSheaf M) = 2)
    (hdegQ : schemeCohomologicalLineDegree p (schemeExteriorSheaf G 7) = 0)
    (t : Γ(schemeExteriorSheaf G 7, ⊤)) (ht : t ≠ 0) : False := by
  let Q := schemeExteriorSheaf G 7
  have hQ (x : X) : ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ Q.over V) := by
    obtain ⟨V, hx, ⟨v⟩⟩ := charts x
    exact ⟨V, hx, ⟨bundleTopExteriorSheafIsoOver seven v⟩⟩
  have := properSmoothCurve_lineSection_isIso_of_degree_zero p Q t ht hQ dimX hdegQ
  have eqdeg := schemeCohomologicalLineDegree_iso p
    ((moduleHomFunctor M rc).mapIso (asIso (schemeSectionHom Q t))).symm
  exact rankSeven_degreeTwoBracket_exclusion p E I action action_res jacobi skew alternating U hU
    triv e he seven charts hbound s hs dimX hgon hdegL (eqdeg.le.trans hdegL.le)

end Normalizer
