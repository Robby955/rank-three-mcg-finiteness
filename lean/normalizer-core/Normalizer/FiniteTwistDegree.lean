import Normalizer.FiniteLineSections
import Normalizer.LineSheafExtensionTwist
import Normalizer.SectionCokernelCohomology
import Normalizer.DegreeTwoBracketKernel
import Normalizer.ModulePushforwardSections

/-! Twisting a module supported on a finite closed subscheme by a line. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u

variable {X D : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i] [DiscreteTopology D]
  (M : X.Modules) (rc : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ M.over U))

private def isolateSupport (x : X) : X.Opens :=
  ⟨(i '' {z | i z ≠ x})ᶜ, (i.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)).isOpen_compl⟩

private theorem mem_isolateSupport (x : X) : x ∈ isolateSupport i x := by
  rintro ⟨y, hy, he⟩
  exact hy he

private theorem eq_of_mem_isolateSupport (x : X) (y : D) (hy : i y ∈ isolateSupport i x) :
    i y = x := by
  by_contra h
  exact hy ⟨y, h, rfl⟩

omit [DiscreteTopology D] in
private theorem emptySection_eq (F : D.Modules) (V : D.Opens) (hV : V = ⊥)
    (a b : F.val.obj (op V)) : a = b := by
  subst V
  let S : TopCat.Sheaf AddCommGrpCat.{u} D := ⟨F.val.presheaf, F.isSheaf⟩
  apply S.eq_of_locally_eq' (fun _ : PEmpty.{u+1} => ⊥) ⊥
    (fun e => PEmpty.elim e) (by simp) a b
  intro e
  exact PEmpty.elim e

/-- A sheaf locally isomorphic to a module pushed forward from a discrete
closed subscheme is globally isomorphic to that module. The separating
opens retain the entire nonreduced module at each support point. -/
def discreteClosedPushforward_isoOfLocal (F : D.Modules) (H : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
      (H.over U ≅ ((Scheme.Modules.pushforward i).obj F).over U)) :
    H ≅ (Scheme.Modules.pushforward i).obj F := by
  classical
  choose U hx frame using h
  let V (x : X) := U x ⊓ isolateSupport i x
  let T := (Scheme.Modules.pushforward i).obj F
  have cover : iSup V = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x, mem_isolateSupport i x⟩
  let ev (x : X) (W : X.Opens) (h : W ≤ V x) :=
    ((SheafOfModules.evaluation (X.ringCatSheaf.over (U x))
      (op (Over.mk (homOfLE (h.trans inf_le_left))))).mapIso (frame x).some).toLinearEquiv
  have nat (x : X) (W Z : X.Opens) (h : W ≤ Z) (l : Z ≤ V x) (a : H.val.obj (op Z)) :
      T.val.restrictₛₗ (homOfLE h).op (ev x Z l a) =
        ev x W (h.trans l) (H.val.restrictₛₗ (homOfLE h).op a) := by
    let g : Over.mk (homOfLE ((h.trans l).trans (show V x ≤ U x from inf_le_left))) ⟶
        Over.mk (homOfLE (l.trans (show V x ≤ U x from inf_le_left))) := Over.homMk (homOfLE h)
    exact (PresheafOfModules.naturality_apply (frame x).some.hom.val g.op a).symm
  have agree (x y : X) (W : X.Opens) (h : W ≤ V x) (l : W ≤ V y) (a : H.val.obj (op W)) :
      ev x W h a = ev y W l a := by
    by_cases hxy : x = y
    · subst y
      rfl
    · have he : i ⁻¹ᵁ W = ⊥ := by
        apply le_antisymm _ bot_le
        intro z hz
        exact (hxy ((eq_of_mem_isolateSupport i x z (h hz).2).symm.trans
          (eq_of_mem_isolateSupport i y z (l hz).2))).elim
      exact emptySection_eq F (i ⁻¹ᵁ W) he _ _
  let q := glueLocalModuleMorphisms H T V cover (fun x W h => (ev x W h).toLinearMap) nat agree
  have hlocal (x : X) (W : X.Opens) (h : W ≤ V x) : Function.Bijective (q.val.app (op W)) := by
    have eqn : (q.val.app (op W) : _ → _) = ev x W h := by
      funext a
      exact glueLocalModuleMorphisms_local H T V cover (fun x W h => (ev x W h).toLinearMap) nat agree x W h a
    rw [eqn]
    exact (ev x W h).bijective
  have := modulePresheaf_locallyInjective_of_cover q.val V cover (fun x W h => (hlocal x W h).1)
  have := modulePresheaf_locallySurjective_of_cover q.val V cover (fun x W h => (hlocal x W h).2)
  let b := (SheafOfModules.toSheaf X.ringCatSheaf).map q
  have hi : Sheaf.IsLocallyInjective b := by
    change PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X) q.val
    infer_instance
  have hs : Sheaf.IsLocallySurjective b := by
    change PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) q.val
    infer_instance
  have : IsIso b := (Sheaf.isLocallyBijective_iff_isIso b).mp ⟨hi, hs⟩
  have := isIso_of_reflects_iso q (SheafOfModules.toSheaf X.ringCatSheaf)
  exact asIso q

omit [DiscreteTopology D] in
/-- A line twist preserves the entire pushed-forward module of a finite
closed subscheme over a field, including its nilpotent structure. -/
def finiteClosedPushforward_lineTwistIso {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [IsFinite (i ≫ p)] (F : D.Modules) :
    moduleHomSheaf M ((Scheme.Modules.pushforward i).obj F) rc ≅
      (Scheme.Modules.pushforward i).obj F := by
  have := finiteScheme_discreteTopology (i ≫ p)
  apply discreteClosedPushforward_isoOfLocal i F
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := charts x
  exact ⟨U, hx, ⟨schemeModuleHomFrameIso M _ rc e⟩⟩

section Cokernels

variable {Y : Scheme.{u}} (M : Y.Modules)
  (rc : ∀ V (a b : Y.ringCatSheaf.obj.obj V), a * b = b * a)
  (charts : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty ((SheafOfModules.unit Y.ringCatSheaf).over U ≅ M.over U))

include charts in
/-- Exactness of the line twist identifies the cokernel of the twisted
monomorphism with the twist of the original cokernel. -/
def lineTwistCokernelIso {A B : Y.Modules} (f : A ⟶ B) [Mono f] :
    cokernel (moduleHomPost M rc f) ≅ moduleHomSheaf M (cokernel f) rc := by
  classical
  choose U hx frame using charts
  have cover : iSup U = ⊤ := by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hx y⟩
  let S := ShortComplex.cokernelSequence f
  have hs : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel f
      mono_f := inferInstanceAs (Mono f)
      epi_g := inferInstanceAs (Epi (cokernel.π f)) }
  have ht := lineSheafHomFunctor_shortExact M rc U cover (fun y => (frame y).some) S hs
  exact (cokernelIsCokernel (moduleHomPost M rc f)).coconePointUniqueUpToIso ht.gIsCokernel

include charts in
/-- Twisting a monomorphism with finite closed cokernel leaves the cokernel
isomorphic to its original value as a module sheaf on the ambient scheme. -/
def lineTwistCokernelIso_of_finiteClosed {k : Type u} [Field k] (p : Y ⟶ Spec (.of k))
    {A B : Y.Modules} (f : A ⟶ B) [Mono f] {Z : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] [IsFinite (i ≫ p)] (F : Z.Modules)
    (model : cokernel f ≅ (Scheme.Modules.pushforward i).obj F) :
    cokernel (moduleHomPost M rc f) ≅ cokernel f :=
  lineTwistCokernelIso M rc charts f ≪≫ (moduleHomFunctor M rc).mapIso model ≪≫
    finiteClosedPushforward_lineTwistIso i M rc charts p F ≪≫ model.symm

end Cokernels

section ScalarReduction

variable {Y : Scheme.{u}} {k : Type u} [Field k] (p : Y ⟶ Spec (.of k))
  (A B : Y.Modules) (f : A ⟶ B) [Mono f]
  (hA : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty ((SheafOfModules.unit Y.ringCatSheaf).over U ≅ A.over U))
  (hB : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty ((SheafOfModules.unit Y.ringCatSheaf).over U ≅ B.over U))

include hA hB in
/-- A finite closed structure-sheaf model for monic scalar line maps yields
one for each monomorphism of two lines. On each frame of the target the
untwisted cokernel agrees with its scalar reduction. -/
theorem lineMono_cokernel_finiteClosedStructure_of_scalar
    (scalar : ∀ (L : Y.Modules)
      (_hL : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
        Nonempty ((SheafOfModules.unit Y.ringCatSheaf).over U ≅ L.over U))
      (g : L ⟶ SheafOfModules.unit Y.ringCatSheaf), Mono g →
      ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
        Nonempty (cokernel g ≅ (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
      Nonempty (cokernel f ≅ (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) := by
  classical
  let r := fun V a b => @mul_comm (Y.presheaf.obj V) _ a b
  have frameB := hB
  choose U hx frames using frameB
  let e (y : Y) := (frames y).some
  have cover : iSup U = ⊤ := by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hx y⟩
  let ends := moduleHomLineScalarIso B r U cover e
  let f' := moduleHomPost B r f
  let g := f' ≫ ends.inv
  have : Mono f' := moduleHomPost_mono B r f
  have hm : Mono g := by dsimp only [g]; infer_instance
  have hL (y : Y) : ∃ W : Y.Opens, y ∈ W ∧ Nonempty
      ((SheafOfModules.unit Y.ringCatSheaf).over W ≅ (moduleHomSheaf B A r).over W) := by
    obtain ⟨W, hyW, ⟨a⟩⟩ := hA y
    exact ⟨W ⊓ U y, ⟨hyW, hx y⟩, ⟨schemeLineChartRestrict inf_le_left a ≪≫
      (schemeModuleHomFrameIso B A r (schemeLineChartRestrict inf_le_right (e y))).symm⟩⟩
  obtain ⟨Z, i, hi, hfin, ⟨d⟩⟩ := scalar _ hL g hm
  let : DiscreteTopology Z := finiteScheme_discreteTopology (i ≫ p)
  let h := (lineTwistCokernelIso B r hB f).symm ≪≫ (cokernelCompIsIso f' ends.inv).symm ≪≫ d
  refine ⟨Z, i, hi, hfin, ⟨discreteClosedPushforward_isoOfLocal i _ _ (fun y => ?_)⟩⟩
  exact ⟨U y, hx y, ⟨(schemeModuleHomFrameIso B (cokernel f) r (e y)).symm ≪≫
    (SheafOfModules.overFunctor Y.ringCatSheaf (U y)).mapIso h⟩⟩

end ScalarReduction

section FiniteCohomology

variable {Y Z : Scheme.{u}} {k : Type u} [Field k]
  (i : Z ⟶ Y) (p : Y ⟶ Spec (.of k))

local notation "P" => Functor.obj (Scheme.Modules.pushforward i) (SheafOfModules.unit (Scheme.ringCatSheaf Z))

/-- Degree-zero cohomology of the pushed-forward structure sheaf is the
coordinate ring of the full source, linearly over the specified field. -/
def closedStructurePushforwardH0Equiv :
    letI := schemeModuleCohomologyModule p P 0
    letI := schemeGlobalFunctionsAlgebra (i ≫ p)
    Sheaf.H ((schemeModulesToAbelianSheaves Y).obj P) 0 ≃ₗ[k] Γ(Z, ⊤) := by
  letI := schemeModuleCohomologyModule p P 0
  letI := schemeGlobalSectionsModuleOfMorphism p P
  letI := schemeGlobalFunctionsAlgebra (i ≫ p)
  exact (schemeModuleCohomologyEquiv₀ p P).trans (schemeModulePushforwardGlobalSectionsEquiv i p _)

/-- The structure sheaf of a finite closed subscheme has finite-dimensional
ambient degree-zero cohomology and vanishing ambient cohomology in every
positive degree. -/
theorem finiteClosedStructurePushforward_cohomology [IsClosedImmersion i] [IsFinite (i ≫ p)] :
    let := schemeModuleCohomologyModule p P 0
    Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves Y).obj P) 0) ∧
      ∀ n, Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves Y).obj P) (n + 1)) := by
  let := schemeModuleCohomologyModule p P 0
  let := schemeGlobalFunctionsAlgebra (i ≫ p)
  have := finiteScheme_globalFunctions_finite (i ≫ p)
  exact ⟨Module.Finite.equiv (closedStructurePushforwardH0Equiv i p).symm,
    finiteClosedPushforward_positiveCohomology_subsingleton i (i ≫ p) _⟩

end FiniteCohomology

end Normalizer
