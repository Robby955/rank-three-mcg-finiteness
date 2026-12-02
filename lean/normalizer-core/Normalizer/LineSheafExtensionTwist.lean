import Normalizer.LineSheafTensor
import Normalizer.SectionDualEvaluation
import Normalizer.SectionCohomologyExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Actual covariant internal Hom and exact twisting by a locally trivial line.
All maps are defined on local module morphisms. Local frames establish the
line-specific properties; they do not replace the canonical maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Opposite TopologicalSpace Limits AlgebraicGeometry

universe u
variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
  (M : SheafOfModules.{u} R)
  (ring_comm : ∀ V (a b : R.obj.obj V), a * b = b * a)

/-- Postcomposition of an actual internal-Hom section on every smaller open. -/
def moduleHomPostAt {A B : SheafOfModules.{u} R} (f : A ⟶ B) (V : Opens X) :
    (moduleHomSheaf M A ring_comm).val.obj (op V) →ₗ[R.obj.obj (op V)]
      (moduleHomSheaf M B ring_comm).val.obj (op V) where
  toFun F := moduleHomMk M B ring_comm V
    (fun W h => (f.val.app (op W)).hom.comp (moduleHomEval M A ring_comm V W h F))
    (by
      intro W Z h k m
      change B.val.map (homOfLE k).op
        (f.val.app (op W) (moduleHomEval M A ring_comm V W h F m)) = _
      rw [← PresheafOfModules.naturality_apply f.val]
      rw [moduleHomEval_natural]
      rfl)
  map_add' := by
    intro F G
    apply moduleHom_ext M B ring_comm V
    intro W h m
    change f.val.app (op W)
      (moduleHomEval M A ring_comm V W h (F + G) m) = _
    rw [moduleHomEval_add, LinearMap.add_apply, map_add]
    rfl
  map_smul' := by
    intro r F
    apply moduleHom_ext M B ring_comm V
    intro W h m
    change f.val.app (op W)
      (moduleHomEval M A ring_comm V W h (r • F) m) =
        moduleHomEval M B ring_comm V W h
          (r • moduleHomMk M B ring_comm V _ _) m
    rw [moduleHomEval_smul, map_smul, moduleHomEval_smul]
    rfl

/-- The canonical covariant internal-Hom map induced by a sheaf morphism. -/
def moduleHomPost {A B : SheafOfModules.{u} R} (f : A ⟶ B) :
    moduleHomSheaf M A ring_comm ⟶ moduleHomSheaf M B ring_comm where
  val := {
    app := fun V => ModuleCat.ofHom (moduleHomPostAt M ring_comm f V.unop)
    naturality := by
      intro V W k
      ext F
      change moduleHomPostAt M ring_comm f W.unop
        ((moduleHomSheaf M A ring_comm).val.map k F) =
          (moduleHomSheaf M B ring_comm).val.map k
            (moduleHomPostAt M ring_comm f V.unop F)
      apply moduleHom_ext M B ring_comm W.unop
      intro Z h m
      have hk : k = (homOfLE (leOfHom k.unop)).op := Subsingleton.elim _ _
      rw [hk]
      dsimp only [moduleHomPostAt, LinearMap.coe_mk, AddHom.coe_mk]
      rw [moduleHomEval_mk, moduleHom_restrict, moduleHom_restrict,
        moduleHomEval_mk] }

/-- Postcomposition retains its literal evaluation formula. -/
theorem moduleHomPost_eval {A B : SheafOfModules.{u} R} (f : A ⟶ B)
    (V W : Opens X) (h : W ≤ V)
    (F : (moduleHomSheaf M A ring_comm).val.obj (op V))
    (m : M.val.obj (op W)) :
    moduleHomEval M B ring_comm V W h
      ((moduleHomPost M ring_comm f).val.app (op V) F) m =
        f.val.app (op W) (moduleHomEval M A ring_comm V W h F m) := rfl

/-- Covariant internal Hom preserves the identity morphism. -/
theorem moduleHomPost_id (A : SheafOfModules.{u} R) :
    moduleHomPost M ring_comm (𝟙 A) = 𝟙 (moduleHomSheaf M A ring_comm) := by
  ext V F
  apply moduleHom_ext M A ring_comm V.unop
  intro W h m
  rfl

/-- Covariant internal Hom preserves composition with its original order. -/
theorem moduleHomPost_comp {A B C : SheafOfModules.{u} R}
    (f : A ⟶ B) (g : B ⟶ C) :
    moduleHomPost M ring_comm (f ≫ g) =
      moduleHomPost M ring_comm f ≫ moduleHomPost M ring_comm g := by
  ext V F
  apply moduleHom_ext M C ring_comm V.unop
  intro W h m
  rfl

/-- The canonical covariant internal-Hom functor. -/
def moduleHomFunctor : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj A := moduleHomSheaf M A ring_comm
  map f := moduleHomPost M ring_comm f
  map_id := moduleHomPost_id M ring_comm
  map_comp := moduleHomPost_comp M ring_comm

/-- The internal-Hom functor preserves the zero map. -/
theorem moduleHomPost_zero (A B : SheafOfModules.{u} R) :
    moduleHomPost M ring_comm (0 : A ⟶ B) = 0 := by
  ext V F
  apply moduleHom_ext M B ring_comm V.unop
  intro W h m
  rfl

/-- The internal-Hom functor preserves addition of sheaf morphisms. -/
theorem moduleHomPost_add {A B : SheafOfModules.{u} R} (f g : A ⟶ B) :
    moduleHomPost M ring_comm (f + g) =
      moduleHomPost M ring_comm f + moduleHomPost M ring_comm g := by
  ext V F
  apply moduleHom_ext M B ring_comm V.unop
  intro W h m
  rfl

/-- Covariant internal Hom is an additive functor. -/
instance moduleHomFunctor_additive : (moduleHomFunctor M ring_comm).Additive where
  map_add := by intros; exact moduleHomPost_add M ring_comm _ _

/-- Postcomposition by a mono is a mono, without any line hypothesis. -/
theorem moduleHomPost_mono {A B : SheafOfModules.{u} R} (f : A ⟶ B) [Mono f] :
    Mono (moduleHomPost M ring_comm f) := by
  apply (SheafOfModules.forget R).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro V F G hFG
  apply moduleHom_ext M A ring_comm V.unop
  intro W h m
  have hmono : Mono f.val := (SheafOfModules.forget R).map_mono f
  apply PresheafOfModules.injective_of_mono f.val (op W)
  exact congrArg (fun H => moduleHomEval M B ring_comm V.unop W h H m) hFG

private instance moduleSheafEvaluation_additive (V : (Opens X)ᵒᵖ) :
    (SheafOfModules.evaluation R V).Additive := ⟨by intros; rfl⟩

private theorem moduleShortExact_sections_exact
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (V : Opens X) (y : S.X₂.val.obj (op V)) (hy : S.g.val.app (op V) y = 0) :
    ∃ x : S.X₁.val.obj (op V), S.f.val.app (op V) x = y := by
  let E := SheafOfModules.evaluation R (op V)
  let : E.Additive := moduleSheafEvaluation_additive (op V)
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
    inferInstance S hS
  exact (ShortComplex.moduleCat_exact_iff (S.map E)).mp h.1 y hy

private theorem moduleShortExact_sections_injective
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) (V : Opens X) :
    Function.Injective (S.f.val.app (op V)) := by
  let := hS.mono_f
  have : Mono S.f.val := (SheafOfModules.forget R).map_mono S.f
  exact PresheafOfModules.injective_of_mono S.f.val (op V)

private def moduleShortExact_sectionLift
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (V : Opens X) (y : S.X₂.val.obj (op V)) (hy : S.g.val.app (op V) y = 0) :
    S.X₁.val.obj (op V) :=
  (moduleShortExact_sections_exact S hS V y hy).choose

private theorem moduleShortExact_sectionLift_spec
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    (V : Opens X) (y : S.X₂.val.obj (op V)) (hy : S.g.val.app (op V) y = 0) :
    S.f.val.app (op V) (moduleShortExact_sectionLift S hS V y hy) = y :=
  (moduleShortExact_sections_exact S hS V y hy).choose_spec

private def moduleHomKernelLift
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) (V : Opens X)
    (F : (moduleHomSheaf M S.X₂ ring_comm).val.obj (op V))
    (hF : (moduleHomPost M ring_comm S.g).val.app (op V) F = 0) :
    (moduleHomSheaf M S.X₁ ring_comm).val.obj (op V) := by
  have hz (W : Opens X) (h : W ≤ V) (m : M.val.obj (op W)) :
      S.g.val.app (op W) (moduleHomEval M S.X₂ ring_comm V W h F m) = 0 :=
    congrArg (fun H => moduleHomEval M S.X₃ ring_comm V W h H m) hF
  refine moduleHomMk M S.X₁ ring_comm V
    (fun W h => {
      toFun := fun m => moduleShortExact_sectionLift S hS W
        (moduleHomEval M S.X₂ ring_comm V W h F m) (hz W h m)
      map_add' := ?_
      map_smul' := ?_ }) ?_
  · intro x y
    apply moduleShortExact_sections_injective S hS W
    rw [moduleShortExact_sectionLift_spec]
    simp only [map_add, moduleShortExact_sectionLift_spec]
  · intro r m
    apply moduleShortExact_sections_injective S hS W
    rw [moduleShortExact_sectionLift_spec]
    simp only [map_smul, moduleShortExact_sectionLift_spec, RingHom.id_apply]
  · intro W Z h k m
    apply moduleShortExact_sections_injective S hS Z
    change S.f.val.app (op Z) (S.X₁.val.map (homOfLE k).op
      (moduleShortExact_sectionLift S hS W _ (hz W h m))) =
        S.f.val.app (op Z) (moduleShortExact_sectionLift S hS Z _
          (hz Z (k.trans h) (M.val.map (homOfLE k).op m)))
    rw [PresheafOfModules.naturality_apply, moduleShortExact_sectionLift_spec,
      moduleShortExact_sectionLift_spec, moduleHomEval_natural]

private theorem moduleHomKernelLift_spec
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) (V : Opens X)
    (F : (moduleHomSheaf M S.X₂ ring_comm).val.obj (op V))
    (hF : (moduleHomPost M ring_comm S.g).val.app (op V) F = 0) :
    (moduleHomPost M ring_comm S.f).val.app (op V)
      (moduleHomKernelLift M ring_comm S hS V F hF) = F := by
  apply moduleHom_ext M S.X₂ ring_comm V
  intro W h m
  rw [moduleHomPost_eval]
  dsimp only [moduleHomKernelLift]
  rw [moduleHomEval_mk]
  exact moduleShortExact_sectionLift_spec S hS W
    (moduleHomEval M S.X₂ ring_comm V W h F m)
    (congrArg (fun H => moduleHomEval M S.X₃ ring_comm V W h H m) hF)

/-- Actual internal Hom is left exact on every open. No line hypothesis or
surjectivity of an arbitrary epimorphism on sections is assumed. -/
theorem moduleHomFunctor_shortExact_left
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) :
    (S.map (moduleHomFunctor M ring_comm)).Exact ∧
      Mono (moduleHomPost M ring_comm S.f) := by
  let := hS.mono_f
  let : Mono (moduleHomPost M ring_comm S.f) := moduleHomPost_mono M ring_comm S.f
  let T := S.map (moduleHomFunctor M ring_comm)
  let : Mono T.f := moduleHomPost_mono M ring_comm S.f
  have hV (V : (Opens X)ᵒᵖ) :
      (T.map (SheafOfModules.evaluation R V)).Exact := by
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro F hF
    exact ⟨moduleHomKernelLift M ring_comm S hS V.unop F hF,
      moduleHomKernelLift_spec M ring_comm S hS V.unop F hF⟩
  have hk : IsLimit (KernelFork.ofι T.f T.zero) := by
    apply isLimitOfReflects (SheafOfModules.forget R)
    refine (KernelFork.isLimitMapConeEquiv
      (KernelFork.ofι T.f T.zero) (SheafOfModules.forget R)).symm ?_
    apply PresheafOfModules.evaluationJointlyReflectsLimits
    intro V
    refine (KernelFork.isLimitMapConeEquiv _ (PresheafOfModules.evaluation R.obj V)).symm ?_
    have : Mono (T.map (SheafOfModules.evaluation R V)).f :=
      (SheafOfModules.evaluation R V).map_mono T.f
    exact (hV V).fIsKernel
  exact ⟨(T.exact_and_mono_f_iff_f_is_kernel).mpr ⟨hk⟩ |>.1, inferInstance⟩

/-- The actual covariant internal-Hom functor preserves finite limits,
including the inverse-image pullbacks used for the bracket diagram. -/
theorem moduleHomFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (moduleHomFunctor M ring_comm) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
    (moduleHomFunctor_shortExact_left M ring_comm)

/-- Frame evaluation commutes with restriction inside the same genuine
line chart. Both the Hom section and the line frame are restricted. -/
theorem moduleHomFrameEquiv_restrict (G : SheafOfModules.{u} R) {U : Opens X}
    (e : (SheafOfModules.unit R).over U ≅ M.over U)
    (V W : Opens X) (h : W ≤ V) (k : V ≤ U)
    (F : (moduleHomSheaf M G ring_comm).val.obj (op V)) :
    G.val.map (homOfLE h).op (moduleHomFrameEquiv M G ring_comm e V k F) =
      moduleHomFrameEquiv M G ring_comm e W (h.trans k)
        ((moduleHomSheaf M G ring_comm).val.map (homOfLE h).op F) := by
  change G.val.map (homOfLE h).op
    (moduleHomEval M G ring_comm V V le_rfl F (moduleLineFrameAt M e V k 1)) = _
  rw [moduleHomEval_natural, moduleLineFrameAt_restrict]
  change moduleHomEval M G ring_comm V W h F
    (moduleLineFrameAt M e W (h.trans k) (R.obj.map (homOfLE h).op 1)) = _
  rw [map_one]
  change _ = moduleHomEval M G ring_comm W W le_rfl
    ((moduleHomSheaf M G ring_comm).val.map (homOfLE h).op F)
      (moduleLineFrameAt M e W (h.trans k) 1)
  rw [moduleHom_restrict]

private theorem moduleSheaf_toSheaf_map_epi
    {A B : SheafOfModules.{u} R} (f : A ⟶ B) [Epi f] :
    Epi ((SheafOfModules.toSheaf R).map f) := by
  let T := SheafOfModules.toSheaf R
  have hπ : Epi (T.map (Abelian.coimage.π f)) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).mp
      (sheaf_cokernel_locallySurjective (kernel.ι f))
  rw [← Abelian.coimage.fac f, Functor.map_comp]
  exact epi_comp (T.map (Abelian.coimage.π f)) (T.map (Abelian.factorThruCoimage f))

/-- A genuine locally trivial source line makes internal Hom preserve epis.
An epi supplies lifts only after shrinking; frames turn those local target
lifts into local Hom lifts. No fixed-open surjectivity is assumed. -/
theorem lineSheafHomFunctor_map_epi {ι : Type u} (U : ι → Opens X)
    (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i))
    {A B : SheafOfModules.{u} R} (f : A ⟶ B) [Epi f] :
    Epi (moduleHomPost M ring_comm f) := by
  have hloc : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map f) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).mpr (moduleSheaf_toSheaf_map_epi f)
  suffices hf : Epi ((SheafOfModules.toSheaf R).map
      (moduleHomPost M ring_comm f)) by
    let := hf
    constructor
    intro C g h hgh
    apply (SheafOfModules.toSheaf R).map_injective
    apply (cancel_epi ((SheafOfModules.toSheaf R).map
      (moduleHomPost M ring_comm f))).mp
    simpa only [← Functor.map_comp] using
      congrArg (fun t => (SheafOfModules.toSheaf R).map t) hgh
  apply (Sheaf.isLocallySurjective_iff_epi' _ _).mp
  constructor
  intro V F x hx
  have hxcover : x ∈ iSup U := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxcover
  let W := V ⊓ U i
  let FW := (moduleHomSheaf M B ring_comm).val.map
    (homOfLE (show W ≤ V from inf_le_left)).op F
  let b := moduleHomFrameEquiv M B ring_comm (triv i) W inf_le_right FW
  obtain ⟨Z, j, ⟨a, ha⟩, hxZ⟩ := hloc.imageSieve_mem b x (show x ∈ W from ⟨hx, hi⟩)
  let hZW : Z ≤ W := leOfHom j
  let hZU : Z ≤ U i := hZW.trans inf_le_right
  let ea := moduleHomFrameEquiv M A ring_comm (triv i) Z hZU
  refine ⟨Z, j ≫ homOfLE (show W ≤ V from inf_le_left), ⟨ea.symm a, ?_⟩, hxZ⟩
  change (moduleHomPost M ring_comm f).val.app (op Z) (ea.symm a) =
    (moduleHomSheaf M B ring_comm).val.map
      (j ≫ homOfLE (show W ≤ V from inf_le_left)).op F
  apply (moduleHomFrameEquiv M B ring_comm (triv i) Z hZU).injective
  change f.val.app (op Z) (ea (ea.symm a)) = _
  rw [LinearEquiv.apply_symm_apply]
  calc
    f.val.app (op Z) a = B.val.map j.op b := ha
    _ = moduleHomFrameEquiv M B ring_comm (triv i) Z hZU
        ((moduleHomSheaf M B ring_comm).val.map j.op FW) := by
      have hj : j = homOfLE hZW := Subsingleton.elim _ _
      rw [hj]
      exact moduleHomFrameEquiv_restrict M ring_comm B (triv i) W Z hZW inf_le_right FW
    _ = _ := by
      dsimp only [FW]
      rw [← PresheafOfModules.map_comp_apply]
      rfl

/-- Internal Hom from a genuine line preserves epimorphisms. -/
theorem lineSheafHomFunctor_preservesEpimorphisms {ι : Type u} (U : ι → Opens X)
    (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i)) :
    (moduleHomFunctor M ring_comm).PreservesEpimorphisms where
  preserves f _ := lineSheafHomFunctor_map_epi M ring_comm U hcover triv f

/-- Twisting an actual short exact sequence by internal Hom from a genuine
line is short exact. Exactness is proved from local charts and actual local
epi lifting, not assumed as a property of arbitrary tensoring. -/
theorem lineSheafHomFunctor_shortExact {ι : Type u} (U : ι → Opens X)
    (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i))
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) :
    (S.map (moduleHomFunctor M ring_comm)).ShortExact := by
  have hleft := moduleHomFunctor_shortExact_left M ring_comm S hS
  let := hS.epi_g
  exact ShortComplex.ShortExact.mk' hleft.1 hleft.2
    (lineSheafHomFunctor_map_epi M ring_comm U hcover triv S.g)

end Normalizer
