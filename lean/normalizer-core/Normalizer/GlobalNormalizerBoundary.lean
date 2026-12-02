import Normalizer.NormalizerGeneric
import Normalizer.GeometricNormalizerObstruction
import Normalizer.TrivialBundle
import Normalizer.NormalizerKernel

/-! The corrected bracket of local normalizer lifts descends to the normalizer itself. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {X : Scheme.{u}} (E : X.Modules) (I : E.Submodule)
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m s : E.val.obj V),
    E.val.map f (action V m s) = action W (E.val.map f m) (E.val.map f s))
  (lin : ∀ V (r : X.ringCatSheaf.obj.obj V) (m s : E.val.obj V), action V (r • m) s = r • action V m s)
  (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V → action V m x = 0)
  (jacobi : ∀ V (a b m : E.val.obj V), action V m (action V b a) =
    action V (action V m b) a - action V (action V m a) b)
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  {ι : Type u} (U : ι → X.Opens) (hcover : iSup U = ⊤)
  (triv : ∀ i, (SheafOfModules.unit X.ringCatSheaf).over (U i) ≅ I.toSheafOfModules.over (U i))
local notation "N" => SheafOfModules.Submodule.toSheafOfModules (normalizerSubsheaf E I action action_res)
local notation "K" => normalizerQuotientSheaf E I action action_res habelian
local notation "π" => cokernel.π (normalizerLineInclusion E I action action_res habelian)
local notation "χ" => quotientCharacterOfTrivializations E I action action_res
  (fun V a b => @mul_comm (X.presheaf.obj V) _ a b) lin habelian U hcover triv
local notation "nb" => normalizerSectionBracket E I action action_res jacobi
local notation "br" => normalizerQuotientBracket E I action action_res habelian jacobi skew

/-- The frame character acts on every line section over an arbitrary open. -/
theorem normalizerLineCharacter_action_on_open (V : X.Opens)
    (a : (N).val.obj (op V)) (m : I.obj (op V)) :
    action (op V) m a.val = (π ≫ χ).val.app (op V) a • (m : E.val.obj (op V)) := by
  let S : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨E.val.presheaf, E.isSheaf⟩
  apply S.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hcover, inf_top_eq])
  intro i
  let W := V ⊓ U i
  let f : op V ⟶ op W := (homOfLE inf_le_left).op
  change E.val.map f (action (op V) m a.val) = E.val.map f (_ • _)
  rw [action_res, E.val.map_smul]
  have hc := PresheafOfModules.naturality_apply (π ≫ χ).val f a
  exact (quotientCharacterOfTrivializations_action E I action action_res (fun V a b => @mul_comm (X.presheaf.obj V) _ a b) lin habelian
    U hcover triv i W inf_le_right ((N).val.map f a) (I.toSheafOfModules.val.map f m)).trans
      (congrArg (fun r : X.ringCatSheaf.obj.obj (op W) => r • E.val.map f m.val) hc)

set_option maxHeartbeats 800000 in
include skew in
/-- If the ambient bundle has no nonzero global section, every pair of global
normalizer quotient sections obeys the bracket identity for the actual character. -/
theorem normalizerQuotient_global_boundary_of_vanishing [Subsingleton Γ(E, ⊤)]
    (x y : Γ(K, ⊤)) :
    br ⊤ x y = schemeGlobalCharacter K χ x • y - schemeGlobalCharacter K χ y • x := by
  let coeff := π ≫ χ
  let cval (V : X.Opens) (a : (N).val.obj (op V)) : X.ringCatSheaf.obj.obj (op V) := coeff.val.app (op V) a
  let corrected (V : X.Opens) (a b : (N).val.obj (op V)) : (N).val.obj (op V) :=
    nb (op V) a b - cval V a • b + cval V b • a
  have hres (W Z : X.Opens) (h : Z ≤ W) (a b : (N).val.obj (op W)) :
      (N).val.map (homOfLE h).op (corrected W a b) =
        corrected Z ((N).val.map (homOfLE h).op a) ((N).val.map (homOfLE h).op b) := by
    let f := (homOfLE h).op
    dsimp only [corrected]
    rw [map_add, map_sub, (N).val.map_smul, (N).val.map_smul, normalizerSectionBracket_restrict]
    have hc (s : (N).val.obj (op W)) : X.ringCatSheaf.obj.map f (cval W s) =
        cval Z ((N).val.map f s) := (PresheafOfModules.naturality_apply coeff.val f s).symm
    rw [hc a, hc b]
  have hind (W : X.Opens) (a b c d : (N).val.obj (op W))
      (ha : (π).val.app (op W) a = (π).val.app (op W) c)
      (hb : (π).val.app (op W) b = (π).val.app (op W) d) : corrected W a b = corrected W c d := by
    have hm := (normalizerQuotient_eq_iff E I action action_res habelian (op W) a c).mp ha
    have hn := (normalizerQuotient_eq_iff E I action action_res habelian (op W) b d).mp hb
    have h₁ := normalizerLineCharacter_action_on_open E I action action_res lin habelian U hcover triv
      W b ⟨a.val - c.val, hm⟩
    have h₂ := normalizerLineCharacter_action_on_open E I action action_res lin habelian U hcover triv
      W c ⟨b.val - d.val, hn⟩
    change action (op W) (a.val - c.val) b.val = cval W b • (a.val - c.val) at h₁
    change action (op W) (b.val - d.val) c.val = cval W c • (b.val - d.val) at h₂
    rw [skew, map_sub, smul_sub] at h₁
    rw [skew, map_sub, skew (op W) b.val c.val, skew (op W) d.val c.val, smul_sub] at h₂
    have hca := congrArg ((χ).val.app (op W)) ha
    have hcb := congrArg ((χ).val.app (op W)) hb
    change cval W a = cval W c at hca
    change cval W b = cval W d at hcb
    apply Subtype.ext
    change action (op W) b.val a.val - cval W a • b.val + cval W b • a.val =
      action (op W) d.val c.val - cval W c • d.val + cval W d • c.val
    rw [hca, ← hcb]
    linear_combination (norm := abel) -h₁ + h₂
  obtain ⟨z, hz⟩ := exists_section_on_pair_lifts π (sheaf_cokernel_locallySurjective _) N ⊤ x y
    corrected hres hind
  have hzero : z = 0 := Subtype.ext (@Subsingleton.elim Γ(E, ⊤) _ z.val 0)
  apply sheaf_eq_of_local_lifts π (sheaf_cokernel_locallySurjective _) K ⊤ x y x _ _
  intro W h a b _ ha hb _
  let f := (homOfLE h).op
  have hcorr := hz W h a b ha hb
  rw [hzero, map_zero] at hcorr
  have hp := congrArg ((π).val.app (op W)) hcorr.symm
  change (π).val.app (op W) (nb (op W) a b - _ • b + _ • a) = (π).val.app (op W) 0 at hp
  rw [map_add, map_sub, map_smul, map_smul, map_zero] at hp
  let charAt (V : X.Opens) (z : (K).val.obj (op V)) : X.ringCatSheaf.obj.obj (op V) :=
    (χ).val.app (op V) z
  have hχ (z : (K).val.obj (op ⊤)) : X.ringCatSheaf.obj.map f (charAt ⊤ z) =
      charAt W ((K).val.map f z) := (PresheafOfModules.naturality_apply (χ).val f z).symm
  let xx : (K).val.obj (op ⊤) := x
  let yy : (K).val.obj (op ⊤) := y
  change (K).val.map f (br ⊤ x y) = (K).val.map f (charAt ⊤ xx • yy - charAt ⊤ yy • xx)
  rw [normalizerQuotientBracket_restrict, map_sub, (K).val.map_smul, (K).val.map_smul]
  change br W _ _ = _ • _ - _ • _
  dsimp only [xx, yy]
  change (π).val.app (op W) a = (K).val.map (homOfLE h).op x at ha
  change (π).val.app (op W) b = (K).val.map (homOfLE h).op y at hb
  rw [hχ x, hχ y]
  dsimp only [f]
  rw [← ha, ← hb, normalizerQuotientBracket_projection]
  change (π).val.app (op W) (nb (op W) a b) =
    cval W a • (π).val.app (op W) b - cval W b • (π).val.app (op W) a
  linear_combination (norm := abel) hp

variable [IsIntegral X] [CharZero X.functionField]
  (e : E.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] SlThree X.functionField)
  (he : ∀ (V : X.Opens) (hx : genericPoint X ∈ V) (m s : Γ(E, V)),
    e (E.presheaf.germ V (genericPoint X) hx (action (op V) m s)) =
      ⁅e (E.presheaf.germ V (genericPoint X) hx s), e (E.presheaf.germ V (genericPoint X) hx m)⁆)

include lin jacobi U hcover triv e he in
/-- Any constant subbundle of the actual bracket kernel has rank at most two
when the ambient bundle has no global sections and has generic Lie algebra sl₃. -/
theorem bracketKernel_trivial_rank_lt_three [Subsingleton Γ(E, ⊤)]
    {J : Type u} [Fintype J] (m : schemeTrivialBundle X J ⟶ ambientQuotientSheaf E I)
    [Mono m] (rc : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
    (hz : m ≫ ambientQuotientBracketMap E I action action_res skew rc habelian = 0) :
    Fintype.card J < 3 := by
  let β := ambientQuotientBracketMap E I action action_res skew rc habelian
  let t := normalizerQuotientKernelIso E I action action_res skew rc habelian
  let l := kernel.lift β m hz
  have : Mono l := mono_of_mono_fac (kernel.lift_ι β m hz)
  let f := (schemeTrivialBundleIsoFree X J).inv ≫ l ≫ t.inv
  have : Mono f := by dsimp only [f]; infer_instance
  obtain ⟨W, hd, hl⟩ := normalizerQuotient_generic_boundaryLaw E I action action_res habelian
    jacobi skew U hcover triv J f (fun i j =>
      normalizerQuotient_global_boundary_of_vanishing E I action action_res lin habelian jacobi
        skew U hcover triv _ _)
  rw [← hd]
  exact actualNormalizer_generic_boundary_finrank E I action action_res lin habelian jacobi skew
    U hcover triv e he W hl

end Normalizer
