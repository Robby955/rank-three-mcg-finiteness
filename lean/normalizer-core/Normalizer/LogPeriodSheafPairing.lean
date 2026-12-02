import Normalizer.LineSheafTensorExact
import Normalizer.RelativeHodgeSection

/-! Contraction of logarithmic differentials with canonical covectors on a
fixed curve. Tensor products are sheafified. Both factors use the ordinary
algebraic dual of the indicated sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct
universe u

section TargetFrame
variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
  (E P : SheafOfModules.{u} R) (rc : ∀ V (a b : R.obj.obj V), a * b = b * a)
local notation "𝒪" => SheafOfModules.unit R
local notation "Eᵛ" => moduleHomSheaf E 𝒪 rc

private def targetFrameDual {U : Opens X} (e : (𝒪).over U ≅ P.over U)
    (V : Opens X) (h : V ≤ U) (f : (moduleHomSheaf E P rc).val.obj (op V)) :
    Eᵛ.val.obj (op V) :=
  moduleHomMk E 𝒪 rc V (fun W k =>
    (moduleLineFrameAt P e W (k.trans h)).symm.toLinearMap.comp (moduleHomEval E P rc V W k f))
    (by
      intro W Z k j m
      change R.obj.map _ ((moduleLineFrameAt P e W _).symm _) = _
      rw [moduleLineFrameAt_symm_restrict, moduleHomEval_natural]
      rfl)

private theorem tensor_from_targetFrame {U : Opens X} (e : (𝒪).over U ≅ P.over U)
    (V : Opens X) (h : V ≤ U)
    (z : (moduleTensorPresheaf P Eᵛ rc).obj (op V)) :
    letI := moduleSectionCommRing rc (op V)
    ∃ φ : Eᵛ.val.obj (op V), z = moduleLineFrameAt P e V h 1 ⊗ₜ[R.obj.obj (op V)] φ := by
  let := moduleSectionCommRing rc (op V)
  let a := moduleLineFrameAt P e V h
  change ∃ φ, (z : P.val.obj (op V) ⊗[R.obj.obj (op V)] Eᵛ.val.obj (op V)) = a 1 ⊗ₜ[R.obj.obj (op V)] φ
  change P.val.obj (op V) ⊗[R.obj.obj (op V)] Eᵛ.val.obj (op V) at z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
  | tmul p q =>
    refine ⟨a.symm p • q, ?_⟩
    have hp : a.symm p • a 1 = p := by rw [← map_smul]; simp
    rw [← TensorProduct.smul_tmul (R := R.obj.obj (op V)) (a.symm p) (a 1) q, hp]
  | add x y hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨f + g, (TensorProduct.tmul_add _ _ _).symm⟩

/-- When the target is a line, tensoring the ordinary dual of any source
with that target gives the internal Hom. This applies on every subopen
of a target chart and does not require a global frame of the coefficient. -/
theorem lineSheafTensorEvalAt_bijective_of_targetFrame {U : Opens X} (e : (𝒪).over U ≅ P.over U)
    (V : Opens X) (h : V ≤ U) : Function.Bijective (lineSheafTensorEvalAt E P rc V) := by
  let := moduleSectionCommRing rc (op V)
  let a := moduleLineFrameAt P e V h
  have formula (φ : Eᵛ.val.obj (op V)) (W : Opens X) (j : W ≤ V) (m : E.val.obj (op W)) :
      moduleHomEval E P rc V W j (lineSheafTensorEvalAt E P rc V (a 1 ⊗ₜ[R.obj.obj (op V)] φ)) m =
        moduleLineFrameAt P e W (j.trans h) (moduleHomEval E 𝒪 rc V W j φ m) := by
    rw [lineSheafTensorEvalAt_tmul]
    change _ • P.val.map (homOfLE j).op (moduleLineFrameAt P e V h 1) = _
    rw [moduleLineFrameAt_restrict, map_one]
    let r : R.obj.obj (op W) := moduleHomEval E 𝒪 rc V W j φ m
    change r • (moduleLineFrameAt P e W _) 1 = (moduleLineFrameAt P e W _) r
    rw [← map_smul]
    simp
  constructor
  · intro x y hxy
    obtain ⟨φ, rfl⟩ := tensor_from_targetFrame E P rc e V h x
    obtain ⟨ψ, rfl⟩ := tensor_from_targetFrame E P rc e V h y
    have heq : φ = ψ := by
      apply moduleHom_ext E 𝒪 rc V
      intro W j m
      apply (moduleLineFrameAt P e W (j.trans h)).injective
      rw [← formula, ← formula, hxy]
    rw [heq]
  · intro f
    refine ⟨a 1 ⊗ₜ[R.obj.obj (op V)] targetFrameDual E P rc e V h f, ?_⟩
    apply moduleHom_ext E P rc V
    intro W j m
    rw [formula]
    exact (moduleLineFrameAt P e W _).apply_symm_apply _

end TargetFrame

section Curve
variable {X : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "Γ₀(" T ")" => Γ(T, ⊤)

/-- The sheaf tensor of a coefficient map with the identity of the twisting
factor, obtained by sheafifying the sectionwise tensor product of the maps. -/
def schemeLogTensorMap {E P : X.Modules} (c : E ⟶ P) (D : X.Modules) :
    moduleTensorSheaf E D rc ⟶ moduleTensorSheaf P D rc :=
  moduleTensorLift E D rc _ (PresheafOfModulesOfCommRing.Monoidal.tensorHom
    (R := X.presheaf) c.val (𝟙 D.val) ≫ moduleTensorProjection P D rc)

/-- Tensoring the coefficient map preserves the twisting factor on every open. -/
theorem schemeLogTensorMap_pure {E P : X.Modules} (c : E ⟶ P) (D : X.Modules)
    (V : X.Opens) (e : Γ(E,V)) (d : Γ(D,V)) :
    (schemeLogTensorMap c D).val.app (op V) (moduleTensorPure E D rc (op V) e d) =
      moduleTensorPure P D rc (op V) (c.app V e) d := by
  change (moduleTensorLift E D rc _ _).val.app _ _ = _
  rw [moduleTensorLift_pure]
  rfl

private theorem tensorMap_evaluation (L : X.Modules) {E P : X.Modules} (c : E ⟶ P) :
    schemeLogTensorMap c (schemeDualSheaf L) ≫ lineSheafTensorEval L P rc =
      lineSheafTensorEval L E rc ≫ moduleHomPost L rc c := by
  apply moduleTensor_hom_ext
  ext V : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro e d
  change (lineSheafTensorEval L P rc).val.app V
    ((schemeLogTensorMap c (schemeDualSheaf L)).val.app V (moduleTensorPure E _ rc V e d)) =
    (moduleHomPost L rc c).val.app V ((lineSheafTensorEval L E rc).val.app V
      (moduleTensorPure E _ rc V e d))
  rw [schemeLogTensorMap_pure]
  apply moduleHom_ext L P rc V.unop
  intro W h m
  rw [moduleHomPost_eval]
  erw [lineSheafTensorEval_pure L P rc V.unop W h (c.app V.unop e) d m,
    lineSheafTensorEval_pure L E rc V.unop W h e d m, map_smul]
  congr 1
  exact (PresheafOfModules.naturality_apply c.val (homOfLE h).op e).symm

/-- The map on global sections of a twisted coefficient with values in
sheaf morphisms. Here L is the inverse logarithmic canonical line. -/
def schemeLogTensorToHom (L E : X.Modules) :
    Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc) →+ (L ⟶ E) :=
  (schemeRelativeHomGlobalSectionsEquiv (𝟙 X) L E).toAddMonoidHom.comp
    ((lineSheafTensorEval L E rc).val.app (op ⊤)).hom.toAddMonoidHom

private def tensorHomEquivOfIso (L E : X.Modules) [IsIso (lineSheafTensorEval L E rc)] :
    Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc) ≃+ (L ⟶ E) :=
  (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso
    (asIso (lineSheafTensorEval L E rc))).toLinearEquiv.toAddEquiv).trans
    (schemeRelativeHomGlobalSectionsEquiv (𝟙 X) L E)

/-- Global logarithmic differentials as maps from the inverse log line.
The forward map is tensor evaluation, independent of a chosen chart. -/
def schemeLogTensorSectionEquiv (L E : X.Modules) (line : schemeLineCharts L) :
    Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc) ≃+ (L ⟶ E) := by
  choose U mem frame using line
  have cover : iSup U = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩
  have := lineSheafTensorEval_isIso L E rc U cover (fun x => (frame x).some)
  exact tensorHomEquivOfIso L E

/-- Global canonical covectors as sheaf maps from the coefficient into the
ordinary canonical line, using the actual dual of the Deligne lattice. -/
def schemeLogTensorCovectorEquiv (E ω : X.Modules) (line : schemeLineCharts ω) :
    Γ₀(moduleTensorSheaf ω (schemeDualSheaf E) rc) ≃+ (E ⟶ ω) := by
  choose U mem frame using line
  have cover : iSup U = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩
  have iso : IsIso (lineSheafTensorEval E ω rc) :=
    sheafificationLift_isIso_of_cover (lineSheafTensorEvalPresheaf E ω rc) U cover
      (fun x V h => lineSheafTensorEvalAt_bijective_of_targetFrame E ω rc (frame x).some V h)
  exact tensorHomEquivOfIso E ω

/-- Contraction on global sections. The covector first evaluates the
coefficient, and its tensor with the identity acts on the logarithmic twist. -/
def schemeLogTensorPairing (L E ω : X.Modules)
    (v : Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc))
    (w : Γ₀(moduleTensorSheaf ω (schemeDualSheaf E) rc)) :
    Γ₀(moduleTensorSheaf ω (schemeDualSheaf L) rc) :=
  (schemeLogTensorMap (schemeLogTensorToHom E ω w) (schemeDualSheaf L)).val.app (op ⊤) v

/-- Contraction of arbitrary global twisted sections corresponds to
composition of the two actual sheaf morphisms. -/
theorem schemeLogTensorPairing_comp (L E ω : X.Modules) (hl : schemeLineCharts L)
    (hω : schemeLineCharts ω) (v : Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc))
    (w : Γ₀(moduleTensorSheaf ω (schemeDualSheaf E) rc)) :
    schemeLogTensorSectionEquiv L ω hl (schemeLogTensorPairing L E ω v w) =
      schemeLogTensorSectionEquiv L E hl v ≫ schemeLogTensorCovectorEquiv E ω hω w := by
  let c := schemeLogTensorToHom E ω w
  have h := congrArg (fun f => (SheafOfModules.Hom.val f).app (op ⊤) v)
    (tensorMap_evaluation L c)
  ext V a
  change moduleHomEval L ω rc ⊤ V le_top
    (((schemeLogTensorMap c (schemeDualSheaf L) ≫ lineSheafTensorEval L ω rc).val.app (op ⊤)) v) a =
    c.val.app (op V) (moduleHomEval L E rc ⊤ V le_top
      ((lineSheafTensorEval L E rc).val.app (op ⊤) v) a)
  rw [h]
  exact moduleHomPost_eval L rc c ⊤ V le_top _ a

/-- On decomposable sections the contraction is ordinary dual evaluation:
the scalar obtained from the coefficient multiplies the canonical form. -/
theorem schemeLogTensorPairing_pure (L E ω : X.Modules) (e : Γ(E,⊤)) (η : Γ(ω,⊤))
    (d : Γ(schemeDualSheaf L,⊤)) (φ : Γ(schemeDualSheaf E,⊤)) :
    let scalar : Γ(X,⊤) := moduleHomEval E (SheafOfModules.unit X.ringCatSheaf) rc ⊤ ⊤ le_rfl φ e
    schemeLogTensorPairing L E ω (moduleTensorPure E _ rc (op ⊤) e d)
      (moduleTensorPure ω _ rc (op ⊤) η φ) =
    moduleTensorPure ω _ rc (op ⊤) (scalar • η) d := by
  dsimp only
  unfold schemeLogTensorPairing
  rw [schemeLogTensorMap_pure]
  congr 1
  change moduleHomEval E ω rc ⊤ ⊤ le_top
    ((lineSheafTensorEval E ω rc).val.app (op ⊤) (moduleTensorPure ω _ rc (op ⊤) η φ)) e = _
  erw [lineSheafTensorEval_pure]
  change _ • ω.val.restrictₛₗ (𝟙 (op ⊤)) η = _
  simp

private theorem tensorToHom_smul_apply {k : Type u} [Field k] (π : X ⟶ Spec (.of k))
    (L E : X.Modules) (r : k) (v : Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc))
    (V : X.Opens) (m : Γ(L,V)) :
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf E (schemeDualSheaf L) rc)
    (schemeLogTensorToHom L E (r • v)).app V m =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (schemeConstantMap π r) •
        (schemeLogTensorToHom L E v).app V m := by
  change moduleHomEval L E rc ⊤ V le_top
    ((lineSheafTensorEval L E rc).val.app (op ⊤) (schemeConstantMap π r • v)) m = _
  rw [map_smul, moduleHomEval_smul]
  rfl

/-- The contraction is bilinear for the actual base-field structures on
global sections of all three tensor sheaves. -/
def schemeLogTensorPairingLinear {k : Type u} [Field k] (π : X ⟶ Spec (.of k))
    (L E ω : X.Modules) (hL : schemeLineCharts L) (hω : schemeLineCharts ω) :
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf E (schemeDualSheaf L) rc)
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω (schemeDualSheaf E) rc)
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω (schemeDualSheaf L) rc)
    Γ₀(moduleTensorSheaf E (schemeDualSheaf L) rc) →ₗ[k]
      Γ₀(moduleTensorSheaf ω (schemeDualSheaf E) rc) →ₗ[k] Γ₀(moduleTensorSheaf ω (schemeDualSheaf L) rc) := by
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf E (schemeDualSheaf L) rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω (schemeDualSheaf E) rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω (schemeDualSheaf L) rc)
  apply LinearMap.mk₂ k (schemeLogTensorPairing L E ω)
  · intro x y w
    apply map_add
  · intro r v w
    exact (schemeGlobalSectionsMap π (schemeLogTensorMap (schemeLogTensorToHom E ω w)
      (schemeDualSheaf L))).map_smul r v
  · intro v x y
    apply (schemeLogTensorSectionEquiv L ω hL).injective
    simp only [map_add, schemeLogTensorPairing_comp L E ω hL hω, Preadditive.comp_add]
  · intro r v w
    apply (schemeLogTensorSectionEquiv L ω hL).injective
    rw [schemeLogTensorPairing_comp L E ω hL hω]
    ext V a
    change (schemeLogTensorToHom E ω (r • w)).app V ((schemeLogTensorToHom L E v).app V a) =
      (schemeLogTensorToHom L ω (r • schemeLogTensorPairing L E ω v w)).app V a
    rw [tensorToHom_smul_apply π, tensorToHom_smul_apply π]
    congr 1
    exact (congrArg (fun f : L ⟶ ω => f.app V a)
      (schemeLogTensorPairing_comp L E ω hL hω v w)).symm

end Curve
end Normalizer
