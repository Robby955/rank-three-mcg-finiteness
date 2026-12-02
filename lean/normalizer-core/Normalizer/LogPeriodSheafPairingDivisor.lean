import Normalizer.LogPeriodSheafPairing
import Normalizer.MarkedTwistSequence
import Normalizer.LineBidual

/-! The algebraic period pairing with the ordinary dual lattice and the
logarithmic line itself, including the canonical biduality isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "Γ₀(" T ")" => Γ(T, ⊤)

private theorem tensor_ext_pure {A B P : X.Modules} {f g : moduleTensorSheaf A B rc ⟶ P}
    (h : ∀ (V : X.Opens) (a : Γ(A,V)) (b : Γ(B,V)),
      f.val.app (op V) (moduleTensorPure A B rc (op V) a b) =
      g.val.app (op V) (moduleTensorPure A B rc (op V) a b)) : f = g := by
  apply moduleTensor_hom_ext
  ext V : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  exact h V.unop a b

private def tensorRightMap (E : X.Modules) {P Q : X.Modules} (f : P ⟶ Q) :
    moduleTensorSheaf E P rc ⟶ moduleTensorSheaf E Q rc :=
  moduleTensorLift E P rc _ (PresheafOfModulesOfCommRing.Monoidal.tensorHom
    (R := X.presheaf) (𝟙 E.val) f.val ≫ moduleTensorProjection E Q rc)

private theorem tensorRightMap_pure (E : X.Modules) {P Q : X.Modules} (f : P ⟶ Q)
    (V : X.Opens) (a : Γ(E,V)) (b : Γ(P,V)) :
    (tensorRightMap E f).val.app (op V) (moduleTensorPure E P rc (op V) a b) =
      moduleTensorPure E Q rc (op V) a (f.app V b) := by
  change (moduleTensorLift E P rc _ _).val.app _ _ = _
  rw [moduleTensorLift_pure]
  rfl

private def tensorRightIso (E : X.Modules) {P Q : X.Modules} (f : P ≅ Q) :
    moduleTensorSheaf E P rc ≅ moduleTensorSheaf E Q rc where
  hom := tensorRightMap E f.hom
  inv := tensorRightMap E f.inv
  hom_inv_id := by
    apply tensor_ext_pure
    intro V a b
    change (tensorRightMap E f.inv).val.app (op V) ((tensorRightMap E f.hom).val.app _ _) = _
    rw [tensorRightMap_pure, tensorRightMap_pure]
    congr 1
    exact (((SheafOfModules.evaluation X.ringCatSheaf (op V)).mapIso f).toLinearEquiv).left_inv b
  inv_hom_id := by
    apply tensor_ext_pure
    intro V a b
    change (tensorRightMap E f.hom).val.app (op V) ((tensorRightMap E f.inv).val.app _ _) = _
    rw [tensorRightMap_pure, tensorRightMap_pure]
    congr 1
    exact (((SheafOfModules.evaluation X.ringCatSheaf (op V)).mapIso f).toLinearEquiv).right_inv b

private theorem tensorMap_commute {A B L M : X.Modules} (c : A ⟶ B) (d : L ⟶ M) :
    schemeLogTensorMap c L ≫ tensorRightMap B d = tensorRightMap A d ≫ schemeLogTensorMap c M := by
  apply tensor_ext_pure
  intro V a l
  change (tensorRightMap B d).val.app (op V) ((schemeLogTensorMap c L).val.app _ _) =
    (schemeLogTensorMap c M).val.app (op V) ((tensorRightMap A d).val.app _ _)
  rw [schemeLogTensorMap_pure, tensorRightMap_pure, tensorRightMap_pure, schemeLogTensorMap_pure]

private def tensorFlipMap (A B : X.Modules) :
    moduleTensorSheaf A B rc ⟶ moduleTensorSheaf B A rc :=
  moduleTensorLift A B rc _ ((BraidedCategory.braiding (C := PresheafOfModulesOfCommRing.{u} X.presheaf) A.val B.val).hom ≫ moduleTensorProjection B A rc)

private theorem tensorFlipMap_pure (A B : X.Modules) (V : X.Opens) (a : Γ(A,V)) (b : Γ(B,V)) :
    (tensorFlipMap A B).val.app (op V) (moduleTensorPure A B rc (op V) a b) =
      moduleTensorPure B A rc (op V) b a := by
  change (moduleTensorLift A B rc _ _).val.app _ _ = _
  rw [moduleTensorLift_pure]
  rfl

private theorem tensorFlip_twice (A B : X.Modules) : tensorFlipMap A B ≫ tensorFlipMap B A = 𝟙 _ := by
  apply tensor_ext_pure
  intro V a b
  change (tensorFlipMap B A).val.app (op V) ((tensorFlipMap A B).val.app _ _) = _
  rw [tensorFlipMap_pure, tensorFlipMap_pure]
  rfl

private def tensorFlipIso (A B : X.Modules) : moduleTensorSheaf A B rc ≅ moduleTensorSheaf B A rc :=
  ⟨tensorFlipMap A B, tensorFlipMap B A, tensorFlip_twice A B, tensorFlip_twice B A⟩

private def bidualIso (Ω : X.Modules) (hΩ : schemeLineCharts Ω) : Ω ≅ schemeDualSheaf (schemeDualSheaf Ω) := by
  choose U mem frame using hΩ
  exact schemeLineBidualIso Ω U (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩)
    (fun x => (frame x).some)

private theorem dualLine (Ω : X.Modules) (hΩ : schemeLineCharts Ω) : schemeLineCharts (schemeDualSheaf Ω) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hΩ x
  exact ⟨U, hx, ⟨schemeDualLineFrameIso Ω e⟩⟩

/-- With the original log line Ω, a logarithmic E-differential is a
morphism Ωᵛ ⟶ E. The identification uses evaluation into the actual bidual. -/
def schemeLogDifferentialHomEquiv (Ω E : X.Modules) (hΩ : schemeLineCharts Ω) :
    Γ₀(moduleTensorSheaf E Ω rc) ≃+ (schemeDualSheaf Ω ⟶ E) :=
  (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso
    (tensorRightIso E (bidualIso Ω hΩ))).toLinearEquiv.toAddEquiv).trans
    (schemeLogTensorSectionEquiv (schemeDualSheaf Ω) E (dualLine Ω hΩ))

/-- A global section in the order Eᵛ ⊗ ω of the period-map formula
corresponds to a morphism E ⟶ ω. -/
def schemeCanonicalCovectorHomEquiv (E ω : X.Modules) (hω : schemeLineCharts ω) :
    Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc) ≃+ (E ⟶ ω) :=
  (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso
    (tensorFlipIso (schemeDualSheaf E) ω)).toLinearEquiv.toAddEquiv).trans
    (schemeLogTensorCovectorEquiv E ω hω)

/-- The tensor contraction starting from E ⊗ Ω and Eᵛ ⊗ ω in that order. -/
def schemeLogDifferentialContraction (Ω E ω : X.Modules)
    (v : Γ₀(moduleTensorSheaf E Ω rc)) (w : Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc)) :
    Γ₀(moduleTensorSheaf ω Ω rc) :=
  let covector := schemeLogTensorToHom E ω ((tensorFlipMap (schemeDualSheaf E) ω).val.app (op ⊤) w)
  (schemeLogTensorMap covector Ω).val.app (op ⊤) v

/-- On a chart where the two global differentials are given by pure local
tensors, the restriction of their contraction has coefficient φ(e). This
also applies to charts meeting the marked divisor. -/
theorem schemeLogDifferentialContraction_restrict_of_pure (Ω E ω : X.Modules)
    (v : Γ₀(moduleTensorSheaf E Ω rc)) (w : Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc))
    (V : X.Opens) (e : Γ(E,V)) (δ : Γ(Ω,V)) (φ : Γ(schemeDualSheaf E,V)) (η : Γ(ω,V))
    (hv : (moduleTensorSheaf E Ω rc).val.map (homOfLE le_top).op v = moduleTensorPure E Ω rc (op V) e δ)
    (hw : (moduleTensorSheaf (schemeDualSheaf E) ω rc).val.map (homOfLE le_top).op w =
      moduleTensorPure (schemeDualSheaf E) ω rc (op V) φ η) :
    let scalar : Γ(X,V) := moduleHomEval E (SheafOfModules.unit X.ringCatSheaf) rc V V le_rfl φ e
    (moduleTensorSheaf ω Ω rc).val.map (homOfLE le_top).op (schemeLogDifferentialContraction Ω E ω v w) =
      moduleTensorPure ω Ω rc (op V) (scalar • η) δ := by
  dsimp only
  let flip := tensorFlipMap (schemeDualSheaf E) ω
  let w' := flip.val.app (op ⊤) w
  let c := schemeLogTensorToHom E ω w'
  have hw' : (moduleTensorSheaf ω (schemeDualSheaf E) rc).val.map (homOfLE le_top).op w' =
      moduleTensorPure ω (schemeDualSheaf E) rc (op V) η φ := by
    rw [← PresheafOfModules.naturality_apply flip.val (homOfLE le_top).op w, hw]
    exact tensorFlipMap_pure _ _ _ _ _
  change (moduleTensorSheaf ω Ω rc).val.map _ ((schemeLogTensorMap c Ω).val.app _ v) = _
  rw [← PresheafOfModules.naturality_apply, hv, schemeLogTensorMap_pure]
  congr 1
  change moduleHomEval E ω rc ⊤ V le_top ((lineSheafTensorEval E ω rc).val.app (op ⊤) w') e = _
  rw [← moduleHom_restrict E ω rc ⊤ V V le_top le_rfl,
    ← PresheafOfModules.naturality_apply]
  erw [hw', lineSheafTensorEval_pure]
  change _ • ω.val.restrictₛₗ (𝟙 (op V)) η = _
  simp

/-- For the actual log line and the ordinary canonical line, contraction
is composition on the prescribed curve. Biduality commutes with the
coefficient map even for globally indecomposable sections. -/
theorem schemeLogDifferentialContraction_comp (Ω E ω : X.Modules) (hΩ : schemeLineCharts Ω)
    (hω : schemeLineCharts ω) (v : Γ₀(moduleTensorSheaf E Ω rc))
    (w : Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc)) :
    schemeLogDifferentialHomEquiv Ω ω hΩ (schemeLogDifferentialContraction Ω E ω v w) =
      schemeLogDifferentialHomEquiv Ω E hΩ v ≫ schemeCanonicalCovectorHomEquiv E ω hω w := by
  let L := schemeDualSheaf Ω
  let d := (bidualIso Ω hΩ).hom
  let w' := (tensorFlipMap (schemeDualSheaf E) ω).val.app (op ⊤) w
  let c := schemeLogTensorToHom E ω w'
  have naturality := congrArg (fun f => (SheafOfModules.Hom.val f).app (op ⊤) v) (tensorMap_commute c d)
  change schemeLogTensorSectionEquiv L ω (dualLine Ω hΩ)
    (((schemeLogTensorMap c Ω ≫ tensorRightMap ω d).val.app (op ⊤)) v) = _
  rw [naturality]
  exact schemeLogTensorPairing_comp L E ω (dualLine Ω hΩ) hω ((tensorRightMap E d).val.app (op ⊤) v) w'

/-- Specialization to Ω = ω(D) formed from the actual divisor ideal on
the curve. The two input sections and their quadratic differential all
belong to tensor sheaves on this same scheme. -/
theorem schemeMarkedLogDifferentialContraction_comp (D : X.IdealSheafData) (E ω : X.Modules)
    (hD : schemeLineCharts (schemeEffectiveDivisorIdeal D)) (hω : schemeLineCharts ω)
    (v : Γ₀(moduleTensorSheaf E (schemeDivisorTwist D ω) rc))
    (w : Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc)) :
    let Ω := schemeDivisorTwist D ω
    let hΩ := schemeDivisorTwist_lineCharts D ω hD hω
    schemeLogDifferentialHomEquiv Ω ω hΩ (schemeLogDifferentialContraction Ω E ω v w) =
      schemeLogDifferentialHomEquiv Ω E hΩ v ≫ schemeCanonicalCovectorHomEquiv E ω hω w :=
  schemeLogDifferentialContraction_comp _ E ω (schemeDivisorTwist_lineCharts D ω hD hω) hω v w

/-- Base-field bilinearity in the convention E ⊗ Ω, Eᵛ ⊗ ω of the
logarithmic period formula. -/
def schemeLogDifferentialContractionLinear {k : Type u} [Field k] (π : X ⟶ Spec (.of k))
    (Ω E ω : X.Modules) (hΩ : schemeLineCharts Ω) (hω : schemeLineCharts ω) :
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf E Ω rc)
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf (schemeDualSheaf E) ω rc)
    letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω Ω rc)
    Γ₀(moduleTensorSheaf E Ω rc) →ₗ[k]
      Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc) →ₗ[k] Γ₀(moduleTensorSheaf ω Ω rc) := by
  let L := schemeDualSheaf Ω
  let j := bidualIso Ω hΩ
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf E Ω rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf (schemeDualSheaf E) ω rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω Ω rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf E (schemeDualSheaf L) rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω (schemeDualSheaf E) rc)
  letI := schemeGlobalSectionsModuleOfMorphism π (moduleTensorSheaf ω (schemeDualSheaf L) rc)
  exact ((schemeLogTensorPairingLinear π L E ω (dualLine Ω hΩ) hω).compl₁₂
    (schemeGlobalSectionsMap π (tensorRightMap E j.hom))
    (schemeGlobalSectionsMap π (tensorFlipMap (schemeDualSheaf E) ω))).compr₂
      (schemeGlobalSectionsIso π (tensorRightIso ω j)).symm.toLinearMap

/-- The linear construction agrees on every pair of global sections with
contraction by ordinary tensor evaluation. -/
theorem schemeLogDifferentialContractionLinear_apply {k : Type u} [Field k] (π : X ⟶ Spec (.of k))
    (Ω E ω : X.Modules) (hΩ : schemeLineCharts Ω) (hω : schemeLineCharts ω)
    (v : Γ₀(moduleTensorSheaf E Ω rc)) (w : Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc)) :
    schemeLogDifferentialContractionLinear π Ω E ω hΩ hω v w = schemeLogDifferentialContraction Ω E ω v w := by
  let j := bidualIso Ω hΩ
  let L := schemeDualSheaf Ω
  let e := schemeGlobalSectionsIso π (tensorRightIso ω j)
  let c := schemeLogTensorToHom E ω ((tensorFlipMap (schemeDualSheaf E) ω).val.app (op ⊤) w)
  apply e.injective
  change e (e.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (congrArg (fun f => (SheafOfModules.Hom.val f).app (op ⊤) v) (tensorMap_commute c j.hom)).symm

/-- The sheaf isomorphism underlying the canonical covector identification
on global sections. Only the target line needs to be locally trivial. -/
def schemeCanonicalCovectorSheafIso (E ω : X.Modules) (hω : schemeLineCharts ω) :
    moduleTensorSheaf (schemeDualSheaf E) ω rc ≅ moduleHomSheaf E ω rc := by
  choose U mem frame using hω
  have cover : iSup U = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩
  have : IsIso (lineSheafTensorEval E ω rc) :=
    sheafificationLift_isIso_of_cover (lineSheafTensorEvalPresheaf E ω rc) U cover
      (fun x V h => lineSheafTensorEvalAt_bijective_of_targetFrame E ω rc (frame x).some V h)
  exact tensorFlipIso (schemeDualSheaf E) ω ≪≫ asIso (lineSheafTensorEval E ω rc)

/-- Evaluation into the bidual of the twisting line identifies tensors
with homomorphisms from its dual before taking any sections. -/
def schemeLogDifferentialSheafIso (Ω E : X.Modules) (hΩ : schemeLineCharts Ω) :
    moduleTensorSheaf E Ω rc ≅ moduleHomSheaf (schemeDualSheaf Ω) E rc := by
  choose U mem frame using dualLine Ω hΩ
  have cover : iSup U = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩
  exact tensorRightIso E (bidualIso Ω hΩ) ≪≫
    lineSheafTensorIso (schemeDualSheaf Ω) E rc U cover (fun x => (frame x).some)

/-- Taking sections of the covector isomorphism recovers the original
covector morphism. -/
theorem schemeCanonicalCovectorSheafIso_section (E ω : X.Modules) (hω : schemeLineCharts ω)
    (s : Γ₀(moduleTensorSheaf (schemeDualSheaf E) ω rc)) :
    schemeRelativeHomGlobalSectionsEquiv (𝟙 X) E ω
      ((schemeCanonicalCovectorSheafIso E ω hω).hom.val.app (op ⊤) s) =
        schemeCanonicalCovectorHomEquiv E ω hω s := rfl

/-- Taking sections of the twisting-line isomorphism recovers the
original morphism from the dual line. -/
theorem schemeLogDifferentialSheafIso_section (Ω E : X.Modules) (hΩ : schemeLineCharts Ω)
    (s : Γ₀(moduleTensorSheaf E Ω rc)) :
    schemeRelativeHomGlobalSectionsEquiv (𝟙 X) (schemeDualSheaf Ω) E
      ((schemeLogDifferentialSheafIso Ω E hΩ).hom.val.app (op ⊤) s) =
        schemeLogDifferentialHomEquiv Ω E hΩ s := rfl

end Normalizer
