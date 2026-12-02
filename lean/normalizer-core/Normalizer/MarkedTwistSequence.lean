import Normalizer.LineMorphismZero
import Normalizer.MarkedDivisorSections

/-! The twist of a line by a Cartier divisor and its canonical inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}} (D : X.IdealSheafData) (J : X.Modules)
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- For an effective Cartier divisor, this internal Hom represents the twist of J by D. -/
abbrev schemeDivisorTwist : X.Modules := moduleHomSheaf (schemeEffectiveDivisorIdeal D) J rc

/-- The canonical map sends a section v to the homomorphism a ↦ a • v on the divisor ideal. -/
def schemeDivisorTwistInclusion : J ⟶ schemeDivisorTwist D J :=
  moduleHomSectionMultiplier (schemeEffectiveDivisorIdeal D) rc (kernel.ι (closedSubschemeStructureMap D)) J

/-- Twisting a line by an invertible divisor ideal produces a line. -/
theorem schemeDivisorTwist_lineCharts (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D))
    (hJ : schemeLineCharts J) : schemeLineCharts (schemeDivisorTwist D J) :=
  schemeLineCharts_internalHom _ _ hI hJ

/-- Evaluation identifies the tensor twist J ⊗ O(D) with the internal-Hom twist. -/
def schemeDivisorTwistTensorIso (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D)) :
    moduleTensorSheaf J (schemeEffectiveDivisorLine D) rc ≅ schemeDivisorTwist D J := by
  choose U hx e using hI
  exact lineSheafTensorIso (schemeEffectiveDivisorIdeal D) J rc U
    (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩) (fun x => (e x).some)

/-- Tensoring a section of J with the canonical divisor section gives the twist inclusion. -/
theorem schemeDivisorTwistTensorIso_section (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D))
    (V : X.Opens) (v : Γ(J,V)) :
    (schemeDivisorTwistTensorIso D J hI).hom.val.app (op V)
      (moduleTensorPure J (schemeEffectiveDivisorLine D) rc (op V) v
        ((schemeEffectiveDivisorLine D).val.map (homOfLE le_top).op (schemeEffectiveDivisorSection D))) =
      (schemeDivisorTwistInclusion D J).app V v := by
  let I := schemeEffectiveDivisorIdeal D
  let f := kernel.ι (closedSubschemeStructureMap D)
  have h : (schemeEffectiveDivisorLine D).val.map (homOfLE le_top).op (schemeEffectiveDivisorSection D) =
      moduleHomDualSectionOfMap I rc f V := by
    apply moduleHom_ext I (O) rc V
    intro W k w
    rfl
  rw [h]
  exact moduleHomSectionMultiplier_tensor I rc f J V v

/-- The image of the divisor ideal module in functions recovers the given ideal on each affine open. -/
theorem schemeEffectiveDivisorIdeal_image (V : X.affineOpens) :
    schemeSectionImageIdeal (kernel.ι (closedSubschemeStructureMap D)) V.1 = D.ideal V := by
  let q := closedSubschemeStructureMap D
  have hm : Mono (ShortComplex.kernelSequence q).f := inferInstanceAs (Mono (kernel.ι q))
  have he := (ShortComplex.kernelSequence_exact q).map_of_mono_of_preservesKernel
    (SheafOfModules.evaluation X.ringCatSheaf (op V.1)) hm inferInstance
  ext r
  rw [mem_schemeSectionImageIdeal, ← closedSubschemeStructureMap_affine_eq_zero_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact congrArg (fun f : schemeEffectiveDivisorIdeal D ⟶ closedSubschemeStructureSheaf D => f.app V.1 a)
      (kernel.condition q)
  · exact (ShortComplex.moduleCat_exact_iff _).mp he r

/-- In compatible line frames the twist inclusion is multiplication by the local divisor equation. -/
theorem schemeDivisorTwistInclusion_coefficient {U : X.Opens}
    (i : (O).over U ≅ (schemeEffectiveDivisorIdeal D).over U) (j : (O).over U ≅ J.over U)
    (V : X.Opens) (h : V ≤ U) :
    schemeLineMorphismCoefficient (schemeDivisorTwistInclusion D J) j
      (j ≪≫ (schemeModuleHomFrameIso _ J rc i).symm) V h =
      schemeSectionImageEquation (kernel.ι (closedSubschemeStructureMap D)) i V h := by
  let f := moduleLineFrameAt J j V h
  let a := moduleLineFrameAt (schemeEffectiveDivisorIdeal D) i V h 1
  change f.symm (moduleHomEval _ J rc V V le_rfl
      ((schemeDivisorTwistInclusion D J).val.app (op V) (f 1)) a) = _
  let g : X.ringCatSheaf.obj.obj (op V) := schemeSectionImageEquation (kernel.ι (closedSubschemeStructureMap D)) i V h
  let w : J.val.obj (op V) := J.val.map (homOfLE (le_refl V)).op (f 1)
  have hw : w = f 1 := by
    change J.val.map (𝟙 (op V)) (f 1) = _
    simp
  change f.symm (g • w) = g
  rw [hw, f.symm.map_smul, LinearEquiv.symm_apply_apply]
  exact mul_one _

/-- The scheme-theoretic zero ideal of the canonical twist inclusion is the original
Cartier divisor, including its multiplicities. -/
theorem schemeDivisorTwistInclusion_zeroIdeal [IsNoetherian X]
    (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D)) (hJ : schemeLineCharts J) :
    schemeLineMorphismZeroIdeal (schemeDivisorTwistInclusion D J) hJ (schemeDivisorTwist_lineCharts D J hI hJ) = D := by
  let Z := schemeLineMorphismZeroIdeal (schemeDivisorTwistInclusion D J) hJ (schemeDivisorTwist_lineCharts D J hI hJ)
  have localEq (x : X) : ∃ V : X.affineOpens, x ∈ V.1 ∧ Z.ideal V = D.ideal V := by
    obtain ⟨U,hu,⟨i⟩⟩ := hI x
    obtain ⟨W,hw,⟨j⟩⟩ := hJ x
    obtain ⟨V,ha,hx,h⟩ := exists_isAffineOpen_mem_and_subset (X := X) (show x ∈ U ⊓ W from ⟨hu,hw⟩)
    let i' := schemeLineChartRestrict (h.trans inf_le_left) i
    let j' := schemeLineChartRestrict (h.trans inf_le_right) j
    refine ⟨⟨V,ha⟩,hx,?_⟩
    rw [show Z.ideal ⟨V,ha⟩ = _ from schemeLineMorphismZeroIdeal_ideal_eq_span
      (schemeDivisorTwistInclusion D J) hJ (schemeDivisorTwist_lineCharts D J hI hJ) ⟨V,ha⟩ j'
      (j' ≪≫ (schemeModuleHomFrameIso _ J rc i').symm),
      schemeDivisorTwistInclusion_coefficient, ← schemeSectionImageIdeal_eq_span,
      schemeEffectiveDivisorIdeal_image]
  choose V hx eqn using localEq
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩) eqn

/-- On an integral scheme an invertible ideal remains invertible after taking any power.
The affine equation for the powered ideal is the corresponding power of the local generator. -/
theorem schemeEffectiveDivisorIdeal_pow_lineCharts [IsIntegral X]
    (hI : schemeLineCharts (schemeEffectiveDivisorIdeal D)) (n : ℕ) :
    schemeLineCharts (schemeEffectiveDivisorIdeal (D ^ n)) := by
  intro x
  obtain ⟨U,hu,⟨i⟩⟩ := hI x
  obtain ⟨V,ha,hx,h⟩ := exists_isAffineOpen_mem_and_subset (X := X) hu
  let W : X.affineOpens := ⟨V,ha⟩
  have : Nonempty V := ⟨⟨x,hx⟩⟩
  let f := kernel.ι (closedSubschemeStructureMap D)
  let g := schemeSectionImageEquation f i V h
  have inj : Function.Injective (f.val.app (op V)) :=
    (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation X.ringCatSheaf (op V)).map f)).mp inferInstance
  have hg : g ≠ 0 := by
    intro hz
    have hframe : moduleLineFrameAt (schemeEffectiveDivisorIdeal D) i V h 1 = 0 :=
      inj (hz.trans (map_zero (f.val.app (op V)).hom).symm)
    exact (one_ne_zero (α := Γ(X,V))) ((moduleLineFrameAt (schemeEffectiveDivisorIdeal D) i V h).map_eq_zero_iff.mp hframe)
  have hs : D.ideal W = Ideal.span {g} :=
    (schemeEffectiveDivisorIdeal_image D W).symm.trans (schemeSectionImageIdeal_eq_span f i V h)
  apply schemeDivisorIdealHasFrameAt_of_affineEquation (D ^ n) x W hx (g ^ n) (pow_ne_zero n hg)
  change D.ideal W ^ n = Ideal.span {g ^ n}
  rw [hs,Ideal.span_singleton_pow]

end Normalizer
