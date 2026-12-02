import Normalizer.ProjectedSectionKernel
import Normalizer.BracketDegreeApplications
import Normalizer.GlobalNormalizerBoundary

/-! The constant directions killed by the rank-three bracket in the degree-two branch. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
attribute [local instance] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}}

/-- Evaluation at a local generator of the source line identifies the whole
restricted internal-Hom sheaf with its target. -/
def schemeModuleHomFrameIso (M Q : X.Modules)
    (rc : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
    {U : X.Opens} (e : (SheafOfModules.unit X.ringCatSheaf).over U ≅ M.over U) :
    (moduleHomSheaf M Q rc).over U ≅ Q.over U := by
  apply (SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U)).preimageIso
  refine PresheafOfModules.isoMk (fun V => (moduleHomFrameEquiv M Q rc e
    V.unop.left (leOfHom V.unop.hom)).toModuleIso) ?_
  intro A B f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let V := A.unop.left
  let W := B.unop.left
  let h : W ≤ V := leOfHom f.unop.left
  let l : V ≤ U := leOfHom A.unop.hom
  have hn := moduleHomEval_natural M Q rc V V W le_rfl h z (moduleLineFrameAt M e V l 1)
  rw [moduleLineFrameAt_restrict M e W V h l] at hn
  simp only [map_one] at hn
  change moduleHomEval M Q rc W W le_rfl ((moduleHomSheaf M Q rc).val.map (homOfLE h).op z)
    (moduleLineFrameAt M e W (h.trans l) 1) = _
  rw [moduleHom_restrict]
  exact hn.symm

variable {k : Type u} [Field k] [IsIntegral X] (p : X ⟶ Spec (.of k))
  [IsAlgClosed k] [IsProper p] [Smooth p]
  (E : X.Modules) (I : E.Submodule)
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m x : E.val.obj V),
    E.val.map f (action V m x) = action W (E.val.map f m) (E.val.map f x))
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (rc : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V → action V m x = 0)
  {κ : Type u} [Fintype κ] (six : κ ≃ Fin 6)
  (j : schemeTrivialBundle X κ ⟶ ambientQuotientSheaf E I) [Mono j]
  {α : Type u} [Finite α] (U : α → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (hcover : iSup U = ⊤)
  (triv : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ I.toSheafOfModules.over (U a))
  (hQ : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (cokernel j).over V))
  (hdim : topologicalKrullDim X ≤ 1) (hgon : schemeNoSmallPoleFunction p)
local notation "M" => I.toSheafOfModules
local notation "L" => schemeDualSheaf M
local notation "β" => ambientQuotientBracketMap E I action action_res skew rc habelian
local notation "H" => moduleHomSheaf M (cokernel j) rc
local notation "T₅" => schemeTrivialBundle X (ULift (Fin 5))
local notation "T₄" => schemeTrivialBundle X (ULift (Fin 4))

include six U hcover triv hQ hdim hgon in
/-- The projected bracket kills five split constant directions. When the dual line has
no section, the full bracket kills all five. Otherwise it kills a split four-dimensional
subbundle of those five. The two degrees concern the actual dual and projected target. -/
theorem degreeTwoBracket_constant_kernel [Subsingleton Γ(E, ⊤)]
    (hdegL : schemeCohomologicalLineDegree p L = 2)
    (hdegH : schemeCohomologicalLineDegree p H ≤ 2) :
    ∃ (j₀ : T₅ ⟶ schemeTrivialBundle X κ) (r : schemeTrivialBundle X κ ⟶ T₅),
      j₀ ≫ r = 𝟙 _ ∧ ((j₀ ≫ j) ≫ β) ≫ moduleHomPost M rc (cokernel.π j) = 0 ∧
      ((∃ s : Γ(L, ⊤), s ≠ 0) →
        ∃ (a : T₄ ⟶ T₅) (b : T₅ ⟶ T₄), a ≫ b = 𝟙 _ ∧ a ≫ ((j₀ ≫ j) ≫ β) = 0) ∧
      ((∀ s : Γ(L, ⊤), s = 0) → (j₀ ≫ j) ≫ β = 0) := by
  classical
  have frame (x : X) : ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (M).over V) := by
    have hx : x ∈ iSup U := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨U i, hi, ⟨triv i⟩⟩
  have target (x : X) : ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (H).over V) := by
    obtain ⟨V, hxV, ⟨e⟩⟩ := frame x
    obtain ⟨W, hxW, ⟨d⟩⟩ := hQ x
    exact ⟨V ⊓ W, ⟨hxV, hxW⟩, ⟨schemeLineChartRestrict inf_le_right d ≪≫
      (schemeModuleHomFrameIso M (cokernel j) rc (schemeLineChartRestrict inf_le_left e)).symm⟩⟩
  obtain ⟨j₀, r, hr, hz⟩ := properSmoothCurve_projected_six_kills_five p Equiv.ulift six
    (j ≫ β ≫ moduleHomPost M rc (cokernel.π j)) target hdim hgon hdegH
  have hz' : ((j₀ ≫ j) ≫ β) ≫ moduleHomPost M rc (cokernel.π j) = 0 := by simpa using hz
  refine ⟨j₀, r, hr, hz', ?_⟩
  let B := schemeBracketBlock E I action action_res skew rc habelian j j₀ hz'
  have hB := schemeBracketBlock_spec E I action action_res skew rc habelian j j₀ hz'
  constructor
  · intro hs
    obtain ⟨s, hs⟩ := hs
    let := schemeGlobalSectionsModuleOfMorphism p L
    have dual (x : X) : ∃ V : X.Opens, x ∈ V ∧
        Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (L).over V) := by
      obtain ⟨V, hV, ⟨e⟩⟩ := frame x
      exact ⟨V, hV, ⟨schemeDualLineFrameIso M e⟩⟩
    have := properCurve_lineSections_finite_of_lineCharts L p dual hdim
    have h1 : Module.finrank k Γ(L, ⊤) = 1 := by
      have hu := properSmoothCurve_lineSections_finrank_le_one_of_small_degree L dual p hdim hgon hdegL.le
      have hl : 0 < Module.finrank k Γ(L, ⊤) := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s, hs⟩
      omega
    let C := schemeBracketCoefficientMatrix p E I action action_res skew rc habelian j j₀ hz'
      (Iso.refl _) (Iso.refl _) s hs h1
    have hn := schemeBracketCoefficientMatrix_nullity_of_degree_two p E I action action_res skew rc
      habelian j j₀ hz' (Iso.refl _) (Iso.refl _) s hs h1 U hcover triv hdim hdegL
    obtain ⟨a, b, hab, hzero⟩ := schemeConstantMatrix_exists_split_kernel (ι := ULift.{u} (Fin 4))
      p C (by simpa using hn)
    refine ⟨a, b, hab, ?_⟩
    have hf := schemeBracketConstantMap_factorization p E I action action_res skew rc habelian
      j j₀ hz' (Iso.refl _) (Iso.refl _) s hs h1
    change B = (𝟙 _ ≫ schemeConstantMatrix p C ≫ 𝟙 _) ≫ _ at hf
    simp only [Category.id_comp, Category.comp_id] at hf
    rw [hB]
    change a ≫ B ≫ _ = 0
    rw [hf, ← Category.assoc, ← Category.assoc, hzero, zero_comp, zero_comp]
  · intro hall
    have hzero : B = 0 := schemeTrivialHom_ext M rc _ _
      (fun m n => (hall _).trans (hall _).symm)
    change (j₀ ≫ j) ≫ β = _
    rw [hB]
    change B ≫ _ = _
    rw [hzero, zero_comp]

include action_res skew habelian six U hcover triv hQ hdim hgon in
/-- The (2,10) bracket data are impossible under the stated curve, degree and
generic Lie hypotheses. The two section cases give ranks four and five in a
normalizer kernel which can contain at most two constant directions. -/
theorem degreeTwoBracket_exclusion [CharZero X.functionField] [Subsingleton Γ(E, ⊤)]
    (jacobi : ∀ V (a b m : E.val.obj V), action V m (action V b a) =
      action V (action V m b) a - action V (action V m a) b)
    (e : E.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] SlThree X.functionField)
    (he : ∀ (V : X.Opens) (hx : genericPoint X ∈ V) (m s : Γ(E, V)),
      e (E.presheaf.germ V (genericPoint X) hx (action (op V) m s)) =
        ⁅e (E.presheaf.germ V (genericPoint X) hx s), e (E.presheaf.germ V (genericPoint X) hx m)⁆)
    (hdegL : schemeCohomologicalLineDegree p L = 2)
    (hdegH : schemeCohomologicalLineDegree p H ≤ 2) : False := by
  classical
  have lin (V) (r : X.ringCatSheaf.obj.obj V) (m s : E.val.obj V) :
      action V (r • m) s = r • action V m s := by
    rw [skew V s (r • m), map_smul, skew V m s]
    simp
  obtain ⟨j₀, r, hr, _, hfour, hfive⟩ := degreeTwoBracket_constant_kernel p E I action
    action_res skew rc habelian six j U hcover triv hQ hdim hgon hdegL hdegH
  have : Mono j₀ := mono_of_mono_fac hr
  by_cases h : ∃ s : Γ(L, ⊤), s ≠ 0
  · obtain ⟨a, b, hab, hz⟩ := hfour h
    have : Mono a := mono_of_mono_fac hab
    have hlt := bracketKernel_trivial_rank_lt_three E I action action_res lin habelian jacobi skew
      U hcover triv e he (a ≫ j₀ ≫ j) rc (by simpa using hz)
    simp at hlt
  · have hlt := bracketKernel_trivial_rank_lt_three E I action action_res lin habelian jacobi skew
      U hcover triv e he (j₀ ≫ j) rc (hfive (fun s => not_not.mp fun hs => h ⟨s, hs⟩))
    simp at hlt

end Normalizer
