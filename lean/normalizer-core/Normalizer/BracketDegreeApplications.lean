import Normalizer.BracketScalarConsequences
import Normalizer.SectionDegreeApplications

/-! Degree bounds for the coefficient matrix of the actual bracket on the pullback extensions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (E : X.Modules) (I : E.Submodule)
  (action : ∀ V, E.val.obj V → E.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] E.val.obj V)
  (action_res : ∀ {V W} (f : V ⟶ W) (m x : E.val.obj V),
    E.val.map f (action V m x) = action W (E.val.map f m) (E.val.map f x))
  (skew : ∀ V (x y : E.val.obj V), action V y x = -action V x y)
  (ring_comm : ∀ V (a b : X.ringCatSheaf.obj.obj V), a * b = b * a)
  (habelian : ∀ V (x m : E.val.obj V), x ∈ I.obj V → m ∈ I.obj V → action V m x = 0)
  {W₀ W : X.Modules} (j : W ⟶ ambientQuotientSheaf E I) [Mono j] (j₀ : W₀ ⟶ W)
  (hzero : ((j₀ ≫ j) ≫
      ambientQuotientBracketMap E I action action_res skew ring_comm habelian) ≫
        moduleHomPost I.toSheafOfModules ring_comm (cokernel.π j) = 0)
  {ι κ : Type u} [Fintype ι] [Fintype κ]
  (e₀ : schemeTrivialBundle X ι ≅ W₀) (e : schemeTrivialBundle X κ ≅ W)
  (s : Γ(schemeDualSheaf I.toSheafOfModules, ⊤)) (hs : s ≠ 0)
  (hdim : letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf I.toSheafOfModules)
    Module.finrank k Γ(schemeDualSheaf I.toSheafOfModules, ⊤) = 1)

variable {α : Type u} [Finite α] (U : α → X.Opens)
  [∀ a, QuasiCompact (U a).ι] (hcover : iSup U = ⊤)
  (triv : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅
    I.toSheafOfModules.over (U a))
  [IsIntegral X] [IsProper p] [IsAlgClosed k] [Subsingleton Γ(E, ⊤)]

local notation "M" => I.toSheafOfModules
local notation "L" => schemeDualSheaf M
local notation "C" => schemeBracketCoefficientMatrix p E I action action_res skew ring_comm
  habelian j j₀ hzero e₀ e s hs hdim

variable [Smooth p] (hdimX : topologicalKrullDim X ≤ 1)

include U hcover triv hdimX in
/-- For a dual line of degree one, the bracket coefficient matrix vanishes. -/
theorem schemeBracketCoefficientMatrix_zero_of_degree_one [DecidableEq ι]
    (hdeg : schemeCohomologicalLineDegree p L = 1) : C = 0 := by
  obtain ⟨hD, hlen⟩ := properSmoothCurve_section_length_of_positive_degree p L s U
    (fun a => schemeDualLineFrameIso M (triv a)) hcover hs hdimX (d := 1) (by decide) hdeg
  exact schemeBracketCoefficientMatrix_zero_of_length_one p E I action action_res skew ring_comm
    habelian j j₀ hzero e₀ e s hs hdim U hcover triv hdimX hlen

include U hcover triv hdimX in
/-- For a dual line of degree two, the actual coefficient matrix has rank at most one. -/
theorem schemeBracketCoefficientMatrix_rank_le_one_of_degree_two [DecidableEq ι]
    (hdeg : schemeCohomologicalLineDegree p L = 2) : Matrix.rank C ≤ 1 := by
  obtain ⟨hD, hlen⟩ := properSmoothCurve_section_length_of_positive_degree p L s U
    (fun a => schemeDualLineFrameIso M (triv a)) hcover hs hdimX (d := 2) (by decide) hdeg
  exact schemeBracketCoefficientMatrix_rank_le_one_of_length_two p E I action action_res skew
    ring_comm habelian j j₀ hzero e₀ e s hs hdim U hcover triv hdimX hlen

include U hcover triv hdimX in
/-- The degree-two branch loses at most one source dimension. In particular, for a
five-dimensional source there are at least four independent kernel vectors. -/
theorem schemeBracketCoefficientMatrix_nullity_of_degree_two [DecidableEq ι]
    (hdeg : schemeCohomologicalLineDegree p L = 2) :
    Fintype.card ι - 1 ≤ Module.finrank k (Matrix.mulVecLin C).ker := by
  have hr := schemeBracketCoefficientMatrix_rank_le_one_of_degree_two p E I action action_res
    skew ring_comm habelian j j₀ hzero e₀ e s hs hdim U hcover triv hdimX hdeg
  change Module.finrank k (Matrix.mulVecLin C).range ≤ 1 at hr
  have h := (Matrix.mulVecLin C).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega

end Normalizer
