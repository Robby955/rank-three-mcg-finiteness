import Normalizer.AcyclicCohomologyMatrix

/-! The obstruction to first-cohomology vanishing after a modification of a line. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Abelian AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
local notation "H(" F "," n ")" => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) F) n
local notation "δ" => schemeModuleShortExactCohomologyδLinear p S hS

/-- Once the quotient has vanishing H¹, the middle sheaf is acyclic in
degree one exactly when every first cohomology class is a boundary. -/
theorem schemeShortExact_H1_subsingleton_iff_boundary_surjective (vanish : Subsingleton H(S.X₃,1)) :
    Subsingleton H(S.X₂,1) ↔ Function.Surjective (δ) := by
  let hex := schemeModulesToAbelianSheaves_shortExact S hS
  constructor
  · intro hm y
    exact Ext.covariant_sequence_exact₁ _ hex y (hm.elim _ _) (show 0+1=1 from rfl)
  · intro onto
    refine ⟨fun x y => ?_⟩
    have hz (z : H(S.X₂,1)) : z = 0 := by
      obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₂ _ hex z (vanish.elim _ _)
      obtain ⟨t, rfl⟩ := onto a
      change (t.comp hex.extClass (zero_add 1)).comp (Ext.mk₀ ((schemeModulesToAbelianSheaves X).map S.f)) (add_zero 1) = 0
      rw [Ext.comp_assoc_of_third_deg_zero]
      exact (congrArg (fun q => t.comp q (zero_add 1)) hex.extClass_comp).trans (by simp)
    exact (hz x).trans (hz y).symm

end Normalizer
