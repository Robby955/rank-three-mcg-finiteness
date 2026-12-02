import Normalizer.RelativeDirectImageLine

/-! Cohomology matrices arising from an actual short exact presentation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Abelian AlgebraicGeometry Limits
open scoped Matrix
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    (S : ShortComplex X.Modules) (exactS : S.ShortExact)
local notation "H(" F "," n ")" => (schemeModuleCohomologyGraded p F n)

include exactS in
/-- If the middle term of a short exact sequence has vanishing first cohomology,
a matrix for the map on sections of its last two terms computes both H⁰ and H¹
of the first term. The kernel comparison takes a section to the coordinates
of its image under the actual injection. -/
theorem schemeShortExact_cohomologyMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K)
    (v : H(S.X₂,0) ≃ₗ[K] (Fin n → K)) (w : H(S.X₃,0) ≃ₗ[K] (Fin m → K))
    (matrix : ∀ s, w (schemeModuleCohomologyMap p S.g 0 s) = A *ᵥ v s)
    (vanish : Subsingleton H(S.X₂,1)) :
    ∃ e : H(S.X₁,0) ≃ₗ[K] A.mulVecLin.ker,
      (∀ z, (e z).val = v (schemeModuleCohomologyMap p S.f 0 z)) ∧
      Nonempty (H(S.X₁,1) ≃ₗ[K] ((Fin m → K) ⧸ A.mulVecLin.range)) := by
  let := schemeModuleCohomologyModule p S.X₁ 0
  let := schemeModuleCohomologyModule p S.X₂ 0
  let := schemeModuleCohomologyModule p S.X₃ 0
  let := schemeModuleCohomologyModule p S.X₁ 1
  let := schemeModuleCohomologyModule p S.X₂ 1
  let f := schemeModuleCohomologyMap p S.f 0
  let g := schemeModuleCohomologyMap p S.g 0
  let δ := schemeModuleShortExactCohomologyδLinear p S exactS
  have mid : g.ker = f.range := Function.Exact.linearMap_ker_eq
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₂' _ (schemeModulesToAbelianSheaves_shortExact S exactS) 0))
  have inj : Function.Injective f := by
    have : Mono ((schemeModulesToAbelianSheaves X).map S.f) := (schemeModulesToAbelianSheaves_shortExact S exactS).mono_f
    exact Ext.postcomp_mk₀_injective_of_mono _ _
  let t := (v.toLinearMap.comp f).codRestrict A.mulVecLin.ker (fun z => by
    change A *ᵥ v (f z) = 0
    rw [← matrix]
    have hz : f z ∈ g.ker := mid.symm ▸ ⟨z,rfl⟩
    exact (congrArg w hz).trans (map_zero w))
  have surj : Function.Surjective t := by
    intro y
    let x := v.symm y.val
    have hx : x ∈ g.ker := by
      apply w.injective
      change w (schemeModuleCohomologyMap p S.g 0 (v.symm y.val)) = w 0
      rw [matrix, v.apply_symm_apply, map_zero]
      exact y.property
    obtain ⟨z,hz⟩ := mid ▸ hx
    exact ⟨z,Subtype.ext (show v (f z) = y.val from (congrArg v hz).trans (v.apply_symm_apply _))⟩
  let e := LinearEquiv.ofBijective t ⟨fun _ _ h => inj (v.injective (congrArg Subtype.val h)),surj⟩
  refine ⟨e,fun _ => rfl,?_⟩
  let d := δ.comp w.symm.toLinearMap
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₁ _ (schemeModulesToAbelianSheaves_shortExact S exactS)
      x (vanish.elim _ _) (show 0+1=1 from rfl)
    exact ⟨w z,by change δ (w.symm (w z)) = _; rwa [w.symm_apply_apply]⟩
  have ker : d.ker = A.mulVecLin.range := by
    ext y
    change (δ (w.symm y) = 0) ↔ _
    rw [← LinearMap.mem_ker, schemeModuleShortExactCohomologyδ_ker_eq_range]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨v z, (matrix z).symm.trans ((congrArg w hz).trans (w.apply_symm_apply y))⟩
    · rintro ⟨z,hz⟩
      refine ⟨v.symm z,w.injective ?_⟩
      rw [matrix, v.apply_symm_apply, w.apply_symm_apply]
      exact hz
  exact ⟨(d.quotKerEquivOfSurjective hd).symm.trans (Submodule.quotEquivOfEq _ _ ker)⟩

end Normalizer
