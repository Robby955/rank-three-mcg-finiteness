import Normalizer.TrivialBundle
import Normalizer.ModuleSheafCohomologyScalars

/-! Constant matrices act on actual finite trivial module sheaves.
The coefficients are restricted through the specified structure morphism;
no assertion that every regular function is constant is needed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k))

private def schemeUnitConstantFamily (a : k) :
    (SheafOfModules.unit X.ringCatSheaf).sections :=
  (SheafOfModules.unit X.ringCatSheaf).val.sectionsMk
    (fun V => schemeConstantAt p V.unop a) (by
      intro V W h
      exact schemeConstantAt_restrict p h.unop a)

private def schemeUnitConstantEnd (a : k) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm (schemeUnitConstantFamily p a)

private theorem schemeUnitConstantEnd_apply (a : k) (U : X.Opens) (r : Γ(X, U)) :
    (schemeUnitConstantEnd p a).val.app (op U) r = schemeConstantAt p U a * r := by
  change r * schemeConstantAt p U a = _
  exact mul_comm _ _

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- The actual sheaf map induced by a matrix of base-field constants.
The first matrix index is the output row and the second is the input column. -/
def schemeConstantMatrix (C : κ → ι → k) :
    schemeTrivialBundle X ι ⟶ schemeTrivialBundle X κ :=
  biproduct.desc (f := fun _ : ι => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    (fun i => biproduct.lift
      (f := fun _ : κ => (SheafOfModules.unit X.ringCatSheaf : X.Modules))
      (fun j => schemeUnitConstantEnd p (C j i)))

/-- The categorical matrix component is multiplication by its specified
base-field coefficient, on every open. -/
theorem schemeConstantMatrix_component (C : κ → ι → k)
    (U : X.Opens) (i : ι) (j : κ) (r : Γ(X, U)) :
    ((biproduct.ι (fun _ : ι => SheafOfModules.unit X.ringCatSheaf) i ≫
      schemeConstantMatrix p C ≫ schemeTrivialProjection X κ j).val.app (op U)) r =
        schemeConstantAt p U (C j i) * r := by
  have h : biproduct.ι (fun _ : ι => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i ≫
      schemeConstantMatrix p C ≫ schemeTrivialProjection X κ j =
        schemeUnitConstantEnd p (C j i) := by
    simp [schemeConstantMatrix, schemeTrivialProjection]
  rw [h]
  exact schemeUnitConstantEnd_apply p (C j i) U r

/-- A matrix sends each actual standard frame vector to its coefficient column. -/
theorem schemeConstantMatrix_frame (C : κ → ι → k)
    (U : X.Opens) (i : ι) (j : κ) :
    schemeTrivialCoordinates X κ U
      ((schemeConstantMatrix p C).val.app (op U) (schemeTrivialSection X ι U i)) j =
        schemeConstantAt p U (C j i) := by
  rw [schemeTrivialCoordinates_apply]
  change ((biproduct.ι (fun _ : ι => SheafOfModules.unit X.ringCatSheaf) i ≫
    schemeConstantMatrix p C ≫ schemeTrivialProjection X κ j).val.app (op U))
      (1 : Γ(X, U)) = _
  rw [schemeConstantMatrix_component, mul_one]

/-- On every open, the constructed sheaf map has the usual matrix-times-vector
formula in the actual trivial-bundle coordinates. -/
theorem schemeConstantMatrix_coordinates [DecidableEq ι] (C : κ → ι → k)
    (U : X.Opens) (v : Γ(schemeTrivialBundle X ι, U)) (j : κ) :
    schemeTrivialCoordinates X κ U ((schemeConstantMatrix p C).val.app (op U) v) j =
      ∑ i, schemeConstantAt p U (C j i) * schemeTrivialCoordinates X ι U v i := by
  nth_rw 1 [← schemeTrivialSection_expansion X ι U v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    schemeConstantMatrix_frame, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end Normalizer
