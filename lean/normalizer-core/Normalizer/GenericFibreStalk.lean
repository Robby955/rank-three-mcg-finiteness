import Normalizer.SmoothSchemeStalks
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! Local rings of the generic fibre agree with the corresponding stalks of
the total space. In relative dimension at most one, smoothness therefore gives
principal ideal local rings along the generic fibre. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

/-- The residue-field point of an integral scheme is flat at its generic point. -/
theorem schemeGenericPoint_flat (B : Scheme.{u}) [IsIntegral B] :
    Flat (B.fromSpecResidueField (genericPoint B)) := by
  let η := genericPoint B
  let f := B.fromSpecResidueField η
  apply Flat.of_stalkMap
  intro y
  have hfield : IsField (B.presheaf.stalk (f y)) := by
    rw [show f y = η from B.fromSpecResidueField_apply η y]
    exact (inferInstance : Field B.functionField).toIsField
  let := hfield.toField
  apply RingHom.Flat.of_bijective
  exact ⟨(f.stalkMap y).hom.injective, f.stalkMap_surjective y⟩

variable {X B : Scheme.{u}} [IsIntegral B] (π : X ⟶ B)
local notation "η" => genericPoint B

private theorem fiber_stalk_bijective (y : π.fiber η) :
    Function.Bijective ((π.fiberι η).stalkMap y) := by
  let f := π.fiberι η
  have := schemeGenericPoint_flat B
  have : Flat f := inferInstanceAs <| Flat (Limits.pullback.fst π (B.fromSpecResidueField η))
  refine ⟨?_, f.stalkMap_surjective y⟩
  algebraize [(f.stalkMap y).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (f y)) ((π.fiber η).presheaf.stalk y) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap f y) (f.toLRSHom.prop y)
  exact (show (f.stalkMap y).hom.FaithfullyFlat from this).injective

/-- The generic-fibre inclusion identifies the local ring at a fibre point
with the actual local ring of the total space. -/
def schemeGenericFibre_stalkEquiv (x : X) (hx : π x = η) :
    X.presheaf.stalk x ≃+* (π.fiber η).presheaf.stalk ((π.fiberHomeo η).symm ⟨x, hx⟩) := by
  let y := (π.fiberHomeo η).symm ⟨x, hx⟩
  have h : π.fiberι η y = x := π.fiberι_fiberHomeo_symm η ⟨x, hx⟩
  exact ((eqToIso (congrArg X.presheaf.stalk h.symm)).commRingCatIsoToRingEquiv).trans
    (RingEquiv.ofBijective ((π.fiberι η).stalkMap y).hom (fiber_stalk_bijective π y))

/-- Fibre dimension bounds the dimension of the actual total-space local ring
over the generic point, without flatness or smoothness hypotheses on the family. -/
theorem schemeGenericFibre_stalk_dim_le_one (hdim : topologicalKrullDim (π.fiber η) ≤ 1)
    (x : X) (hx : π x = η) : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (schemeGenericFibre_stalkEquiv π x hx)]
  refine (scheme_stalk_ringKrullDim_le _).trans ?_
  rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := π.fiber η))]

/-- At a point of the generic fibre of a smooth family of integral schemes
whose generic fibre has dimension at most one, the total-space local ring is principal. -/
theorem schemeGenericFibre_stalk_isPrincipalIdealRing [IsIntegral X] [Smooth π]
    (hdim : topologicalKrullDim (π.fiber η) ≤ 1) (x : X) (hx : π x = η) :
    IsPrincipalIdealRing (X.presheaf.stalk x) := by
  let y := (π.fiberHomeo η).symm ⟨x, hx⟩
  have : Smooth (π.fiberToSpecResidueField η) :=
    inferInstanceAs <| Smooth (Limits.pullback.snd π (B.fromSpecResidueField η))
  have := smoothScheme_stalk_isRegularLocalRing (B.residueField η) (π.fiberToSpecResidueField η) y
  have := IsRegularLocalRing.of_ringEquiv (schemeGenericFibre_stalkEquiv π x hx).symm
  exact principalIdealRing_of_regularLocal_dim_le_one _ (schemeGenericFibre_stalk_dim_le_one π hdim x hx)

end Normalizer
