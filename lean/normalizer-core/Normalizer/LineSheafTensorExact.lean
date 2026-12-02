import Normalizer.LineSheafExtensionTwist

/-! Exact twisting by the actual dual-line tensor sheaf. Morphisms are
transported through canonical tensor evaluation, and their values on pure
tensors identify them with the intended tensor maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Opposite TopologicalSpace Limits

universe u
variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
  (M : SheafOfModules.{u} R)
  (ring_comm : ∀ V (a b : R.obj.obj V), a * b = b * a)
  {ι : Type u} (U : ι → Opens X) (hcover : iSup U = ⊤)
  (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i))

/-- The actual map on the dual-line tensor sheaf, transported through the
canonical evaluation isomorphism. -/
def lineSheafTensorMap {A B : SheafOfModules.{u} R} (f : A ⟶ B) :
    moduleTensorSheaf A (moduleHomSheaf M (SheafOfModules.unit R) ring_comm) ring_comm ⟶
      moduleTensorSheaf B (moduleHomSheaf M (SheafOfModules.unit R) ring_comm) ring_comm :=
  (lineSheafTensorIso M A ring_comm U hcover triv).hom ≫
    moduleHomPost M ring_comm f ≫ (lineSheafTensorIso M B ring_comm U hcover triv).inv

/-- Canonical tensor evaluation intertwines the transported map with actual
postcomposition in internal Hom. -/
theorem lineSheafTensorMap_evaluation {A B : SheafOfModules.{u} R} (f : A ⟶ B) :
    lineSheafTensorMap M ring_comm U hcover triv f ≫
        (lineSheafTensorIso M B ring_comm U hcover triv).hom =
      (lineSheafTensorIso M A ring_comm U hcover triv).hom ≫ moduleHomPost M ring_comm f := by
  simp [lineSheafTensorMap, Category.assoc]

/-- The transported morphism is literally f tensor identity on every pure
tensor; the dual functional and the order of the tensor factors are unchanged. -/
theorem lineSheafTensorMap_pure {A B : SheafOfModules.{u} R} (f : A ⟶ B)
    (V : Opens X) (a : A.val.obj (op V))
    (φ : (moduleHomSheaf M (SheafOfModules.unit R) ring_comm).val.obj (op V)) :
    (lineSheafTensorMap M ring_comm U hcover triv f).val.app (op V)
      (moduleTensorPure A (moduleHomSheaf M (SheafOfModules.unit R) ring_comm)
        ring_comm (op V) a φ) =
      moduleTensorPure B (moduleHomSheaf M (SheafOfModules.unit R) ring_comm)
        ring_comm (op V) (f.val.app (op V) a) φ := by
  apply (((SheafOfModules.evaluation R (op V)).mapIso
    (lineSheafTensorIso M B ring_comm U hcover triv)).toLinearEquiv).injective
  change ((lineSheafTensorMap M ring_comm U hcover triv f ≫
    (lineSheafTensorIso M B ring_comm U hcover triv).hom).val.app (op V))
      (moduleTensorPure A _ ring_comm (op V) a φ) =
    (lineSheafTensorEval M B ring_comm).val.app (op V)
      (moduleTensorPure B _ ring_comm (op V) (f.val.app (op V) a) φ)
  rw [lineSheafTensorMap_evaluation]
  apply moduleHom_ext M B ring_comm V
  intro W h m
  change moduleHomEval M B ring_comm V W h
    ((moduleHomPost M ring_comm f).val.app (op V)
      ((lineSheafTensorEval M A ring_comm).val.app (op V)
        (moduleTensorPure A _ ring_comm (op V) a φ))) m = _
  rw [moduleHomPost_eval, lineSheafTensorEval_pure, lineSheafTensorEval_pure, map_smul]
  congr 1
  exact PresheafOfModules.naturality_apply f.val (homOfLE h).op a

/-- Tensoring by the actual dual line, with the canonical transported maps. -/
def lineSheafTensorFunctor : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj A := moduleTensorSheaf A (moduleHomSheaf M (SheafOfModules.unit R) ring_comm) ring_comm
  map f := lineSheafTensorMap M ring_comm U hcover triv f
  map_id A := by simp [lineSheafTensorMap, moduleHomPost_id]
  map_comp f g := by
    simp [lineSheafTensorMap, moduleHomPost_comp, Category.assoc]

/-- The canonical tensor functor is additive. -/
instance lineSheafTensorFunctor_additive :
    (lineSheafTensorFunctor M ring_comm U hcover triv).Additive where
  map_add := by
    intros
    simp [lineSheafTensorFunctor, lineSheafTensorMap, moduleHomPost_add,
      Preadditive.comp_add, Preadditive.add_comp]

/-- Canonical evaluation is a natural isomorphism of the actual tensor and
internal-Hom functors. -/
def lineSheafTensorFunctorIso :
    lineSheafTensorFunctor M ring_comm U hcover triv ≅ moduleHomFunctor M ring_comm :=
  NatIso.ofComponents (fun A => lineSheafTensorIso M A ring_comm U hcover triv)
    (fun f => lineSheafTensorMap_evaluation M ring_comm U hcover triv f)

/-- Tensoring with the actual dual line preserves a short exact sheaf
sequence. The statement concerns the tensor sheaves and the maps identified
on pure tensors above, not an unspecified isomorphic complex. -/
theorem lineSheafTensorFunctor_shortExact
    (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) :
    (S.map (lineSheafTensorFunctor M ring_comm U hcover triv)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (S.mapNatIso (lineSheafTensorFunctorIso M ring_comm U hcover triv)).symm
    (lineSheafHomFunctor_shortExact M ring_comm U hcover triv S hS)

end Normalizer
