import Normalizer.DegreeTwoBracketKernel
import Normalizer.LineDegreeAdditivity

/-! Symmetry of iterated internal Hom and cancellation of the common line in a diagonal bracket block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}} (A B C : X.Modules)
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)
local notation "H(" P "," Q ")" => moduleHomSheaf P Q rc
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)

private def pairAt (V W : X.Opens) (h : W ≤ V)
    (f : Γ(H(A,H(B,C)), V)) (a : Γ(A,W)) (b : Γ(B,W)) : Γ(C,W) :=
  moduleHomEval B C rc W W le_rfl (moduleHomEval A H(B,C) rc V W h f a) b

private theorem pairAt_res (V W Z : X.Opens) (h : W ≤ V) (k : Z ≤ W)
    (f : Γ(H(A,H(B,C)), V)) (a : Γ(A,W)) (b : Γ(B,W)) :
    C.val.map (homOfLE k).op (pairAt A B C V W h f a b) =
      pairAt A B C V Z (k.trans h) f (A.val.map (homOfLE k).op a) (B.val.map (homOfLE k).op b) := by
  unfold pairAt
  rw [moduleHomEval_natural B C rc W W Z le_rfl k, ← moduleHomEval_natural A H(B,C) rc V W Z h k]
  rw [moduleHom_restrict]

private def flipInner (V W : X.Opens) (h : W ≤ V) (f : Γ(H(A,H(B,C)), V)) (b : Γ(B,W)) :
    Γ(H(A,C),W) :=
  moduleHomMk A C rc W (fun Z k =>
    { toFun := fun a => pairAt A B C V Z (k.trans h) f a (B.val.map (homOfLE k).op b)
      map_add' := by intros; simp [pairAt, moduleHomEval_add]
      map_smul' := by intros; simp [pairAt, moduleHomEval_smul] })
    (by
      intro Z T k l a
      change C.val.map (homOfLE l).op (pairAt A B C V Z _ f a _) = pairAt A B C V T _ f _ _
      rw [pairAt_res]
      congr 1
      exact (B.val.map_comp_apply (homOfLE k).op (homOfLE l).op b).symm)

private theorem eval_flipInner (V W Z : X.Opens) (h : W ≤ V) (k : Z ≤ W)
    (f : Γ(H(A,H(B,C)),V)) (b : Γ(B,W)) (a : Γ(A,Z)) :
    moduleHomEval A C rc W Z k (flipInner A B C V W h f b) a =
      pairAt A B C V Z (k.trans h) f a (B.val.map (homOfLE k).op b) := rfl

private def flipInnerMap (V W : X.Opens) (h : W ≤ V) (f : Γ(H(A,H(B,C)),V)) :
    B.val.obj (op W) →ₗ[X.ringCatSheaf.obj.obj (op W)] (H(A,C)).val.obj (op W) :=
  { toFun := flipInner A B C V W h f
    map_add' := by
      intro b d
      apply moduleHom_ext A C rc W
      intro Z k a
      rw [moduleHomEval_add, LinearMap.add_apply, eval_flipInner, eval_flipInner, eval_flipInner]
      simp [pairAt]
    map_smul' := by
      intro r b
      apply moduleHom_ext A C rc W
      intro Z k a
      rw [moduleHomEval_smul, eval_flipInner, eval_flipInner, B.val.map_smul]
      exact (moduleHomEval B C rc Z Z le_rfl (moduleHomEval A H(B,C) rc V Z _ f a)).map_smul
        (X.ringCatSheaf.obj.map (homOfLE k).op r) _ }

private theorem flipInner_res (V W Z : X.Opens) (h : W ≤ V) (k : Z ≤ W)
    (f : Γ(H(A,H(B,C)),V)) (b : Γ(B,W)) :
    (H(A,C)).val.map (homOfLE k).op (flipInner A B C V W h f b) =
      flipInner A B C V Z (k.trans h) f (B.val.map (homOfLE k).op b) := by
  apply moduleHom_ext A C rc Z
  intro T l a
  change moduleHomEval A C rc Z T l ((H(A,C)).val.map (homOfLE k).op (flipInner A B C V W h f b)) a = _
  rw [moduleHom_restrict, eval_flipInner]
  change _ = pairAt A B C V T _ f a (B.val.map (homOfLE l).op (B.val.map (homOfLE k).op b))
  congr 1
  exact B.val.map_comp_apply (homOfLE k).op (homOfLE l).op b

private def flipAt (V : X.Opens) (f : Γ(H(A,H(B,C)),V)) : Γ(H(B,H(A,C)),V) :=
  moduleHomMk B H(A,C) rc V (fun W h => flipInnerMap A B C V W h f)
    (fun W Z h k b => flipInner_res A B C V W Z h k f b)

private theorem eval_flipAt (V W Z : X.Opens) (h : W ≤ V) (k : Z ≤ W)
    (f : Γ(H(A,H(B,C)),V)) (b : Γ(B,W)) (a : Γ(A,Z)) :
    moduleHomEval A C rc W Z k (moduleHomEval B H(A,C) rc V W h (flipAt A B C V f) b) a =
      pairAt A B C V Z (k.trans h) f a (B.val.map (homOfLE k).op b) := rfl

/-- Transpose the two arguments of a section of an iterated internal Hom, on every open. -/
def schemeModuleHomFlip : H(A,H(B,C)) ⟶ H(B,H(A,C)) where
  val := {
    app := fun V => ModuleCat.ofHom {
      toFun := flipAt A B C V.unop
      map_add' := by
        intro f g
        apply moduleHom_ext B H(A,C) rc V.unop
        intro W h b
        apply moduleHom_ext A C rc W
        intro Z k a
        rfl
      map_smul' := by
        intro r f
        apply moduleHom_ext B H(A,C) rc V.unop
        intro W h b
        apply moduleHom_ext A C rc W
        intro Z k a
        let v := pairAt A B C V.unop Z (k.trans h) f a (B.val.map (homOfLE k).op b)
        change X.presheaf.map (𝟙 (op Z)) (X.presheaf.map (homOfLE (k.trans h)).op r) • v =
          X.presheaf.map (homOfLE k).op (X.presheaf.map (homOfLE h).op r) • v
        have eqn : X.presheaf.map (homOfLE k).op (X.presheaf.map (homOfLE h).op r) =
            X.presheaf.map (homOfLE (k.trans h)).op r :=
          (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE k).op) r).symm
        rw [X.presheaf.map_id, eqn]
        rfl }
    naturality := by
      intro V W g
      ext f
      apply moduleHom_ext B H(A,C) rc W.unop
      intro Z h b
      apply moduleHom_ext A C rc Z
      intro T k a
      let l : W.unop ≤ V.unop := leOfHom g.unop
      change moduleHomEval A C rc Z T k (moduleHomEval B H(A,C) rc W.unop Z h
        (flipAt A B C W.unop ((H(A,H(B,C))).val.map (homOfLE l).op f)) b) a =
        moduleHomEval A C rc Z T k (moduleHomEval B H(A,C) rc W.unop Z h
          ((H(B,H(A,C))).val.map (homOfLE l).op (flipAt A B C V.unop f)) b) a
      rw [eval_flipAt, pairAt, moduleHom_restrict A H(B,C) rc V.unop W.unop T l (k.trans h) f,
        moduleHom_restrict B H(A,C) rc V.unop W.unop Z l h (flipAt A B C V.unop f),
        eval_flipAt, pairAt] }

private theorem pairAt_flipAt (V W : X.Opens) (h : W ≤ V)
    (f : Γ(H(A,H(B,C)),V)) (a : Γ(A,W)) (b : Γ(B,W)) :
    pairAt B A C V W h (flipAt A B C V f) b a = pairAt A B C V W h f a b := by
  change moduleHomEval A C rc W W le_rfl (moduleHomEval B H(A,C) rc V W h (flipAt A B C V f) b) a = _
  rw [eval_flipAt]
  change pairAt A B C V W h f a (B.val.map (𝟙 (op W)) b) = _
  simp

private theorem flip_flip :
    schemeModuleHomFlip A B C ≫ schemeModuleHomFlip B A C = 𝟙 _ := by
  ext V f
  apply moduleHom_ext A H(B,C) rc V.unop
  intro W h a
  apply moduleHom_ext B C rc W
  intro Z k b
  change moduleHomEval B C rc W Z k (moduleHomEval A H(B,C) rc V.unop W h
    (flipAt B A C V.unop (flipAt A B C V.unop f)) a) b =
    moduleHomEval B C rc W Z k (moduleHomEval A H(B,C) rc V.unop W h f a) b
  rw [eval_flipAt, pairAt_flipAt, pairAt, ← moduleHomEval_natural A H(B,C) rc V.unop W Z h k,
    moduleHom_restrict]

/-- Interchanging the arguments gives the symmetry of iterated internal Hom. -/
def schemeModuleHomFlipIso : H(A,H(B,C)) ≅ H(B,H(A,C)) where
  hom := schemeModuleHomFlip A B C
  inv := schemeModuleHomFlip B A C
  hom_inv_id := flip_flip A B C
  inv_hom_id := flip_flip B A C

/-- Evaluation at one gives the natural global identification Hom(O,B) ≅ B. -/
def schemeUnitSourceHomIso (B : X.Modules) : H(O,B) ≅ B := by
  let e := Iso.refl ((SheafOfModules.unit X.ringCatSheaf).over (⊤ : X.Opens))
  apply (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
  refine PresheafOfModules.isoMk (fun V => (moduleHomFrameEquiv O B rc e V.unop le_top).toModuleIso) ?_
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (moduleHomFrameEquiv_restrict O rc B e V.unop W.unop (leOfHom f.unop) le_top z).symm

/-- In a diagonal bracket coefficient the two copies of a common line cancel. -/
def schemeBracketDiagonalCoefficientIso (M J : X.Modules) (hJ : schemeLineCharts J) :
    H(J,H(M,J)) ≅ schemeDualSheaf M := by
  classical
  choose U hx f using hJ
  have cover : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  let e := moduleHomLineScalarIso J rc U cover (fun x => (f x).some)
  exact schemeModuleHomFlipIso J M J ≪≫ (moduleHomFunctor M rc).mapIso e.symm

end Normalizer
