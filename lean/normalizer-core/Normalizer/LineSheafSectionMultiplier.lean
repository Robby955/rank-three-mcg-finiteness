import Normalizer.LineSheafExtensionTwist
import Normalizer.LocalCharacterGluing

/-! Canonical scalar action and section multiplication for a genuinely locally
trivial line sheaf. The maps are constructed on sections before any line
hypothesis is used; local frames prove the scalar isomorphism and the special
left-hand identity needed for the extension diagram. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Opposite TopologicalSpace Limits AlgebraicGeometry

universe u
variable {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
  (M : SheafOfModules.{u} R)
  (ring_comm : ∀ V (a b : R.obj.obj V), a * b = b * a)

private def moduleHomIdentitySection (V : Opens X) :
    (moduleHomSheaf M M ring_comm).val.obj (op V) :=
  moduleHomMk M M ring_comm V (fun _ _ => LinearMap.id) (by intros; rfl)

private def moduleHomIdentityFamily : (moduleHomSheaf M M ring_comm).sections :=
  (moduleHomSheaf M M ring_comm).val.sectionsMk
    (fun V => moduleHomIdentitySection M ring_comm V.unop) (by
      intro V W k
      apply moduleHom_ext M M ring_comm W.unop
      intro Z h m
      have hk : k = (homOfLE (leOfHom k.unop)).op := Subsingleton.elim _ _
      rw [hk, moduleHom_restrict]
      rfl)

/-- The canonical scalar-action morphism, defined by the actual identity
endomorphism section. It is defined without any line hypothesis. -/
def moduleHomLineScalar :
    SheafOfModules.unit R ⟶ moduleHomSheaf M M ring_comm :=
  (moduleHomSheaf M M ring_comm).unitHomEquiv.symm (moduleHomIdentityFamily M ring_comm)

/-- A scalar acts by its restriction on every smaller open. -/
theorem moduleHomLineScalar_eval (V W : Opens X) (h : W ≤ V)
    (r : R.obj.obj (op V)) (m : M.val.obj (op W)) :
    moduleHomEval M M ring_comm V W h
      ((moduleHomLineScalar M ring_comm).val.app (op V) r) m =
        R.obj.map (homOfLE h).op r • m := by
  change moduleHomEval M M ring_comm V W h
    (r • moduleHomIdentitySection M ring_comm V) m = _
  rw [moduleHomEval_smul]
  rfl

private def moduleFunctionalAt (a : M ⟶ SheafOfModules.unit R) (V : Opens X) :
    M.val.obj (op V) →ₗ[R.obj.obj (op V)] R.obj.obj (op V) :=
  (a.val.app (op V)).hom

private def moduleHomSectionMultiplierAt
    (a : M ⟶ SheafOfModules.unit R) (F : SheafOfModules.{u} R) (V : Opens X) :
    F.val.obj (op V) →ₗ[R.obj.obj (op V)]
      (moduleHomSheaf M F ring_comm).val.obj (op V) where
  toFun v := moduleHomMk M F ring_comm V
    (fun W h =>
      (moduleFunctionalAt M a W).smulRight (F.val.map (homOfLE h).op v))
    (by
      intro W Z h k m
      change F.val.map (homOfLE k).op
        (a.val.app (op W) m • F.val.map (homOfLE h).op v) = _
      rw [F.val.map_smul, ← F.val.map_comp_apply]
      have ha := PresheafOfModules.naturality_apply a.val (homOfLE k).op m
      change a.val.app (op Z) (M.val.map (homOfLE k).op m) =
        R.obj.map (homOfLE k).op (a.val.app (op W) m) at ha
      change R.obj.map (homOfLE k).op (a.val.app (op W) m) •
        F.val.map ((homOfLE h).op ≫ (homOfLE k).op) v =
          a.val.app (op Z) (M.val.map (homOfLE k).op m) •
            F.val.map (homOfLE (k.trans h)).op v
      rw [ha]
      rfl)
  map_add' := by
    intro v w
    apply moduleHom_ext M F ring_comm V
    intro W h m
    change moduleFunctionalAt M a W m • F.val.map (homOfLE h).op (v + w) = _
    rw [map_add, smul_add, moduleHomEval_add]
    rfl
  map_smul' := by
    intro r v
    apply moduleHom_ext M F ring_comm V
    intro W h m
    change a.val.app (op W) m • F.val.map (homOfLE h).op (r • v) =
      moduleHomEval M F ring_comm V W h
        (r • moduleHomMk M F ring_comm V _ _) m
    rw [F.val.map_smul, moduleHomEval_smul]
    change moduleFunctionalAt M a W m •
      (R.obj.map (homOfLE h).op r • F.val.map (homOfLE h).op v) =
        R.obj.map (homOfLE h).op r •
          (moduleFunctionalAt M a W m • F.val.map (homOfLE h).op v)
    rw [smul_smul, smul_smul, ring_comm]

/-- Multiplication by a genuine sheaf map `a : M → O`, with formula
`v ↦ (m ↦ a(m) v)` on every smaller open. -/
def moduleHomSectionMultiplier (a : M ⟶ SheafOfModules.unit R)
    (F : SheafOfModules.{u} R) : F ⟶ moduleHomSheaf M F ring_comm where
  val := {
    app := fun V => ModuleCat.ofHom (moduleHomSectionMultiplierAt M ring_comm a F V.unop)
    naturality := by
      intro V W k
      ext v
      change moduleHomSectionMultiplierAt M ring_comm a F W.unop (F.val.map k v) =
        (moduleHomSheaf M F ring_comm).val.map k
          (moduleHomSectionMultiplierAt M ring_comm a F V.unop v)
      apply moduleHom_ext M F ring_comm W.unop
      intro Z h m
      have hk : k = (homOfLE (leOfHom k.unop)).op := Subsingleton.elim _ _
      rw [hk, moduleHom_restrict]
      change a.val.app (op Z) m •
        F.val.map (homOfLE h).op (F.val.map (homOfLE (leOfHom k.unop)).op v) =
          a.val.app (op Z) m • F.val.map (homOfLE (h.trans (leOfHom k.unop))).op v
      rw [← F.val.map_comp_apply]
      rfl }

/-- The canonical multiplier has the asserted local formula. -/
theorem moduleHomSectionMultiplier_eval (a : M ⟶ SheafOfModules.unit R)
    (F : SheafOfModules.{u} R) (V W : Opens X) (h : W ≤ V)
    (v : F.val.obj (op V)) (m : M.val.obj (op W)) :
    moduleHomEval M F ring_comm V W h
      ((moduleHomSectionMultiplier M ring_comm a F).val.app (op V) v) m =
        a.val.app (op W) m • F.val.map (homOfLE h).op v := rfl

/-- Section multiplication commutes with every morphism of target sheaves. -/
theorem moduleHomSectionMultiplier_naturality (a : M ⟶ SheafOfModules.unit R)
    {F G : SheafOfModules.{u} R} (f : F ⟶ G) :
    f ≫ moduleHomSectionMultiplier M ring_comm a G =
      moduleHomSectionMultiplier M ring_comm a F ≫ moduleHomPost M ring_comm f := by
  ext V v
  apply moduleHom_ext M G ring_comm V.unop
  intro W h m
  change moduleHomEval M G ring_comm V.unop W h
    ((moduleHomSectionMultiplier M ring_comm a G).val.app V (f.val.app V v)) m =
      moduleHomEval M G ring_comm V.unop W h
        ((moduleHomPost M ring_comm f).val.app V
          ((moduleHomSectionMultiplier M ring_comm a F).val.app V v)) m
  rw [moduleHomSectionMultiplier_eval, moduleHomPost_eval,
    moduleHomSectionMultiplier_eval, map_smul,
    ← PresheafOfModules.naturality_apply]

/-- Evaluation at a genuine line frame identifies scalar action with that frame. -/
theorem moduleHomLineScalar_frame {U : Opens X}
    (e : (SheafOfModules.unit R).over U ≅ M.over U)
    (V : Opens X) (h : V ≤ U) (r : R.obj.obj (op V)) :
    moduleHomFrameEquiv M M ring_comm e V h
      ((moduleHomLineScalar M ring_comm).val.app (op V) r) =
        moduleLineFrameAt M e V h r := by
  rw [moduleHomFrameEquiv_apply, moduleHomLineScalar_eval]
  change R.obj.map (𝟙 (op V)) r • moduleLineFrameAt M e V h 1 = _
  rw [R.obj.map_id]
  change r • moduleLineFrameAt M e V h 1 = _
  rw [← map_smul]
  simp

/-- The canonical scalar map is bijective on every subopen of a line chart. -/
theorem moduleHomLineScalar_bijective_of_chart {U : Opens X}
    (e : (SheafOfModules.unit R).over U ≅ M.over U)
    (V : Opens X) (h : V ≤ U) :
    Function.Bijective ((moduleHomLineScalar M ring_comm).val.app (op V)) := by
  let c := moduleHomFrameEquiv M M ring_comm e V h
  let d := moduleLineFrameAt M e V h
  have heq : c ∘ (moduleHomLineScalar M ring_comm).val.app (op V) = d := by
    funext r
    exact moduleHomLineScalar_frame M ring_comm e V h r
  have hb : Function.Bijective (c ∘ (moduleHomLineScalar M ring_comm).val.app (op V)) := by
    rw [heq]
    exact d.bijective
  exact (Function.Bijective.of_comp_iff' c.bijective _).mp hb

/-- Covering genuine line charts prove that the canonical scalar map is an isomorphism. -/
theorem moduleHomLineScalar_isIso {ι : Type u} (U : ι → Opens X)
    (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i)) :
    IsIso (moduleHomLineScalar M ring_comm) := by
  let f := moduleHomLineScalar M ring_comm
  have hbij : ∀ i V, V ≤ U i → Function.Bijective (f.val.app (op V)) :=
    fun i V h => moduleHomLineScalar_bijective_of_chart M ring_comm (triv i) V h
  have := modulePresheaf_locallyInjective_of_cover f.val U hcover
    (fun i V h => (hbij i V h).injective)
  have := modulePresheaf_locallySurjective_of_cover f.val U hcover
    (fun i V h => (hbij i V h).surjective)
  let q := (SheafOfModules.toSheaf R).map f
  have hi : Sheaf.IsLocallyInjective q := by
    change PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X) f.val
    infer_instance
  have hs : Sheaf.IsLocallySurjective q := by
    change PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) f.val
    infer_instance
  have : IsIso q := (Sheaf.isLocallyBijective_iff_isIso q).mp ⟨hi, hs⟩
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf R)

/-- The canonical identification `O ≅ End(M)` for an actual line sheaf. -/
def moduleHomLineScalarIso {ι : Type u} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i)) :
    SheafOfModules.unit R ≅ moduleHomSheaf M M ring_comm := by
  have := moduleHomLineScalar_isIso M ring_comm U hcover triv
  exact asIso (moduleHomLineScalar M ring_comm)

/-- The scalar isomorphism retains the canonical map as its forward arrow. -/
theorem moduleHomLineScalarIso_hom {ι : Type u} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i)) :
    (moduleHomLineScalarIso M ring_comm U hcover triv).hom =
      moduleHomLineScalar M ring_comm := rfl

include ring_comm in
private theorem moduleLinePairing_comm_of_chart
    (a : M ⟶ SheafOfModules.unit R) {U : Opens X}
    (e : (SheafOfModules.unit R).over U ≅ M.over U)
    (V : Opens X) (h : V ≤ U) (m n : M.val.obj (op V)) :
    a.val.app (op V) m • n = a.val.app (op V) n • m := by
  let c := moduleLineFrameAt M e V h
  obtain ⟨r, rfl⟩ := c.surjective m
  obtain ⟨s, rfl⟩ := c.surjective n
  have hr : c r = r • c 1 := by rw [← map_smul]; simp
  have hs : c s = s • c 1 := by rw [← map_smul]; simp
  change moduleFunctionalAt M a V (c r) • c s = moduleFunctionalAt M a V (c s) • c r
  rw [hr, hs, map_smul, map_smul]
  change (r * (moduleFunctionalAt M a V (c 1))) • (s • c 1) =
    (s * (moduleFunctionalAt M a V (c 1))) • (r • c 1)
  rw [smul_smul, smul_smul]
  congr 1
  calc
    r * (moduleFunctionalAt M a V (c 1)) * s = r * ((moduleFunctionalAt M a V (c 1)) * s) := mul_assoc _ _ _
    _ = r * (s * (moduleFunctionalAt M a V (c 1))) := by rw [ring_comm (op V) _ s]
    _ = (r * s) * (moduleFunctionalAt M a V (c 1)) := (mul_assoc _ _ _).symm
    _ = (s * r) * (moduleFunctionalAt M a V (c 1)) := by rw [ring_comm (op V) r s]
    _ = s * (r * (moduleFunctionalAt M a V (c 1))) := mul_assoc _ _ _
    _ = s * ((moduleFunctionalAt M a V (c 1)) * r) := by rw [ring_comm (op V) r _]
    _ = s * (moduleFunctionalAt M a V (c 1)) * r := (mul_assoc _ _ _).symm

include ring_comm in
/-- In a line sheaf, the two evaluations in `a(m)n = a(n)m` agree globally,
by equality on the actual trivializing cover. -/
theorem moduleLinePairing_comm (a : M ⟶ SheafOfModules.unit R)
    {ι : Type u} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i))
    (V : Opens X) (m n : M.val.obj (op V)) :
    a.val.app (op V) m • n = a.val.app (op V) n • m := by
  let S : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  have hc : V ≤ iSup (fun i => V ⊓ U i) := by
    rw [← inf_iSup_eq, hcover, inf_top_eq]
  apply S.eq_of_locally_eq' (fun i => V ⊓ U i) V
    (fun _ => homOfLE inf_le_left) hc
  intro i
  change M.val.map (homOfLE inf_le_left).op (a.val.app (op V) m • n) =
    M.val.map (homOfLE inf_le_left).op (a.val.app (op V) n • m)
  rw [M.val.map_smul, M.val.map_smul]
  have hm := PresheafOfModules.naturality_apply a.val (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op m
  have hn := PresheafOfModules.naturality_apply a.val (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op n
  change a.val.app (op (V ⊓ U i))
    (M.val.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op m) =
      R.obj.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op (a.val.app (op V) m) at hm
  change a.val.app (op (V ⊓ U i))
    (M.val.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op n) =
      R.obj.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op (a.val.app (op V) n) at hn
  rw [← hm, ← hn]
  exact moduleLinePairing_comm_of_chart M ring_comm a (triv i) _ inf_le_right _ _

/-- The multiplier's left arrow is the original section map followed by the
canonical scalar identification; no comparison morphism is assumed. -/
theorem moduleHomSectionMultiplier_line (a : M ⟶ SheafOfModules.unit R)
    {ι : Type u} (U : ι → Opens X) (hcover : iSup U = ⊤)
    (triv : ∀ i, (SheafOfModules.unit R).over (U i) ≅ M.over (U i)) :
    moduleHomSectionMultiplier M ring_comm a M = a ≫ moduleHomLineScalar M ring_comm := by
  ext V v
  apply moduleHom_ext M M ring_comm V.unop
  intro W h m
  change moduleHomEval M M ring_comm V.unop W h
    ((moduleHomSectionMultiplier M ring_comm a M).val.app V v) m =
      moduleHomEval M M ring_comm V.unop W h
        ((moduleHomLineScalar M ring_comm).val.app V (a.val.app V v)) m
  rw [moduleHomSectionMultiplier_eval, moduleHomLineScalar_eval]
  have ha := PresheafOfModules.naturality_apply a.val (homOfLE h).op v
  change a.val.app (op W) (M.val.map (homOfLE h).op v) =
    R.obj.map (homOfLE h).op (a.val.app V v) at ha
  rw [← ha]
  exact moduleLinePairing_comm M ring_comm a U hcover triv W _ _

/-- The internal-dual section represented by a morphism to the structure sheaf. -/
def moduleHomDualSectionOfMap (a : M ⟶ SheafOfModules.unit R) (V : Opens X) :
    (moduleHomSheaf M (SheafOfModules.unit R) ring_comm).val.obj (op V) :=
  (moduleHomOverEquiv M (SheafOfModules.unit R) ring_comm V).symm (a.over V)

/-- The section corresponding to a sheaf morphism evaluates by that morphism. -/
theorem moduleHomDualSectionOfMap_eval (a : M ⟶ SheafOfModules.unit R)
    (V W : Opens X) (h : W ≤ V) (m : M.val.obj (op W)) :
    moduleHomEval M (SheafOfModules.unit R) ring_comm V W h
      (moduleHomDualSectionOfMap M ring_comm a V) m = a.val.app (op W) m := rfl

/-- Under the canonical tensor-to-Hom map, tensoring with the actual dual
section is precisely the section multiplier. No tensor identity is assumed. -/
theorem moduleHomSectionMultiplier_tensor (a : M ⟶ SheafOfModules.unit R)
    (F : SheafOfModules.{u} R) (V : Opens X) (v : F.val.obj (op V)) :
    (lineSheafTensorEval M F ring_comm).val.app (op V)
      (moduleTensorPure F (moduleHomSheaf M (SheafOfModules.unit R) ring_comm)
        ring_comm (op V) v (moduleHomDualSectionOfMap M ring_comm a V)) =
      (moduleHomSectionMultiplier M ring_comm a F).val.app (op V) v := by
  apply moduleHom_ext M F ring_comm V
  intro W h m
  rw [lineSheafTensorEval_pure, moduleHomDualSectionOfMap_eval,
    moduleHomSectionMultiplier_eval]
  rfl

end Normalizer
