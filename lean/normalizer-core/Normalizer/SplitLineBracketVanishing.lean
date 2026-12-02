import Normalizer.FullFlagBracketVanishing

/-! Base-point conditions on the four coefficient sheaves of a split
quotient imply vanishing of its projected bracket on the actual stalk. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  HasBinaryBiproducts.of_hasBinaryProducts
universe u
variable {X : Scheme.{u}}
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- The coefficient sheaf for the bracket block with source A and target B. -/
abbrev schemeBracketCoefficientSheaf (M A B : X.Modules) : X.Modules :=
  moduleHomSheaf A (moduleHomSheaf M B rc) rc

/-- Every global section has germ divisible by the indicated local scalar. -/
def schemeSectionsDivisibleAt (x : X) (d : X.presheaf.stalk x) (F : X.Modules) : Prop :=
  ∀ s : Γ(F, ⊤), ∃ w : F.presheaf.stalk x, F.presheaf.germ ⊤ x trivial s = d • w

/-- Isomorphic sheaves have the same divisibility condition on global sections. -/
theorem schemeSectionsDivisibleAt_of_iso (x : X) (d : X.presheaf.stalk x) {F G : X.Modules}
    (e : F ≅ G) (h : schemeSectionsDivisibleAt x d F) : schemeSectionsDivisibleAt x d G := by
  intro s
  obtain ⟨w, hw⟩ := h (e.inv.app ⊤ s)
  refine ⟨schemeModuleStalkMap e.hom x w, ?_⟩
  have he : e.hom.app ⊤ (e.inv.app ⊤ s) = s :=
    congrArg (fun f : G ⟶ G => f.app ⊤ s) e.inv_hom_id
  rw [← he, ← schemeModuleStalkMap_germ, hw, map_smul]

/-- One nonzero section suffices to test the base-point condition in a
one-dimensional section space. -/
theorem schemeSectionsDivisibleAt_of_finrank_one {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (x : X) (d : X.presheaf.stalk x) (F : X.Modules) (s : Γ(F, ⊤)) (hs : s ≠ 0)
    (hd : letI := schemeGlobalSectionsModuleOfMorphism p F; Module.finrank k Γ(F, ⊤) = 1)
    (h : ∃ w : F.presheaf.stalk x, F.presheaf.germ ⊤ x trivial s = d • w) :
    schemeSectionsDivisibleAt x d F := by
  let := schemeGlobalSectionsModuleOfMorphism p F
  obtain ⟨w, hw⟩ := h
  intro a
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hs a
  let r := X.presheaf.germ ⊤ x trivial (schemeConstantMap p c)
  refine ⟨r • w, ?_⟩
  change F.presheaf.germ ⊤ x trivial (schemeConstantMap p c • s) = _
  rw [schemeModule_germ_smul, hw, smul_comm]

/-- Divisibility of a local equation for a generating section gives the
base-point condition for the whole one-dimensional section space. -/
theorem schemeSectionsDivisibleAt_of_generator_localEquation {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (x : X) (d : X.presheaf.stalk x) (F : X.Modules) (s : Γ(F, ⊤)) (hs : s ≠ 0)
    (hd : letI := schemeGlobalSectionsModuleOfMorphism p F; Module.finrank k Γ(F, ⊤) = 1)
    {U : X.Opens} (e : (SheafOfModules.unit X.ringCatSheaf).over U ≅ F.over U) (hx : x ∈ U)
    (h : d ∣ X.presheaf.germ U x hx (sectionLocalEquation F s e U le_rfl)) :
    schemeSectionsDivisibleAt x d F := by
  obtain ⟨c, hc⟩ := h
  apply schemeSectionsDivisibleAt_of_finrank_one p x d F s hs hd
  let v := e.hom.val.app (op (Over.mk (homOfLE (le_rfl : U ≤ U)))) (1 : Γ(X, U))
  refine ⟨c • F.presheaf.germ U x hx v, ?_⟩
  have hres := F.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx s
  rw [← hres, ← sectionLocalEquation_smul_frame F s e U le_rfl, schemeModule_germ_smul, hc, mul_smul]

private def evalOver (A B : X.Modules) (V : X.Opens) (a : Γ(A, V)) :
    (moduleHomSheaf A B rc).over V ⟶ B.over V := by
  let φ (W : X.Opens) (h : W ≤ V) :
      (moduleHomSheaf A B rc).val.obj (op W) →ₗ[X.ringCatSheaf.obj.obj (op W)] B.val.obj (op W) :=
    { toFun := fun f => moduleHomEval A B rc W W le_rfl f (A.val.map (homOfLE h).op a)
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => by
        rw [moduleHomEval_smul]
        change X.ringCatSheaf.obj.map (𝟙 (op W)) r • _ = _
        simp }
  refine ⟨{ app := fun W => ModuleCat.ofHom (φ W.unop.left (leOfHom W.unop.hom))
            naturality := ?_ }⟩
  intro W Z h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let l := leOfHom h.unop.left
  let j := leOfHom W.unop.hom
  change moduleHomEval A B rc Z.unop.left Z.unop.left le_rfl
    ((moduleHomSheaf A B rc).val.map (homOfLE l).op f) (A.val.map (homOfLE (l.trans j)).op a) =
    B.val.map (homOfLE l).op (moduleHomEval A B rc W.unop.left W.unop.left le_rfl f
      (A.val.map (homOfLE j).op a))
  rw [moduleHom_restrict, moduleHomEval_natural, ← A.val.map_comp_apply]
  rfl

private def germDivisible (F : X.Modules) (x : X) (d : X.presheaf.stalk x)
    {V : X.Opens} (hx : x ∈ V) (a : Γ(F, V)) : Prop :=
  ∃ b : F.presheaf.stalk x, F.presheaf.germ V x hx a = d • b

private theorem germDivisible_eval {A B : X.Modules} (x : X) (d : X.presheaf.stalk x)
    (V : X.Opens) (hx : x ∈ V) (f : Γ(moduleHomSheaf A B rc, V)) (a : Γ(A, V))
    (h : germDivisible (moduleHomSheaf A B rc) x d hx f) :
    germDivisible B x d hx (moduleHomEval A B rc V V le_rfl f a) := by
  obtain ⟨w, hw⟩ := h
  let l := schemeLocalStalkMap (evalOver A B V a) x hx
  refine ⟨l w, ?_⟩
  have he := schemeLocalStalkMap_germ (evalOver A B V a) x hx V le_rfl hx f
  have hid : A.val.map (𝟙 (op V)) a = a := by simp
  change l ((Scheme.Modules.presheaf (moduleHomSheaf A B rc)).germ V x hx f) =
    B.presheaf.germ V x hx (moduleHomEval A B rc V V le_rfl f (A.val.map (𝟙 (op V)) a)) at he
  rw [hid] at he
  rw [← he, hw, map_smul]

private theorem germDivisible_sum {F : X.Modules} {ι : Type u} [Fintype ι]
    (x : X) (d : X.presheaf.stalk x) {V : X.Opens} (hx : x ∈ V) (z : ι → Γ(F, V))
    (h : ∀ i, germDivisible F x d hx (z i)) : germDivisible F x d hx (∑ i, z i) := by
  choose w hw using h
  exact ⟨∑ i, w i, by rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl (fun i _ => hw i)⟩

private theorem germDivisible_map {A B : X.Modules} (f : A ⟶ B) (x : X) (d : X.presheaf.stalk x)
    {V : X.Opens} (hx : x ∈ V) {a : Γ(A, V)} (h : germDivisible A x d hx a) :
    germDivisible B x d hx (f.app V a) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨schemeModuleStalkMap f x w, by rw [← schemeModuleStalkMap_germ, hw, map_smul]⟩

private theorem coefficient_apply_divisible (M A B : X.Modules) (x : X) (d : X.presheaf.stalk x)
    (hc : schemeSectionsDivisibleAt x d (schemeBracketCoefficientSheaf M A B))
    (f : A ⟶ moduleHomSheaf M B rc) (V : X.Opens) (hx : x ∈ V) (a : Γ(A, V)) (m : Γ(M, V)) :
    germDivisible B x d hx (moduleHomEval M B rc V V le_rfl (f.app V a) m) := by
  let F := schemeBracketCoefficientSheaf M A B
  let s : Γ(F, ⊤) := (moduleHomOverEquiv A (moduleHomSheaf M B rc) rc ⊤).symm (f.over ⊤)
  let v : Γ(F, V) := F.presheaf.map (homOfLE le_top).op s
  have hv : germDivisible F x d hx v := by
    obtain ⟨w, hw⟩ := hc s
    exact ⟨w, (F.presheaf.germ_res_apply (homOfLE le_top) x hx s).trans hw⟩
  have ha := germDivisible_eval x d V hx v a hv
  have he : moduleHomEval A (moduleHomSheaf M B rc) rc V V le_rfl v a = f.app V a := by
    change moduleHomEval A (moduleHomSheaf M B rc) rc V V le_rfl
      (F.val.map (homOfLE le_top).op s) a = _
    rw [moduleHom_restrict]
    rfl
  rw [he] at ha
  exact germDivisible_eval x d V hx _ m ha


private theorem blockSum_divisible {τ : Type u} [Fintype τ] (M G : X.Modules) (P : τ → X.Modules)
    (inc : ∀ i, P i ⟶ G) (proj : ∀ i, G ⟶ P i) (total : ∑ i, proj i ≫ inc i = 𝟙 G)
    (β : G ⟶ moduleHomSheaf M G rc) (x : X) (d : X.presheaf.stalk x)
    (hc : ∀ i j, schemeSectionsDivisibleAt x d (schemeBracketCoefficientSheaf M (P i) (P j)))
    (V : X.Opens) (hx : x ∈ V) (a : Γ(G, V)) (m : Γ(M, V)) :
    germDivisible G x d hx (moduleHomEval M G rc V V le_rfl (β.app V a) m) := by
  classical
  have expand (v : Γ(G, V)) : ∑ i, (inc i).app V ((proj i).app V v) = v := by
    let ev : (G ⟶ G) →+ Γ(G, V) :=
      { toFun := fun f => f.app V v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact (map_sum ev _ _).symm.trans (congrArg ev total)
  let L : Γ(G, V) →+ Γ(G, V) :=
    { toFun := fun v => moduleHomEval M G rc V V le_rfl (β.app V v) m
      map_zero' := by rw [map_zero, moduleHomEval_zero]; rfl
      map_add' := by intro y z; rw [map_add, moduleHomEval_add]; rfl }
  have col (j : τ) : germDivisible (P j) x d hx ((proj j).app V (L a)) := by
    let L' := ((proj j).app V).hom.comp L
    change germDivisible (P j) x d hx (L' a)
    rw [← expand a, map_sum]
    apply germDivisible_sum
    intro i
    let f := inc i ≫ β ≫ moduleHomPost M rc (proj j)
    exact coefficient_apply_divisible M (P i) (P j) x d (hc i j) f V hx ((proj i).app V a) m
  change germDivisible G x d hx (L a)
  rw [← expand (L a)]
  exact germDivisible_sum x d hx _ fun j => germDivisible_map (inc j) x d hx (col j)

section Split
variable (J : X.Modules) {ι : Type u} [Fintype ι]
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "T" => schemeTrivialBundle X ι

private def splitSummand : Option ι → X.Modules
  | none => J
  | some _ => O

private def splitInclusion {G : X.Modules} (e : G ≅ J ⊞ T) :
    (o : Option ι) → splitSummand J o ⟶ G
  | none => biprod.inl ≫ e.inv
  | some i => biproduct.ι (fun _ : ι => O) i ≫ biprod.inr ≫ e.inv

private def splitProjection {G : X.Modules} (e : G ≅ J ⊞ T) :
    (o : Option ι) → G ⟶ splitSummand J o
  | none => e.hom ≫ biprod.fst
  | some i => e.hom ≫ biprod.snd ≫ biproduct.π (fun _ : ι => O) i

private theorem split_total {G : X.Modules} (e : G ≅ J ⊞ T) :
    ∑ i, splitProjection J e i ≫ splitInclusion J e i = 𝟙 G := by
  classical
  let summands : ι → X.Modules := fun _ => O
  have ht : ∑ j, biproduct.π summands j ≫ biproduct.ι summands j = 𝟙 (⨁ summands) :=
    IsBilimit.total (biproduct.isBilimit summands)
  have hb := biprod.total (X := J) (Y := schemeTrivialBundle X ι)
  calc
    _ = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫
        (∑ i : ι, biproduct.π summands i ≫ biproduct.ι summands i) ≫ biprod.inr) ≫ e.inv := by
      simp only [Fintype.sum_option, splitProjection, splitInclusion, Preadditive.comp_add,
        Preadditive.add_comp, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rfl
    _ = _ := by rw [ht, Category.id_comp, hb, Category.id_comp, e.hom_inv_id]

end Split

/-- The four coefficient sheaves of a quotient split as one distinguished
summand and any finite number of copies of the unit. -/
def schemeSplitBracketCoefficientsDivisible (M J : X.Modules) (x : X) (d : X.presheaf.stalk x) : Prop :=
  let unit := SheafOfModules.unit X.ringCatSheaf
  schemeSectionsDivisibleAt x d (schemeBracketCoefficientSheaf M J J) ∧
  schemeSectionsDivisibleAt x d (schemeBracketCoefficientSheaf M J unit) ∧
  schemeSectionsDivisibleAt x d (schemeBracketCoefficientSheaf M unit J) ∧
  schemeSectionsDivisibleAt x d (schemeBracketCoefficientSheaf M unit unit)

variable (E : X.Modules) (I : E.Submodule)
  (br : ∀ V : X.Opens, Γ(E, V) →ₗ[Γ(X, V)] Γ(E, V) →ₗ[Γ(X, V)] Γ(E, V))
  (res : ∀ (U V : X.Opens) (h : U ≤ V) (a b : Γ(E, V)),
    E.presheaf.map (homOfLE h).op (br V a b) =
      br U (E.presheaf.map (homOfLE h).op a) (E.presheaf.map (homOfLE h).op b))
  (skew : ∀ V (a b : Γ(E, V)), br V a b = -br V b a)
  (ab : ∀ V (a b : Γ(E, V)), a ∈ I.obj (op V) → b ∈ I.obj (op V) → br V a b = 0)
local notation "G" => ambientQuotientSheaf E I
local notation "M" => I.toSheafOfModules

include skew ab in
/-- If the four coefficient sheaves have a common base point modulo d, the
bracket of every vector of the line stalk with every ambient stalk vector
is divisible by d in the actual quotient. -/
theorem ambientLineBracket_stalk_divisible_of_splitLine (J : X.Modules) {ι : Type u} [Fintype ι]
    (triv : G ≅ J ⊞ schemeTrivialBundle X ι) (x : X) (d : X.presheaf.stalk x)
    (hc : schemeSplitBracketCoefficientsDivisible M J x d)
    (m : (Scheme.Modules.presheaf M).stalk x) (u : E.presheaf.stalk x) :
    ∃ w : (Scheme.Modules.presheaf G).stalk x, schemeModuleStalkMap (ambientQuotientProjection E I) x
      (schemeModuleStalkBilinear E br res x (schemeModuleStalkMap I.ι x m) u) = d • w := by
  classical
  let π := ambientQuotientProjection E I
  let action := fun (V : X.Opensᵒᵖ) (z : E.val.obj V) => br V.unop z
  have hres {V W : X.Opensᵒᵖ} (f : V ⟶ W) (a b : E.val.obj V) :
      E.val.map f (action V a b) = action W (E.val.map f a) (E.val.map f b) :=
    res _ _ (leOfHom f.unop) a b
  let β := ambientQuotientBracketMap E I action hres (fun V a b => skew V.unop b a) rc
    (fun V a b ha hb => ab V.unop b a hb ha)
  have blocks (i j : Option ι) : schemeSectionsDivisibleAt x d
      (schemeBracketCoefficientSheaf M (splitSummand J i) (splitSummand J j)) := by
    cases i <;> cases j
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  obtain ⟨W, hxW, m', rfl⟩ := (Scheme.Modules.presheaf M).exists_germ_eq m
  obtain ⟨V, h, hxV, u', rfl⟩ := E.presheaf.exists_le_germ_eq u hxW
  let mV := (Scheme.Modules.presheaf M).map (homOfLE h).op m'
  have hm : (Scheme.Modules.presheaf M).germ V x hxV mV = (Scheme.Modules.presheaf M).germ W x hxW m' :=
    (Scheme.Modules.presheaf M).germ_res_apply (homOfLE h) x hxV m'
  rw [← hm, schemeModuleStalkMap_germ, schemeModuleStalkBilinear_germ, schemeModuleStalkMap_germ]
  have he := ambientQuotientBracketMap_apply E I action hres (fun V a b => skew V.unop b a) rc
    (fun V a b ha hb => ab V.unop b a hb ha) V V le_rfl u' mV
  change moduleHomEval M G rc V V le_rfl (β.val.app (op V) (π.val.app (op V) u')) mV =
    π.val.app (op V) (br V mV.val (E.val.map (𝟙 (op V)) u')) at he
  have he' : moduleHomEval M G rc V V le_rfl (β.val.app (op V) (π.val.app (op V) u')) mV =
      π.val.app (op V) (br V mV.val u') := by simpa using he
  change germDivisible G x d hxV (π.val.app (op V) (br V mV.val u'))
  rw [← he']
  exact blockSum_divisible M G _ _ _ (split_total J triv) β x d blocks V hxV (π.val.app (op V) u') mV

end Normalizer
