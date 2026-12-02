import Normalizer.SmallPoleDivisors
import Normalizer.CurveMapExistence
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! A common subline of a line bundle and the structure sheaf on a smooth curve. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {X : Scheme.{u}} (L : X.Modules)
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "P" => (O ⊞ L : X.Modules)
private abbrev first : P ⟶ O := biprod.fst
private abbrev second : P ⟶ L := biprod.snd

private def pair {U : X.Opens} (a : Γ(X, U)) (b : Γ(L, U)) : Γ(P, U) :=
  (biprod.inl : O ⟶ P).app U a + (biprod.inr : L ⟶ P).app U b

private theorem first_pair {U : X.Opens} (a : Γ(X, U)) (b : Γ(L, U)) :
    (first L).app U (pair L a b) = a := by
  dsimp only [pair]
  rw [map_add]
  change ((((biprod.inl : O ⟶ P) ≫ (first L)).val.app (op U)) a) + ((((biprod.inr : L ⟶ P) ≫ (first L)).val.app (op U)) b) = _
  simp [first]
  rfl

private theorem second_pair {U : X.Opens} (a : Γ(X, U)) (b : Γ(L, U)) :
    (second L).app U (pair L a b) = b := by
  dsimp only [pair]
  rw [map_add]
  change ((((biprod.inl : O ⟶ P) ≫ (second L)).val.app (op U)) a) + ((((biprod.inr : L ⟶ P) ≫ (second L)).val.app (op U)) b) = _
  simp [second]
  exact zero_add b

private theorem pair_components {U : X.Opens} (z : Γ(P, U)) :
    pair L ((first L).app U z) ((second L).app U z) = z := by
  have h := congrArg (fun f : P ⟶ P => f.app U z) (biprod.total (X := O) (Y := L))
  exact h

private theorem components_ext {V : X.Opens} {z t : Γ(P, V)}
    (h₁ : (first L).app V z = (first L).app V t)
    (h₂ : (second L).app V z = (second L).app V t) : z = t :=
  (pair_components L z).symm.trans
    ((congrArg₂ (fun a b => pair L a b) h₁ h₂).trans (pair_components L t))

variable [IsIntegral X]

/-- Around any point on a smooth integral curve, either a prescribed rational
function or its reciprocal is represented by a regular function on the chart. -/
theorem smoothCurve_fraction_or_inverse_regular {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [Smooth p] (dimX : topologicalKrullDim X ≤ 1)
    (f : X.functionField) {T : X.Opens} (x : X) (hx : x ∈ T) :
    ∃ (U : X.Opens) (_ : U ≤ T) (h : x ∈ U) (a : Γ(X, U)),
      let g := X.presheaf.germ U (genericPoint X) ((genericPoint_specializes x).mem_open U.isOpen h)
      g a = f ∨ g a = f⁻¹ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have := smoothCurve_stalk_isIntegrallyClosed p dimX x
  have := normalCurve_stalk_valuationRing dimX x
  have lift (z : X.functionField) (hz : IsLocalization.IsInteger (X.presheaf.stalk x) z) :
      ∃ (U : X.Opens) (_ : U ≤ T) (h : x ∈ U) (a : Γ(X, U)),
        X.presheaf.germ U (genericPoint X) ((genericPoint_specializes x).mem_open U.isOpen h) a = z := by
    obtain ⟨b, rfl⟩ := hz
    obtain ⟨U, hU, hxU, a, rfl⟩ := X.presheaf.exists_le_germ_eq b hx
    let : Nonempty U := ⟨⟨x, hxU⟩⟩
    exact ⟨U, hU, hxU, a, (X.algebraMap_germ_eq_germToFunctionField hxU a).symm⟩
  rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x) f with h | h
  · obtain ⟨U, hU, hxU, a, ha⟩ := lift f h
    exact ⟨U, hU, hxU, a, Or.inl ha⟩
  · obtain ⟨U, hU, hxU, a, ha⟩ := lift f⁻¹ h
    exact ⟨U, hU, hxU, a, Or.inr ha⟩

private def graphPresheaf (v : L.presheaf.stalk (genericPoint X)) : (P).val.Submodule where
  obj U := {
    carrier := {z | ∀ h : (genericPoint X) ∈ U.unop,
      L.presheaf.germ U.unop (genericPoint X) h ((second L).app U.unop z) =
        X.presheaf.germ U.unop (genericPoint X) h ((first L).app U.unop z) • v}
    zero_mem' := by intro h; simp only [map_zero, zero_smul]
    add_mem' := by intro a b ha hb h; simp only [map_add, ha h, hb h, add_smul]
    smul_mem' := by
      intro r a ha h
      rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, schemeModule_germ_smul,
        ha h, smul_smul]
      exact congrArg (fun z : X.functionField => z • v) (map_mul _ _ _).symm }
  map := by
    intro U W f z hz h
    change L.presheaf.germ W.unop (genericPoint X) h ((second L).val.app W ((P).val.map f z)) =
      X.presheaf.germ W.unop (genericPoint X) h ((first L).val.app W ((P).val.map f z)) • v
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
    exact (L.presheaf.germ_res_apply f.unop (genericPoint X) h _).trans
      ((hz (f.unop.le h)).trans (congrArg (fun z : X.functionField => z • v)
        (X.presheaf.germ_res_apply f.unop (genericPoint X) h _)).symm)

/-- The graph of a generic section inside the direct sum of the structure sheaf
and the given line. Its definition makes sense even outside the section's regular locus. -/
def schemeRationalSectionGraph (v : L.presheaf.stalk (genericPoint X)) : (P).Submodule where
  toSubmodule := graphPresheaf L v
  isSheaf := by
    intro U z hz h
    obtain ⟨W, f, hf, hw⟩ := hz (genericPoint X) h
    have H := hf hw
    change L.presheaf.germ W (genericPoint X) hw ((second L).val.app _ ((P).val.map f.op z)) =
      X.presheaf.germ W (genericPoint X) hw ((first L).val.app _ ((P).val.map f.op z)) • v at H
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply] at H
    exact (L.presheaf.germ_res_apply f (genericPoint X) hw _).symm.trans
      (H.trans (congrArg (fun z : X.functionField => z • v) (X.presheaf.germ_res_apply f (genericPoint X) hw _)))

variable (v : L.presheaf.stalk (genericPoint X))

private theorem ring_ext_generic {V : X.Opens} {a b : Γ(X, V)}
    (h : ∀ hη : (genericPoint X) ∈ V, X.presheaf.germ V (genericPoint X) hη a = X.presheaf.germ V (genericPoint X) hη b) : a = b := by
  by_cases hx : ∃ x : X, x ∈ V
  · obtain ⟨x, hx⟩ := hx
    let hη := (genericPoint_specializes x).mem_open V.isOpen hx
    exact (germ_injective_of_isIntegral X (genericPoint X) hη) (h hη)
  · have he : V = ⊥ := le_antisymm (by intro x hxV; exact False.elim (hx ⟨x, hxV⟩)) bot_le
    subst V
    exact Subsingleton.elim _ _

private abbrev frameCoord {T : X.Opens} (e : (O).over T ≅ L.over T) (h : (genericPoint X) ∈ T) :=
  (schemeLocalStalkEquiv e.symm (genericPoint X) h).trans (schemeUnitStalkEquiv (genericPoint X))

private theorem frameCoord_germ {T V : X.Opens} (e : (O).over T ≅ L.over T) (h : V ≤ T)
    (g : (genericPoint X) ∈ V) (b : Γ(L, V)) :
    frameCoord L e (h g) (L.presheaf.germ V (genericPoint X) g b) =
      X.presheaf.germ V (genericPoint X) g ((moduleLineFrameAt L e V h).symm b) := by
  change schemeUnitStalkEquiv (genericPoint X) (schemeLocalStalkEquiv e.symm (genericPoint X) (h g) _) = _
  rw [schemeLocalStalkEquiv_germ _ (genericPoint X) (h g) V h g, schemeUnitStalkEquiv_germ]
  rfl

private theorem line_ext_generic (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ L.over U))
    {V : X.Opens} {s t : Γ(L, V)}
    (h : ∀ hη : (genericPoint X) ∈ V, L.presheaf.germ V (genericPoint X) hη s = L.presheaf.germ V (genericPoint X) hη t) : s = t := by
  apply TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ V
  intro x hx
  obtain ⟨T, hxT, ⟨e⟩⟩ := charts x
  let W := V ⊓ T
  have hxW : x ∈ W := ⟨hx, hxT⟩
  let r := L.presheaf.map (homOfLE (show W ≤ V from inf_le_left)).op
  have he : r s = r t := by
    apply (moduleLineFrameAt L e W inf_le_right).symm.injective
    apply ring_ext_generic
    intro g
    rw [← frameCoord_germ L e inf_le_right g, ← frameCoord_germ L e inf_le_right g]
    apply congrArg
    exact (L.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint X) g s).trans
      ((h g.1).trans (L.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint X) g t).symm)
  simpa only [r, TopCat.Presheaf.germ_res_apply] using congrArg (L.presheaf.germ W x hxW) he

private theorem graph_fst_inj (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ L.over U))
    (V : X.Opens) : Function.Injective (fun z : (schemeRationalSectionGraph L v).obj (op V) => (first L).app V z.val) := by
  intro z t h
  apply Subtype.ext
  apply components_ext L h
  apply line_ext_generic L charts
  intro g
  exact (z.property g).trans ((congrArg (fun a : Γ(X, V) => X.presheaf.germ V (genericPoint X) g a • v) h).trans
      (t.property g).symm)

private theorem graph_snd_inj (hv : v ≠ 0) (V : X.Opens) :
    Function.Injective (fun z : (schemeRationalSectionGraph L v).obj (op V) => (second L).app V z.val) := by
  intro z t h
  apply Subtype.ext
  apply components_ext L (h₂ := h)
  apply ring_ext_generic
  intro g
  apply (smul_left_injective X.functionField hv)
  exact (z.property g).symm.trans ((congrArg (L.presheaf.germ V (genericPoint X) g) h).trans (t.property g))

private theorem graph_mem_iff_coord {T V : X.Opens} (e : (O).over T ≅ L.over T)
    (h : V ≤ T) (z : Γ(P, V)) :
    z ∈ (schemeRationalSectionGraph L v).obj (op V) ↔
      ∀ g : genericPoint X ∈ V,
        X.presheaf.germ V (genericPoint X) g
          ((moduleLineFrameAt L e V h).symm ((second L).app V z)) =
          X.presheaf.germ V (genericPoint X) g ((first L).app V z) * frameCoord L e (h g) v := by
  constructor
  · intro hz g
    rw [← frameCoord_germ L e h g, hz g, map_smul, smul_eq_mul]
  · intro hz g
    apply (frameCoord L e (h g)).injective
    rw [frameCoord_germ, map_smul, smul_eq_mul, hz g]

omit [IsIntegral X] in
private def chartIsoOfBijective {A B : X.Modules} (f : A ⟶ B) (U : X.Opens)
    (h : ∀ (V : X.Opens), V ≤ U → Function.Bijective (f.app V)) : A.over U ≅ B.over U := by
  apply (SheafOfModules.fullyFaithfulForget (X.ringCatSheaf.over U)).preimageIso
  refine PresheafOfModules.isoMk (fun V => (LinearEquiv.ofBijective
    (f.val.app (op V.unop.left)).hom (h V.unop.left V.unop.hom.le)).toModuleIso) ?_
  intro V W g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact PresheafOfModules.naturality_apply f.val g.unop.left.op t

private abbrev graph₁ := (schemeRationalSectionGraph L v).ι ≫ first L
private abbrev graph₂ := (schemeRationalSectionGraph L v).ι ≫ second L

private theorem graph_regular_chart {T U : X.Opens} (hU : U ≤ T) (gU : genericPoint X ∈ U)
    (e : (O).over T ≅ L.over T) (d : Γ(X, U))
    (hd : X.presheaf.germ U (genericPoint X) gU d = frameCoord L e (hU gU) v)
    (charts : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty ((O).over W ≅ L.over W)) :
    Nonempty ((O).over U ≅ (schemeRationalSectionGraph L v).toSheafOfModules.over U) := by
  apply Nonempty.intro
  apply Iso.symm
  apply chartIsoOfBijective (graph₁ L v)
  intro V hV
  refine ⟨graph_fst_inj L v charts V, ?_⟩
  intro a
  let b := moduleLineFrameAt L e V (hV.trans hU)
    ((show Γ(X, V) from a) * X.presheaf.map (homOfLE hV).op d)
  refine ⟨⟨pair L a b, ?_⟩, first_pair L a b⟩
  apply (graph_mem_iff_coord L v e (hV.trans hU) _).2
  intro g
  simp only [first_pair, second_pair, b, LinearEquiv.symm_apply_apply,
    map_mul, TopCat.Presheaf.germ_res_apply]
  rw [hd]

private theorem graph_inverse_chart {T U : X.Opens} (hU : U ≤ T) (gU : genericPoint X ∈ U)
    (e : (O).over T ≅ L.over T) (d : Γ(X, U)) (hv : v ≠ 0)
    (hd : X.presheaf.germ U (genericPoint X) gU d = (frameCoord L e (hU gU) v)⁻¹) :
    Nonempty ((O).over U ≅ (schemeRationalSectionGraph L v).toSheafOfModules.over U) := by
  apply Nonempty.intro
  refine schemeLineChartRestrict hU e ≪≫ Iso.symm (chartIsoOfBijective (graph₂ L v) U ?_)
  intro V hV
  refine ⟨graph_snd_inj L v hv V, ?_⟩
  intro b
  let a : Γ(X, V) := (show Γ(X, V) from (moduleLineFrameAt L e V (hV.trans hU)).symm b) *
    X.presheaf.map (homOfLE hV).op d
  refine ⟨⟨pair L a b, ?_⟩, second_pair L a b⟩
  apply (graph_mem_iff_coord L v e (hV.trans hU) _).2
  intro g
  have hc := (frameCoord L e (hU gU)).map_ne_zero_iff.mpr hv
  simp only [first_pair, second_pair, a, map_mul, TopCat.Presheaf.germ_res_apply]
  rw [hd, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- The graph of any nonzero rational section on a smooth integral curve is a
line bundle. Its two projections are monomorphisms even where the section has
a zero or a pole. -/
theorem smoothCurve_rationalSectionGraph_subline {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [Smooth p] (dimX : topologicalKrullDim X ≤ 1)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ L.over U))
    (hv : v ≠ 0) :
    Mono ((schemeRationalSectionGraph L v).ι ≫ (biprod.fst : P ⟶ O)) ∧
    Mono ((schemeRationalSectionGraph L v).ι ≫ (biprod.snd : P ⟶ L)) ∧
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((O).over U ≅ (schemeRationalSectionGraph L v).toSheafOfModules.over U) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
    exact PresheafOfModules.mono_of_injective (fun {V} => graph_fst_inj L v charts V.unop)
  · apply (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
    exact PresheafOfModules.mono_of_injective (fun {V} => graph_snd_inj L v hv V.unop)
  · intro x
    obtain ⟨T, hxT, ⟨e⟩⟩ := charts x
    have gT := (genericPoint_specializes x).mem_open T.isOpen hxT
    obtain ⟨U, hU, hxU, d, hd | hd⟩ :=
      smoothCurve_fraction_or_inverse_regular p dimX (frameCoord L e gT v) x hxT
    · exact ⟨U, hxU, graph_regular_chart L v hU _ e d hd charts⟩
    · exact ⟨U, hxU, graph_inverse_chart L v hU _ e d hv hd⟩

/-- Clearing a local section's poles by a common subline. Over its domain
the denominator has a section mapping to one, and the numerator is the
product of the denominator with the original section on every subopen. -/
theorem smoothCurve_localSection_denominator {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [Smooth p] (dimX : topologicalKrullDim X ≤ 1)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ L.over U))
    {W : X.Opens} (z : Γ(L, W)) (hz : z ≠ 0) :
    ∃ (A : X.Modules) (i : A ⟶ O) (j : A ⟶ L),
      (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ A.over U)) ∧
      (∃ a : Γ(A, W), i.app W a = (1 : Γ(X,W))) ∧
      ∀ (V : X.Opens) (h : V ≤ W) (a : Γ(A,V)),
        j.app V a = (show Γ(X,V) from i.app V a) • L.val.map (homOfLE h).op z := by
  have g : genericPoint X ∈ W := by
    by_contra hg
    exact hz (line_ext_generic L charts (fun h => (hg h).elim))
  let v := L.presheaf.germ W (genericPoint X) g z
  have hv : v ≠ 0 := by
    intro h
    apply hz
    apply line_ext_generic L charts
    intro _
    simpa only [map_zero] using h
  let G := schemeRationalSectionGraph L v
  let i : G.toSheafOfModules ⟶ (O : X.Modules) := graph₁ L v
  let j : G.toSheafOfModules ⟶ L := graph₂ L v
  refine ⟨G.toSheafOfModules, i, j, (smoothCurve_rationalSectionGraph_subline L v p dimX charts hv).2.2, ?_, ?_⟩
  · refine ⟨⟨pair L 1 z, ?_⟩, first_pair L 1 z⟩
    intro _
    simp only [first_pair, second_pair, map_one, one_smul, v]
  · intro V h a
    apply line_ext_generic L charts
    intro t
    have ha := a.property t
    change L.presheaf.germ V (genericPoint X) t (j.val.app (op V) a) =
      X.presheaf.germ V (genericPoint X) t (i.val.app (op V) a) • v at ha
    rw [schemeModule_germ_smul]
    exact ha.trans (congrArg (fun b => X.presheaf.germ V (genericPoint X) t (i.val.app (op V) a) • b)
      (L.presheaf.germ_res_apply (homOfLE h) (genericPoint X) t z).symm)

/-- An arbitrary line bundle and the structure sheaf on a smooth integral
curve contain a common line bundle. No global section of the original line
is required. -/
theorem smoothCurve_exists_common_subline {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [Smooth p] (dimX : topologicalKrullDim X ≤ 1)
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ L.over U)) :
    ∃ (A : X.Modules) (i : A ⟶ O) (j : A ⟶ L),
      Mono i ∧ Mono j ∧ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((O).over U ≅ A.over U) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := charts (genericPoint X)
  let c := frameCoord L e hT
  let w := c.symm 1
  have hw : w ≠ 0 := (c.symm.map_ne_zero_iff).mpr one_ne_zero
  exact ⟨_, _, _, smoothCurve_rationalSectionGraph_subline L w p dimX charts hw⟩

end Normalizer
