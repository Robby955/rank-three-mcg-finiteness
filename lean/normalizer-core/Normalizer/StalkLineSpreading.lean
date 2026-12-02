import Normalizer.LocalFrameStalk

/-! Spreading a stalk generator to a line frame in the presence of finitely
many local sections which generate the nearby stalks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}} (N : X.Modules) {U : X.Opens} (b : Γ(N, U))

private def sectionValue {V : X.Opens} (h : V ≤ U) : Γ(X, V) →ₗ[Γ(X, V)] Γ(N, V) :=
  LinearMap.toSpanSingleton _ _ (N.presheaf.map (homOfLE h).op b)

private theorem sectionValue_restrict {V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(X, V)) :
    N.presheaf.map (homOfLE k).op (sectionValue N b h a) =
      sectionValue N b (k.trans h) (X.presheaf.map (homOfLE k).op a) := by
  change N.presheaf.map (homOfLE k).op (a • N.presheaf.map (homOfLE h).op b) =
    X.presheaf.map (homOfLE k).op a • N.presheaf.map (homOfLE (k.trans h)).op b
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun z : Γ(N, W) => X.presheaf.map (homOfLE k).op a • z)
    (N.val.map_comp_apply (homOfLE h).op (homOfLE k).op b).symm

private theorem sectionValue_germ {V : X.Opens} (h : V ≤ U) (y : X) (hy : y ∈ V) (a : Γ(X, V)) :
    N.presheaf.germ V y hy (sectionValue N b h a) = X.presheaf.germ V y hy a • N.presheaf.germ U y (h hy) b := by
  change N.presheaf.germ V y hy (a • N.presheaf.map _ b) = _
  rw [schemeModule_germ_smul, TopCat.Presheaf.germ_res_apply]

private theorem exists_local_factor {V : X.Opens} (h : V ≤ U) (s : Γ(N, V)) (x : X) (hx : x ∈ V)
    (hs : ∃ d : X.presheaf.stalk x, d • N.presheaf.germ U x (h hx) b = N.presheaf.germ V x hx s) :
    ∃ (W : X.Opens) (_ : x ∈ W) (k : W ≤ V) (a : Γ(X, W)),
      sectionValue N b (k.trans h) a = N.presheaf.map (homOfLE k).op s := by
  obtain ⟨d, hd⟩ := hs
  obtain ⟨T, ht, hxT, a, rfl⟩ := X.presheaf.exists_le_germ_eq d hx
  have hg := (sectionValue_germ N b (ht.trans h) x hxT a).trans hd
  obtain ⟨W, hxW, l, k, he⟩ := N.presheaf.germ_eq x hxT hx _ _ hg
  exact ⟨W, hxW, k.le, X.presheaf.map l.op a, (sectionValue_restrict N b (ht.trans h) l.le a).symm.trans he⟩

private theorem sectionValue_injective {V : X.Opens} (h : V ≤ U)
    (hi : ∀ y (hy : y ∈ V), Function.Injective (fun r : X.presheaf.stalk y => r • N.presheaf.germ U y (h hy) b)) :
    Function.Injective (sectionValue N b h) := by
  intro a c he
  apply TopCat.Presheaf.section_ext X.sheaf V
  intro y hy
  change X.presheaf.germ V y hy a = X.presheaf.germ V y hy c
  apply hi y hy
  simpa only [sectionValue_germ] using congrArg (N.presheaf.germ V y hy) he

private theorem sectionValue_bijective {V : X.Opens} (h : V ≤ U)
    (hg : ∀ y (hy : y ∈ V), Function.Bijective (fun r : X.presheaf.stalk y => r • N.presheaf.germ U y (h hy) b)) :
    Function.Bijective (sectionValue N b h) := by
  refine ⟨sectionValue_injective N b h (fun y hy => (hg y hy).1), ?_⟩
  intro s
  choose T hx hT c he using fun y : V => exists_local_factor N b h s y y.2 ((hg y y.2).2 _)
  have cov : V ≤ iSup T := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  have compat : X.presheaf.IsCompatible T c := by
    intro i j
    let l := inf_le_left (a := T i) (b := T j)
    let r := inf_le_right (a := T i) (b := T j)
    apply sectionValue_injective N b ((l.trans (hT i)).trans h)
      (fun y hy => (hg y ((hT i) (l hy))).1)
    change sectionValue N b _ (X.presheaf.map (homOfLE l).op (c i)) =
      sectionValue N b _ (X.presheaf.map (homOfLE r).op (c j))
    rw [← sectionValue_restrict N b ((hT i).trans h) l, ← sectionValue_restrict N b ((hT j).trans h) r,
      he i, he j]
    exact (N.val.map_comp_apply (homOfLE (hT i)).op (homOfLE l).op s).symm.trans
      (N.val.map_comp_apply (homOfLE (hT j)).op (homOfLE r).op s)
  obtain ⟨a, ha, _⟩ := X.sheaf.existsUnique_gluing' T V (fun i => homOfLE (hT i)) cov c compat
  let z : Γ(X, V) := a
  refine ⟨z, ?_⟩
  apply TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ V
  intro y hy
  let i : V := ⟨y, hy⟩
  have heq : N.presheaf.map (homOfLE (hT i)).op (sectionValue N b h z) = N.presheaf.map (homOfLE (hT i)).op s := by
    rw [sectionValue_restrict, ← he i]
    exact congrArg (sectionValue N b _) (show X.presheaf.map (homOfLE (hT i)).op z = c i from ha i)
  simpa only [TopCat.Presheaf.germ_res_apply] using congrArg (N.presheaf.germ (T i) y (hx i)) heq

/-- Stalkwise bijectivity of multiplication by a section on an open gives
an actual line frame there. -/
def schemeSectionLineChartOfBijectiveGerms (T : X.Opens) (ht : T ≤ U)
    (hg : ∀ y (hy : y ∈ T), Function.Bijective (fun r : X.presheaf.stalk y => r • N.presheaf.germ U y (ht hy) b)) :
    (SheafOfModules.unit X.ringCatSheaf).over T ≅ N.over T := by
  apply (SheafOfModules.forget (X.ringCatSheaf.over T)).preimageIso
  let e (V : X.Opens) (h : V ≤ T) := LinearEquiv.ofBijective (sectionValue N b (h.trans ht))
    (sectionValue_bijective N b (h.trans ht) (fun y hy => hg y (h hy)))
  refine PresheafOfModules.isoMk (fun B => (e B.unop.left B.unop.hom.le).toModuleIso) ?_
  intro B C k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact (sectionValue_restrict N b (B.unop.hom.le.trans ht) k.unop.left.le r).symm

/-- If a finite family generates all stalks on U and b generates the stalk
at x, then b generates on a neighborhood. Scalar injectivity gives a line
frame on that neighborhood. -/
theorem schemeLineChart_of_finiteStalkGenerators {ι : Type*} [Finite ι] (s : ι → Γ(N, U))
    (x : X) (hx : x ∈ U)
    (generates : ∀ y (hy : y ∈ U), Submodule.span (X.presheaf.stalk y)
      (Set.range (fun i => N.presheaf.germ U y hy (s i))) = ⊤)
    (injective : ∀ y (hy : y ∈ U), Function.Injective (fun r : X.presheaf.stalk y => r • N.presheaf.germ U y hy b))
    (surjective : Function.Surjective (fun r : X.presheaf.stalk x => r • N.presheaf.germ U x hx b)) :
    ∃ T : X.Opens, x ∈ T ∧ T ≤ U ∧ Nonempty ((SheafOfModules.unit X.ringCatSheaf).over T ≅ N.over T) := by
  choose A hxA hA c hc using fun i => exists_local_factor N b le_rfl (s i) x hx (surjective _)
  let T := U ⊓ iInf A
  have hxT : x ∈ T := by
    refine ⟨hx, ?_⟩
    change x ∈ ((⨅ i, A i : X.Opens) : Set X)
    rw [Opens.coe_iInf, Set.mem_iInter]
    exact hxA
  refine ⟨T, hxT, inf_le_left, ⟨schemeSectionLineChartOfBijectiveGerms N b T inf_le_left ?_⟩⟩
  intro y hy
  refine ⟨injective y hy.1, ?_⟩
  let f := LinearMap.toSpanSingleton (X.presheaf.stalk y) (N.presheaf.stalk y) (N.presheaf.germ U y hy.1 b)
  change Function.Surjective f
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← generates y hy.1]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hTA : T ≤ A i := inf_le_right.trans (iInf_le A i)
  let hya := hTA hy
  refine ⟨X.presheaf.germ (A i) y hya (c i), ?_⟩
  change X.presheaf.germ (A i) y hya (c i) • N.presheaf.germ U y hy.1 b = N.presheaf.germ U y hy.1 (s i)
  have he := congrArg (N.presheaf.germ (A i) y hya) (hc i)
  simpa only [sectionValue_germ, TopCat.Presheaf.germ_res_apply] using he

end Normalizer
