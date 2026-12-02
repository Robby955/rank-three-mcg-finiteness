import Normalizer.SaturatedSectionImage

/-! Local charts for the saturated image of a nonzero section of a vector bundle. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Opposite

private theorem cross_smul {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree R M] (l : M →ₗ[R] R) {a b s : M}
    (ha : ∃ r : R, r ≠ 0 ∧ r • a ∈ Submodule.span R {s})
    (hb : ∃ r : R, r ≠ 0 ∧ r • b ∈ Submodule.span R {s}) :
    l a • b = l b • a := by
  obtain ⟨r, hr, hr'⟩ := ha
  obtain ⟨t, ht, ht'⟩ := hb
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hr'
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp ht'
  apply smul_right_injective M (mul_ne_zero hr ht)
  change (r*t) • (l a • b) = (r*t) • (l b • a)
  calc
    _ = l (r • a) • (t • b) := by simp [smul_smul, mul_comm, mul_assoc, mul_left_comm]
    _ = l (t • b) • (r • a) := by
      rw [← hc, ← hd]
      simp [smul_smul, mul_comm, mul_left_comm]
    _ = _ := by simp [smul_smul, mul_comm, mul_assoc]

universe u
variable {X : Scheme.{u}} [IsIntegral X] (G : X.Modules) (s : Γ(G, ⊤))
  {I : Type u} [Fintype I] {n : ℕ} (j : I ≃ Fin n)
  {A : X.Opens} (e : (schemeTrivialBundle X I).over A ≅ G.over A)
local notation "N" => schemeSaturatedSectionImage G s

local instance chartSectionModule (V : X.Opens) : Module Γ(X, V) Γ(G, V) :=
  (G.val.obj (op V)).isModule

private theorem section_cross (V : X.Opens) (hV : V ≤ A) (a b : (N).obj (op V)) (i : Fin n) :
    (bundleLocalFrameBasis j e V hV).repr a.val i • b.val =
      (bundleLocalFrameBasis j e V hV).repr b.val i • a.val := by
  apply TopCat.Presheaf.section_ext ⟨G.presheaf, G.isSheaf⟩ V
  intro y hy
  let B := schemeLocalFrameStalkBasis j e y (hV hy)
  have := B.isTorsionFree
  rw [schemeModule_germ_smul, schemeModule_germ_smul,
    ← schemeLocalFrameStalkBasis_repr_germ j e y (hV hy) V hV hy,
    ← schemeLocalFrameStalkBasis_repr_germ j e y (hV hy) V hV hy]
  exact cross_smul (B.coord i) ((schemeSaturatedSectionImage_mem G s V a.val).1 a.property y hy)
    ((schemeSaturatedSectionImage_mem G s V b.val).1 b.property y hy)

private def sectionScalarEquiv (V : X.Opens) (hV : V ≤ A) (a : (N).obj (op V)) (i : Fin n)
    (hu : IsUnit ((bundleLocalFrameBasis j e V hV).repr a.val i)) :
    Γ(X, V) ≃ₗ[Γ(X, V)] (N).obj (op V) := by
  let f := LinearMap.toSpanSingleton Γ(X, V) ((N).obj (op V)) a
  let c := (bundleLocalFrameBasis j e V hV).coord i
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro r t h
    have he := congrArg (fun z : (N).obj (op V) => c z.val) h
    apply hu.mul_left_inj.mp
    exact (c.map_smul r a.val).symm.trans (he.trans (c.map_smul t a.val))
  · intro z
    refine ⟨(↑(hu.unit⁻¹) : Γ(X, V)) * c z.val, Subtype.ext ?_⟩
    change (_ * c z.val) • a.val = z.val
    rw [← smul_smul]
    have h := section_cross G s j e V hV a z i
    change c a.val • z.val = c z.val • a.val at h
    rw [← h, smul_smul]
    change (↑(hu.unit⁻¹) * ↑hu.unit : Γ(X, V)) • z.val = z.val
    simp

/-- A saturated section with a unit ambient coordinate gives a genuine line chart
on its nonvanishing open. The chart sends one to that section. -/
def saturatedSectionImageChart {W : X.Opens} (hW : W ≤ A) (a : (N).obj (op W)) (i : Fin n) :
    let V := X.basicOpen ((bundleLocalFrameBasis j e W hW).repr a.val i)
    (SheafOfModules.unit X.ringCatSheaf).over V ≅ (N).toSheafOfModules.over V := by
  let f := (bundleLocalFrameBasis j e W hW).repr a.val i
  let V := X.basicOpen f
  let g (T : X.Opens) (h : T ≤ V) : T ⟶ W := homOfLE (h.trans (X.basicOpen_le f))
  let aT (T : X.Opens) (h : T ≤ V) : (N).obj (op T) := ⟨G.presheaf.map (g T h).op a.val,
    (N).map_mem (g T h).op a.property⟩
  have hu (T : X.Opens) (h : T ≤ V) :
      IsUnit ((bundleLocalFrameBasis j e T ((g T h).le.trans hW)).repr (aT T h).val i) := by
    apply X.toRingedSpace.isUnit_of_isUnit_germ
    intro y hy
    rw [← schemeLocalFrameStalkBasis_repr_germ j e y (hW ((g T h).le hy)) T _ hy]
    change IsUnit ((schemeLocalFrameStalkBasis j e y (hW ((g T h).le hy))).repr
      (G.presheaf.germ T y hy (G.presheaf.map (g T h).op a.val)) i)
    rw [TopCat.Presheaf.germ_res_apply, schemeLocalFrameStalkBasis_repr_germ j e y _ W hW]
    exact (X.mem_basicOpen f y ((g T h).le hy)).mp (h hy)
  let E (T : X.Opens) (h : T ≤ V) :=
    sectionScalarEquiv G s j e T ((g T h).le.trans hW) (aT T h) i (hu T h)
  apply (SheafOfModules.forget (X.ringCatSheaf.over V)).preimageIso
  refine PresheafOfModules.isoMk (fun B => (E B.unop.left B.unop.hom.le).toModuleIso) ?_
  intro B C k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change Γ(X, B.unop.left) at r
  apply Subtype.ext
  change X.presheaf.map k.unop.left.op r • G.presheaf.map (g C.unop.left C.unop.hom.le).op a.val =
    G.presheaf.map k.unop.left.op (r • G.presheaf.map (g B.unop.left B.unop.hom.le).op a.val)
  rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem primitive_has_unit_coordinate {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {J : Type*} [Fintype J] (b : Module.Basis J R M)
    (w : M) (l : M →ₗ[R] R) (hl : l w = 1) : ∃ i, IsUnit (b.repr w i) := by
  by_contra! h
  have hz (i : J) : IsLocalRing.residue R (b.repr w i) = 0 :=
    not_ne_iff.mp (fun hh => h i ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hh))
  have he := congrArg (IsLocalRing.residue R) hl
  rw [← b.sum_repr w, map_sum, map_sum] at he
  apply (zero_ne_one : (0 : IsLocalRing.ResidueField R) ≠ 1)
  simpa only [map_smul, smul_eq_mul, map_mul, hz, zero_mul, Finset.sum_const_zero, map_one] using he

include j in
/-- Saturating a nonzero global section of a bundle on a smooth integral curve
produces an actual sheaf locally isomorphic to the unit sheaf around every point. -/
theorem smoothCurve_saturatedSectionImage_lineCharts {K : Type u} [Field K]
    (p : X ⟶ Spec (.of K)) [Smooth p] (hdim : topologicalKrullDim X ≤ 1)
    (hcharts : ∀ y : X, ∃ U : X.Opens, y ∈ U ∧
      Nonempty ((schemeTrivialBundle X I).over U ≅ G.over U))
    (hs : s ≠ 0) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V ≅ (N).toSheafOfModules.over V) := by
  obtain ⟨A, hxA, ⟨e⟩⟩ := hcharts x
  let b := schemeLocalFrameStalkBasis j e x hxA
  have := smoothScheme_stalk_isRegularLocalRing K p x
  have hd : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  have := principalIdealRing_of_regularLocal_dim_le_one (X.presheaf.stalk x)
    ((scheme_stalk_ringKrullDim_le x).trans hd)
  obtain ⟨d, w, l, hd, hfac, hl⟩ := exists_primitive_section_factor b _
    (bundleSection_germ_ne_zero j G hcharts s hs x)
  obtain ⟨z, hz⟩ := (schemeSaturatedSectionImage_stalk G s x w).2 ⟨d, hd,
    Submodule.mem_span_singleton.mpr ⟨1, by rw [one_smul, hfac]⟩⟩
  obtain ⟨W, hWA, hxW, a, rfl⟩ :=
    (Scheme.Modules.presheaf (N).toSheafOfModules).exists_le_germ_eq z hxA
  rw [schemeModuleStalkMap_germ] at hz
  obtain ⟨i, hi⟩ := primitive_has_unit_coordinate b w l hl
  let f := (bundleLocalFrameBasis j e W hWA).repr a.val i
  refine ⟨X.basicOpen f, (X.mem_basicOpen f x hxW).mpr ?_, ⟨saturatedSectionImageChart G s j e hWA a i⟩⟩
  rw [← hz] at hi
  exact (schemeLocalFrameStalkBasis_repr_germ j e x hxA W hWA hxW a.val i) ▸ hi

end Normalizer
