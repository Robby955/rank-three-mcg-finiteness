import Normalizer.SectionIdealBundle
import Normalizer.ClosedSubschemeModules
import Normalizer.SplitLineBracketVanishing
import Normalizer.GenericSections
import Normalizer.SheafQuotientBracket
import Normalizer.CurveFiniteMap
import Normalizer.LineDegreeAdditivity

/-! The canonical section of the dual ideal of an effective marked divisor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The ideal module of the actual closed subscheme, as a subobject of O. -/
abbrev schemeEffectiveDivisorIdeal (D : X.IdealSheafData) : X.Modules :=
  kernel (closedSubschemeStructureMap D)

/-- For an effective Cartier divisor D this is O(D), the dual of its ideal module. -/
def schemeEffectiveDivisorLine (D : X.IdealSheafData) : X.Modules :=
  schemeDualSheaf (schemeEffectiveDivisorIdeal D)

/-- The global section of O(D) represented by the ideal inclusion into O. -/
def schemeEffectiveDivisorSection (D : X.IdealSheafData) : Γ(schemeEffectiveDivisorLine D, ⊤) :=
  schemeDualSectionOfHom (kernel.ι (closedSubschemeStructureMap D))

private theorem dualInclusion_localEquation {I : X.Modules}
    (j : I ⟶ SheafOfModules.unit X.ringCatSheaf)
    {U : X.Opens} (e : (SheafOfModules.unit X.ringCatSheaf).over U ≅ I.over U) :
    sectionLocalEquation (schemeDualSheaf I) (schemeDualSectionOfHom j)
      (schemeDualLineFrameIso I e) U le_rfl =
        j.app U (moduleLineFrameAt I e U le_rfl (1 : Γ(X, U))) := by
  rfl

private theorem dualInclusion_ne_zero {I : X.Modules} (j : I ⟶ SheafOfModules.unit X.ringCatSheaf)
    [Mono j] {U : X.Opens} (e : (SheafOfModules.unit X.ringCatSheaf).over U ≅ I.over U)
    (x : X) (hx : x ∈ U) : schemeDualSectionOfHom j ≠ 0 := by
  intro h
  let a := moduleLineFrameAt I e U le_rfl (1 : Γ(X, U))
  have ha : j.app U a = 0 := by
    rw [← dualInclusion_localEquation j e, h]
    simp [sectionLocalEquation]
    exact map_zero _
  have hst : I.presheaf.germ U x hx a = 0 := by
    apply schemeModuleStalkMap_injective j x
    rw [schemeModuleStalkMap_germ, ha, map_zero, map_zero]
  have hframe := schemeLocalStalkEquiv_germ e x hx U le_rfl hx (1 : Γ(X, U))
  change _ = I.presheaf.germ U x hx a at hframe
  rw [hst] at hframe
  have hunit := (schemeLocalStalkEquiv e x hx).map_eq_zero_iff.mp hframe
  apply one_ne_zero (α := X.presheaf.stalk x)
  have he := congrArg (schemeUnitStalkEquiv x) hunit
  simpa only [schemeUnitStalkEquiv_germ, map_one, map_zero] using he

/-- The ideal defining D is invertible on a neighborhood of the marked point. -/
def schemeDivisorIdealHasFrameAt (D : X.IdealSheafData) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((SheafOfModules.unit X.ringCatSheaf).over U ≅ (schemeEffectiveDivisorIdeal D).over U)

/-- A local Cartier frame already witnesses that the global ideal inclusion
is a nonzero section of its dual. -/
theorem schemeEffectiveDivisorSection_ne_zero_of_frame (D : X.IdealSheafData)
    (x : X) (hcartier : schemeDivisorIdealHasFrameAt D x) : schemeEffectiveDivisorSection D ≠ 0 := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hcartier
  exact dualInclusion_ne_zero (kernel.ι (closedSubschemeStructureMap D)) e x hx

private theorem sectionsDivisibleAt_of_idealGermBound (p : X ⟶ Spec (.of k))
    (x : X) (d : X.presheaf.stalk x) (D : X.IdealSheafData)
    (hbound : ∀ (W : X.affineOpens) (hx : x ∈ W.1),
      (D.ideal W).map (X.presheaf.germ W.1 x hx).hom ≤ Ideal.span {d})
    (hcartier : schemeDivisorIdealHasFrameAt D x)
    (h₀ : letI := schemeGlobalSectionsModuleOfMorphism p (schemeEffectiveDivisorLine D)
      Module.finrank k Γ(schemeEffectiveDivisorLine D, ⊤) = 1) :
    schemeSectionsDivisibleAt x d (schemeEffectiveDivisorLine D) := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := hcartier
  obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) hxU
  let I := schemeEffectiveDivisorIdeal D
  let j : I ⟶ SheafOfModules.unit X.ringCatSheaf := kernel.ι (closedSubschemeStructureMap D)
  let eW := schemeLineChartRestrict hsub e
  apply schemeSectionsDivisibleAt_of_generator_localEquation p x d (schemeEffectiveDivisorLine D)
    (schemeEffectiveDivisorSection D) (dualInclusion_ne_zero j eW x hxW) h₀ (schemeDualLineFrameIso I eW) hxW
  let a := moduleLineFrameAt I eW W le_rfl (1 : Γ(X, W))
  change d ∣ X.presheaf.germ W x hxW (j.val.app (op W) a)
  have hz : j.val.app (op W) a ∈ D.ideal ⟨W, hW⟩ := by
    apply (closedSubschemeStructureMap_affine_eq_zero_iff D ⟨W, hW⟩ _).mp
    exact congrArg (fun f : I ⟶ closedSubschemeStructureSheaf D => f.app W a)
      (kernel.condition (closedSubschemeStructureMap D))
  exact Ideal.mem_span_singleton.mp (hbound ⟨W, hW⟩ hxW (Ideal.mem_map_of_mem _ hz))

private theorem idealGerm_le_maximal_of_support (x : X) (D : X.IdealSheafData) (hxD : x ∈ D.support)
    (W : X.affineOpens) (hxW : x ∈ W.1) :
    (D.ideal W).map (X.presheaf.germ W.1 x hxW).hom ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha hu
  have hloc := (D.mem_support_iff_of_mem (U := W) hxW).mp hxD
  exact (X.mem_zeroLocus_iff _ x).mp hloc a ha ((X.mem_basicOpen a x hxW).mpr hu)

/-- If the ideal is a line near a marked point of D, its canonical section
vanishes there. A one-dimensional section space gives divisibility of every
section by the chosen generator of the maximal ideal. -/
theorem schemeSectionsDivisibleAt_of_effectiveDivisor (p : X ⟶ Spec (.of k))
    (x : X) (d : X.presheaf.stalk x) (D : X.IdealSheafData) (hxD : x ∈ D.support)
    (hd : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {d})
    (hcartier : schemeDivisorIdealHasFrameAt D x)
    (h₀ : letI := schemeGlobalSectionsModuleOfMorphism p (schemeEffectiveDivisorLine D)
      Module.finrank k Γ(schemeEffectiveDivisorLine D, ⊤) = 1) :
    schemeSectionsDivisibleAt x d (schemeEffectiveDivisorLine D) := by
  apply sectionsDivisibleAt_of_idealGermBound p x d D _ hcartier h₀
  intro W hxW
  rw [← hd]
  exact idealGerm_le_maximal_of_support x D hxD W hxW

/-- The actual reduced ideal sheaf of a closed marked point. -/
def schemeMarkedPointIdeal (x : X) (hx : IsClosed ({x} : Set X)) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hx⟩

/-- The ideal of a sum of two marked effective divisors. Coincident labels
are allowed and both multiplicities are retained. -/
def schemeMarkedDivisorIdeal (x : X) (hx : IsClosed ({x} : Set X)) (a : ℕ)
    (r : X) (hr : IsClosed ({r} : Set X)) (b : ℕ) : X.IdealSheafData :=
  schemeMarkedPointIdeal x hx ^ a * schemeMarkedPointIdeal r hr ^ b

/-- On a one-dimensional section space of O(a x + b r), every section
vanishes to order at least a at x. In particular a = 2 covers all three
two-block coefficients, and a = 3 yields the full-flag cubic vanishing. -/
theorem schemeSectionsDivisibleAt_of_markedDivisor (p : X ⟶ Spec (.of k))
    (x : X) (hx : IsClosed ({x} : Set X)) (a : ℕ)
    (r : X) (hr : IsClosed ({r} : Set X)) (b : ℕ) (d : X.presheaf.stalk x)
    (hd : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {d})
    (hcartier : schemeDivisorIdealHasFrameAt (schemeMarkedDivisorIdeal x hx a r hr b) x)
    (h₀ : let F := schemeEffectiveDivisorLine (schemeMarkedDivisorIdeal x hx a r hr b)
          letI := schemeGlobalSectionsModuleOfMorphism p F
          Module.finrank k Γ(F, ⊤) = 1) :
    schemeSectionsDivisibleAt x (d ^ a) (schemeEffectiveDivisorLine (schemeMarkedDivisorIdeal x hx a r hr b)) := by
  apply sectionsDivisibleAt_of_idealGermBound p x (d ^ a) _ _ hcartier h₀
  intro W hxW
  let P := schemeMarkedPointIdeal x hx
  let R := schemeMarkedPointIdeal r hr
  have hxP : x ∈ P.support := by
    have h : (⟨{x}, hx⟩ : Closeds X) ≤ P.support :=
      Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl
    exact h (Set.mem_singleton x)
  have hP := idealGerm_le_maximal_of_support x P hxP W hxW
  rw [hd] at hP
  change Ideal.map _ ((P.ideal W) ^ a * (R.ideal W) ^ b) ≤ _
  rw [Ideal.map_mul, Ideal.map_pow, ← Ideal.span_singleton_pow]
  exact Ideal.mul_le_left.trans (pow_le_pow_left' hP a)

section Curve

variable [IsIntegral X]

private abbrev markRes {W V : X.Opens} (h : W ≤ V) (a : Γ(X, V)) : Γ(X, W) :=
  X.presheaf.map (homOfLE h).op a

omit [IsIntegral X] in
private theorem markRes_comp {U V W : X.Opens} (h : W ≤ V) (j : V ≤ U) (a : Γ(X, U)) :
    markRes h (markRes j a) = markRes (h.trans j) a := by
  change (X.presheaf.map _) ((X.presheaf.map _) a) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

omit [IsIntegral X] in
private theorem markRes_mul {U V : X.Opens} (h : V ≤ U) (a b : Γ(X, U)) :
    markRes h (a * b) = markRes h a * markRes h b := (X.presheaf.map (homOfLE h).op).hom.map_mul _ _

private theorem mul_markRes_injective {U V : X.Opens} (h : V ≤ U) (g : Γ(X, U)) (hg : g ≠ 0) :
    Function.Injective (fun a : Γ(X, V) => markRes h g * a) := by
  intro a b he
  apply TopCat.Presheaf.section_ext X.sheaf V
  intro x hx
  have hn : X.presheaf.germ U x (h hx) g ≠ 0 := by
    intro hz
    exact hg (germ_injective_of_isIntegral X x (h hx) (hz.trans (map_zero _).symm))
  have eq := congrArg (X.presheaf.germ V x hx) he
  simp only [map_mul, markRes, TopCat.Presheaf.germ_res_apply] at eq
  exact mul_left_cancel₀ (M₀ := X.presheaf.stalk x) hn eq

private theorem markRes_dvd_of_locally_dvd {U V : X.Opens} (h : V ≤ U)
    (g : Γ(X, U)) (hg : g ≠ 0) (a : Γ(X, V))
    (hloc : ∀ x : V, ∃ (T : X.Opens) (_ : (x : X) ∈ T) (hT : T ≤ V) (c : Γ(X, T)),
      markRes (hT.trans h) g * c = markRes hT a) : markRes h g ∣ a := by
  choose T hx hT c he using hloc
  have cov : V ≤ iSup T := fun x h => Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩
  have compat : X.presheaf.IsCompatible T c := by
    intro i j
    let l := inf_le_left (a := T i) (b := T j)
    let r := inf_le_right (a := T i) (b := T j)
    apply mul_markRes_injective ((l.trans (hT i)).trans h) g hg
    change markRes _ g * markRes l (c i) = markRes _ g * markRes r (c j)
    calc
      _ = markRes l (markRes ((hT i).trans h) g * c i) := by rw [markRes_mul, markRes_comp]
      _ = markRes r (markRes (hT j) a) := by rw [he i, markRes_comp, markRes_comp]
      _ = _ := by rw [← he j, markRes_mul, markRes_comp]
  obtain ⟨z, hz, _⟩ := X.sheaf.existsUnique_gluing' T V (fun i => homOfLE (hT i)) cov c compat
  let z' : Γ(X, V) := z
  refine ⟨z', ?_⟩
  apply TopCat.Presheaf.section_ext X.sheaf V
  intro x hxV
  let i : V := ⟨x, hxV⟩
  have hlocal : markRes (hT i) a = markRes (hT i) (markRes h g * z') := by
    rw [markRes_mul, markRes_comp, ← he i]
    exact congrArg (_ * ·) (hz i).symm
  exact (X.presheaf.germ_res_apply (homOfLE (hT i)) x (hx i) a).symm.trans
    ((congrArg (X.presheaf.germ (T i) x (hx i)) hlocal).trans
      (X.presheaf.germ_res_apply (homOfLE (hT i)) x (hx i) _))

omit [IsIntegral X] in
private theorem kernelSections_surject {D : X.IdealSheafData} (W : X.affineOpens) {g : Γ(X, W.1)}
    (hg : g ∈ D.ideal W) : ∃ a : Γ(schemeEffectiveDivisorIdeal D, W.1),
      (kernel.ι (closedSubschemeStructureMap D)).val.app (op W.1) a = g := by
  let q := closedSubschemeStructureMap D
  have hm : Mono (ShortComplex.kernelSequence q).f := inferInstanceAs (Mono (kernel.ι q))
  have he := (ShortComplex.kernelSequence_exact q).map_of_mono_of_preservesKernel
    (SheafOfModules.evaluation X.ringCatSheaf (op W.1)) hm inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).mp he g ((closedSubschemeStructureMap_affine_eq_zero_iff D W g).mpr hg)

omit [IsIntegral X] in
private theorem markedKernel_app_injective (D : X.IdealSheafData) (V : X.Opens) :
    Function.Injective ((kernel.ι (closedSubschemeStructureMap D)).val.app (op V)) := by
  let f := kernel.ι (closedSubschemeStructureMap D)
  exact (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation X.ringCatSheaf (op V)).map f)).mp inferInstance

/-- A nonzero equation generating the divisor ideal on an affine open
produces the actual line frame of its kernel as a sheaf of modules. -/
theorem schemeDivisorIdealHasFrameAt_of_affineEquation (D : X.IdealSheafData)
    (x : X) (W : X.affineOpens) (hxW : x ∈ W.1) (g : Γ(X, W.1)) (hg : g ≠ 0)
    (hD : D.ideal W = Ideal.span {g}) : schemeDivisorIdealHasFrameAt D x := by
  classical
  let I := schemeEffectiveDivisorIdeal D
  let j := kernel.ι (closedSubschemeStructureMap D)
  obtain ⟨b, hb⟩ := kernelSections_surject W (hD ▸ Ideal.subset_span (Set.mem_singleton g))
  let φ (V : X.Opens) (h : V ≤ W.1) : Γ(X, V) →ₗ[Γ(X, V)] Γ(I, V) :=
    LinearMap.id.smulRight (I.presheaf.map (homOfLE h).op b)
  have hj (V : X.Opens) (h : V ≤ W.1) (r : Γ(X, V)) :
      j.val.app (op V) (φ V h r) = markRes h g * r := by
    change (j.val.app (op V)).hom (r • I.val.map (homOfLE h).op b) = _
    rw [map_smul]
    have hnat := PresheafOfModules.naturality_apply j.val (homOfLE h).op b
    change j.val.app (op V) (I.val.map (homOfLE h).op b) = markRes h (j.val.app (op W.1) b) at hnat
    rw [hnat, hb]
    exact mul_comm (G := Γ(X, V)) r (markRes h g)
  have hbij (V : X.Opens) (h : V ≤ W.1) : Function.Bijective (φ V h) := by
    constructor
    · intro a c he
      apply mul_markRes_injective h g hg
      exact (hj V h a).symm.trans ((congrArg (j.val.app (op V)) he).trans (hj V h c))
    · intro u
      have hu : markRes h g ∣ j.val.app (op V) u := by
        apply markRes_dvd_of_locally_dvd h g hg
        intro y
        obtain ⟨T, hT, hy, hTV⟩ := exists_isAffineOpen_mem_and_subset (X := X) y.2
        let A : X.affineOpens := ⟨T, hT⟩
        let v := I.presheaf.map (homOfLE hTV).op u
        have hnat := PresheafOfModules.naturality_apply j.val (homOfLE hTV).op u
        change j.val.app (op T) v = markRes hTV (j.val.app (op V) u) at hnat
        have hz : j.val.app (op T) v ∈ D.ideal A :=
          (closedSubschemeStructureMap_affine_eq_zero_iff D A _).mp
            (congrArg (fun f : I ⟶ closedSubschemeStructureSheaf D => f.app T v)
              (kernel.condition (closedSubschemeStructureMap D)))
        have he := D.map_ideal (U := A) (V := W) (hTV.trans h)
        rw [hD, Ideal.map_span, Set.image_singleton] at he
        rw [← he] at hz
        have hz' : markRes (hTV.trans h) g ∣ (j.val.app (op T) v : Γ(X, T)) :=
          (Ideal.mem_span_singleton (α := Γ(X, T))).mp hz
        obtain ⟨c, hc⟩ := hz'
        exact ⟨T, hy, hTV, c, hc.symm.trans hnat⟩
      obtain ⟨c, hc⟩ := hu
      refine ⟨c, markedKernel_app_injective D V ?_⟩
      rw [hj, hc]
  let e : ((SheafOfModules.unit X.ringCatSheaf).over W.1).val ≅ (I.over W.1).val := by
    refine PresheafOfModules.isoMk
      (fun V => (LinearEquiv.ofBijective (φ V.unop.left (leOfHom V.unop.hom))
        (hbij _ _)).toModuleIso) ?_
    intro V Z i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let h := leOfHom i.unop.left
    apply markedKernel_app_injective D Z.unop.left
    change j.val.app (op Z.unop.left) (φ _ _ (markRes h r)) =
      j.val.app (op Z.unop.left) (I.val.map i.unop.left.op (φ _ _ r))
    have hnat := PresheafOfModules.naturality_apply j.val i.unop.left.op
      (φ V.unop.left (leOfHom V.unop.hom) r)
    rw [hnat, hj, hj]
    change _ = markRes h (_ * _)
    rw [markRes_mul, markRes_comp]
  exact ⟨W.1, hxW, ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso e⟩⟩

omit [IsIntegral X] in
private theorem markedPointIdeal_ideal_at (x : X) (hx : IsClosed ({x} : Set X)) (W : X.affineOpens)
    (hxW : x ∈ W.1) : (schemeMarkedPointIdeal x hx).ideal W =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.germ W.1 x hxW).hom := by
  rw [schemeMarkedPointIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hpre : W.2.fromSpec ⁻¹' ({x} : Set X) = {W.2.primeIdealOf ⟨x, hxW⟩} := by
    ext y
    exact W.2.fromSpec.isOpenEmbedding.injective.eq_iff' (W.2.fromSpec_primeIdealOf ⟨x, hxW⟩)
  change PrimeSpectrum.vanishingIdeal (W.2.fromSpec ⁻¹' ({x} : Set X)) = _
  rw [hpre, PrimeSpectrum.vanishingIdeal_singleton, W.2.primeIdealOf_eq_map_closedPoint]
  rfl

omit [IsIntegral X] in
private theorem markedPointIdeal_ideal_off (r : X) (hr : IsClosed ({r} : Set X)) (W : X.affineOpens)
    (hrW : r ∉ W.1) : (schemeMarkedPointIdeal r hr).ideal W = ⊤ := by
  rw [schemeMarkedPointIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hpre : W.2.fromSpec ⁻¹' ({r} : Set X) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    change W.2.fromSpec y = r at hy
    exact hrW (hy ▸ W.2.range_fromSpec.le (Set.mem_range_self y))
  change PrimeSpectrum.vanishingIdeal (W.2.fromSpec ⁻¹' ({r} : Set X)) = _
  rw [hpre, PrimeSpectrum.vanishingIdeal_empty]

private theorem markedPoint_uniformizer_affine [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (x r : X) (hr : IsClosed ({r} : Set X)) (d : X.presheaf.stalk x) (hn : d ≠ 0) :
    ∃ (W : X.affineOpens) (hxW : x ∈ W.1) (g : Γ(X, W.1)), g ≠ 0 ∧
      X.presheaf.germ W.1 x hxW g = d ∧ (r ≠ x → r ∉ W.1) ∧
      ∀ y (hy : y ∈ W.1), y ≠ x → IsUnit (X.presheaf.germ W.1 y hy g) := by
  classical
  obtain ⟨U, hxU, g, hg⟩ := X.presheaf.exists_germ_eq d
  have hg0 : g ≠ 0 := by intro h; apply hn; rw [← hg, h, map_zero]
  let η := genericPoint X
  let : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hηU : η ∈ U := (genericPoint_specializes x).mem_open U.isOpen hxU
  have hηg : IsUnit (X.presheaf.germ U η hηU g) := by
    change IsUnit (X.germToFunctionField U g)
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hg0 (germ_injective_of_isIntegral X η hηU (h.trans (map_zero _).symm))
  let Z := X.zeroLocus {g}
  have hηZ : η ∉ Z := by
    rw [show Z = _ from X.zeroLocus_singleton g, Set.notMem_compl_iff]
    exact (X.mem_basicOpen g η hηU).mpr hηg
  have hfin := curve_properClosedSubset_finite hdim Z (X.zeroLocus_isClosed _) (fun h => hηZ (h ▸ Set.mem_univ _))
  let S : Set X := Z \ {x}
  have hS : IsClosed S := by
    have hS' : S.Finite := hfin.subset Set.sdiff_subset
    rw [← Set.biUnion_of_singleton S]
    apply hS'.isClosed_biUnion
    intro y hy
    apply curve_closedPoint_of_ne_generic hdim y
    intro heq
    have hy' : y ∈ Z := hy.1
    rw [heq] at hy'
    exact hηZ hy'
  let T : X.Opens := ⟨Sᶜ, hS.isOpen_compl⟩
  let R : X.Opens := if r = x then ⊤ else ⟨({r} : Set X)ᶜ, hr.isOpen_compl⟩
  have hR : x ∈ R := by
    by_cases h : r = x
    · simp [R, h]
    · simp [R, h, Ne.symm h]
  have hx : x ∈ U ⊓ T ⊓ R := ⟨⟨hxU, fun h => h.2 rfl⟩, hR⟩
  obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) hx
  have hWU : W ≤ U := (hsub.trans inf_le_left).trans inf_le_left
  let g' := markRes hWU g
  have hg' : X.presheaf.germ W x hxW g' = d := (X.presheaf.germ_res_apply (homOfLE hWU) x hxW g).trans hg
  refine ⟨⟨W, hW⟩, hxW, g', fun h => hn (by rw [← hg', h, map_zero]), hg', ?_, ?_⟩
  · intro h hrW
    have hmem := (hsub hrW).2
    simp [R, h] at hmem
  · intro y hy hne
    have ht := (hsub hy).1.2
    have hyZ : y ∉ Z := fun h => ht ⟨h, hne⟩
    rw [show Z = _ from X.zeroLocus_singleton g, Set.notMem_compl_iff] at hyZ
    change IsUnit (X.presheaf.germ W y hy (markRes hWU g))
    rw [markRes, TopCat.Presheaf.germ_res_apply]
    exact (X.mem_basicOpen g y (hWU hy)).mp hyZ

/-- On an integral Noetherian curve, a nonzero local parameter at the marked
point gives an actual Cartier frame for every sum of two marked divisors.
The second mark may coincide with the first. -/
theorem schemeMarkedDivisorIdeal_hasFrameAt [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (x : X) (hx : IsClosed ({x} : Set X)) (a : ℕ) (r : X) (hr : IsClosed ({r} : Set X)) (b : ℕ)
    (d : X.presheaf.stalk x) (hd0 : d ≠ 0)
    (hd : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {d}) :
    schemeDivisorIdealHasFrameAt (schemeMarkedDivisorIdeal x hx a r hr b) x := by
  obtain ⟨W, hxW, g, hg, hgx, hrW, hu⟩ := markedPoint_uniformizer_affine hdim x r hr d hd0
  let : Nonempty W.1 := ⟨⟨x, hxW⟩⟩
  let P := schemeMarkedPointIdeal x hx
  have hP : P.ideal W = Ideal.span {g} := by
    apply le_antisymm
    · apply W.2.ideal_le_iff.mpr
      intro y hyW
      rw [Ideal.map_span, Set.image_singleton]
      by_cases heq : y = x
      · subst y
        rw [hgx, ← hd, show P.ideal W = _ from markedPointIdeal_ideal_at x hx W hxW]
        exact Ideal.map_comap_le
      · rw [Ideal.span_singleton_eq_top.mpr (hu y hyW heq)]
        exact le_top
    · apply Ideal.span_le.mpr
      intro t ht
      obtain rfl := Set.mem_singleton_iff.mp ht
      rw [show P.ideal W = _ from markedPointIdeal_ideal_at x hx W hxW]
      change X.presheaf.germ W.1 x hxW t ∈ IsLocalRing.maximalIdeal _
      rw [hgx, hd]
      exact Ideal.subset_span (Set.mem_singleton d)
  by_cases hrx : r = x
  · subst r
    apply schemeDivisorIdealHasFrameAt_of_affineEquation _ x W hxW (g ^ (a + b)) (pow_ne_zero _ hg)
    change (P.ideal W) ^ a * (P.ideal W) ^ b = _
    rw [← pow_add, hP, Ideal.span_singleton_pow]
  · apply schemeDivisorIdealHasFrameAt_of_affineEquation _ x W hxW (g ^ a) (pow_ne_zero _ hg)
    change (P.ideal W) ^ a * ((schemeMarkedPointIdeal r hr).ideal W) ^ b = _
    rw [markedPointIdeal_ideal_off r hr W (hrW hrx), hP, Ideal.span_singleton_pow]
    rw [← Ideal.one_eq_top, one_pow, mul_one]

/-- Every closed point of a smooth integral curve of positive dimension has
an actual nonzero generator of its maximal ideal. -/
theorem smoothCurve_closedPoint_exists_parameter [Nontrivial X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hdim : topologicalKrullDim X ≤ 1)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ d : X.presheaf.stalk x, d ≠ 0 ∧ IsLocalRing.maximalIdeal _ = Ideal.span {d} := by
  have horder : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  have := smoothScheme_stalk_isRegularLocalRing k p x
  have := principalIdealRing_of_regularLocal_dim_le_one (X.presheaf.stalk x)
    ((scheme_stalk_ringKrullDim_le x).trans horder)
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  refine ⟨Submodule.IsPrincipal.generator m, ?_, (Ideal.span_singleton_generator m).symm⟩
  intro hd
  have hf := (IsLocalRing.isField_iff_maximalIdeal_eq (R := X.presheaf.stalk x)).mpr
    ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero m).mpr hd)
  have hz := ringKrullDim_eq_zero_of_isField hf
  rw [ringKrullDim_stalk_eq_coheight] at hz
  have hz' : Order.coheight x = 0 := by exact_mod_cast hz
  have hη : x ≤ genericPoint X := genericPoint_specializes x
  have eq := ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp hz') hη)).antisymm
    (genericPoint_specializes x)).eq
  have hset := genericPoint_closure X
  rw [← eq, hx.closure_eq] at hset
  obtain ⟨y, hne⟩ := exists_ne x
  exact hne (hset.symm.subset (Set.mem_univ y))

/-- The ideal of any sum of two closed marked points on a smooth proper
integral curve is an invertible O-module on the entire curve. -/
theorem properSmoothCurve_markedDivisorIdeal_lineCharts [Nontrivial X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (hdim : topologicalKrullDim X ≤ 1)
    (x : X) (hx : IsClosed ({x} : Set X)) (a : ℕ)
    (r : X) (hr : IsClosed ({r} : Set X)) (b : ℕ) :
    schemeLineCharts (schemeEffectiveDivisorIdeal (schemeMarkedDivisorIdeal x hx a r hr b)) := by
  have := properScheme_isNoetherian_overField p
  intro y
  by_cases hyx : y = x
  · subst y
    obtain ⟨d, hd, hm⟩ := smoothCurve_closedPoint_exists_parameter p hdim x hx
    exact schemeMarkedDivisorIdeal_hasFrameAt hdim x hx a r hr b d hd hm
  by_cases hyr : y = r
  · subst y
    obtain ⟨d, hd, hm⟩ := smoothCurve_closedPoint_exists_parameter p hdim r hr
    have hswap : schemeMarkedDivisorIdeal x hx a r hr b = schemeMarkedDivisorIdeal r hr b x hx a := mul_comm _ _
    rw [hswap]
    exact schemeMarkedDivisorIdeal_hasFrameAt hdim r hr b x hx a d hd hm
  let U : X.Opens := ⟨(({x} : Set X) ∪ {r})ᶜ, (hx.union hr).isOpen_compl⟩
  have hy : y ∈ U := fun h => h.elim hyx hyr
  obtain ⟨W, hW, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset (X := X) hy
  let : Nonempty W := ⟨⟨y, hyW⟩⟩
  apply schemeDivisorIdealHasFrameAt_of_affineEquation _ y ⟨W, hW⟩ hyW 1 one_ne_zero
  have hxW : x ∉ W := fun h => hWU h (Or.inl rfl)
  have hrW : r ∉ W := fun h => hWU h (Or.inr rfl)
  change ((schemeMarkedPointIdeal x hx).ideal _) ^ a * ((schemeMarkedPointIdeal r hr).ideal _) ^ b = _
  rw [markedPointIdeal_ideal_off x hx _ hxW, markedPointIdeal_ideal_off r hr _ hrW,
    ← Ideal.one_eq_top, Ideal.span_singleton_one, one_pow, one_pow, mul_one, Ideal.one_eq_top]

end Curve

end Normalizer
