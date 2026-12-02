import Normalizer.MarkedSectionSmoothCharts
import Normalizer.SmoothSectionEquation
import Normalizer.MarkedDivisorSections

/-! The ideal of a section of a smooth relative curve is invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
variable {X B : Scheme.{u}}

/-- Outside the closed support an ideal sheaf has the unit ideal as a local equation. -/
theorem schemeDivisorIdealHasFrameAt_off_support [IsIntegral X] (D : X.IdealSheafData) (x : X)
    (hx : x ∉ D.support) : schemeDivisorIdealHasFrameAt D x := by
  let U : X.Opens := ⟨(D.support : Set X)ᶜ,D.support.isClosed.isOpen_compl⟩
  obtain ⟨W,hW,hxW,hWU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (show x ∈ U from hx)
  let V : X.affineOpens := ⟨W,hW⟩
  have : Nonempty W := ⟨⟨x,hxW⟩⟩
  apply schemeDivisorIdealHasFrameAt_of_affineEquation D x V hxW 1 one_ne_zero
  rw [Ideal.span_singleton_one]
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hy := hW.fromSpec_image_zeroLocus _ ▸ (Set.mem_image_of_mem hW.fromSpec hq)
  exact hWU hy.2 (D.zeroLocus_inter_subset_supportSet V hy)

/-- On a chart containing the section over its base open, its ideal is the kernel of the retraction. -/
theorem schemeMarkedSection_ideal_on_splitChart (p : B ⟶ X) [QuasiCompact p] (V : X.affineOpens) (U : B.Opens)
    (eq : p ⁻¹ᵁ V.1 = U) (h : U ≤ p ⁻¹ᵁ V.1) : p.ker.ideal V = RingHom.ker (p.appLE V.1 U h).hom := by
  subst U
  simp [Scheme.Hom.appLE]

private theorem app_one_of_splitChart (p : B ⟶ X) (V : X.Opens) (U : B.Opens)
    (eq : p ⁻¹ᵁ V = U) (h : U ≤ p ⁻¹ᵁ V) (a : Γ(X,V)) (ha : p.appLE V U h a = 1) : p.app V a = 1 := by
  subst U
  simpa [Scheme.Hom.appLE] using ha

/-- Near a marking one split pair of affine charts carries a single nonzero equation of
the section. The chart of the total space contains the section over the whole base chart. -/
theorem smoothMarkedSection_exists_principalChart [IsIntegral X] (π : X ⟶ B) [IsSeparated π]
    [SmoothOfRelativeDimension 1 π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (b : B) :
    ∃ (U : B.affineOpens) (W : X.affineOpens) (g : Γ(X,W.1)),
      b ∈ U.1 ∧ W.1 ≤ π ⁻¹ᵁ U.1 ∧ p ⁻¹ᵁ W.1 = U.1 ∧ g ≠ 0 ∧ p.ker.ideal W = Ideal.span {g} := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  obtain ⟨U,V,hV,hU,hb,pre,sm,split⟩ := schemeMarkedSection_exists_splitSmoothChart π p hp b
  have hxV := hU hb
  have : Nonempty V.1 := ⟨⟨p b,hxV⟩⟩
  let η := (π.appLE U.1 V.1 hV).hom
  let : Algebra Γ(B,U.1) Γ(X,V.1) := η.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(B,U.1) Γ(X,V.1) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp sm
  let ε : Γ(X,V.1) →ₐ[Γ(B,U.1)] Γ(B,U.1) :=
    { (p.appLE V.1 U.1 hU).hom with commutes' := fun z => congrArg (fun k : Γ(B,U.1) ⟶ Γ(B,U.1) => k z) split }
  have kerEq : p.ker.ideal V = RingHom.ker ε.toRingHom := schemeMarkedSection_ideal_on_splitChart p V U.1 pre hU
  obtain ⟨t,ht,ht0,a,ha,eqn⟩ := smoothSection_exists_nonzero_equation ε
  have hpa := app_one_of_splitChart p V.1 U.1 pre hU a ha
  let W := X.affineBasicOpen (U := V) a
  have hxW : p b ∈ W.1 := by
    change b ∈ p ⁻¹ᵁ X.basicOpen a
    rwa [Scheme.preimage_basicOpen,hpa,Scheme.basicOpen_one]
  have : Nonempty W.1 := ⟨⟨p b,hxW⟩⟩
  let hWV : W.1 ≤ V.1 := X.affineBasicOpen_le _
  let res := (X.presheaf.map (homOfLE hWV).op).hom
  have preW : p ⁻¹ᵁ W.1 = U.1 := by
    change p ⁻¹ᵁ X.basicOpen a = _
    rw [Scheme.preimage_basicOpen,hpa,Scheme.basicOpen_one,pre]
  refine ⟨U,W,res t,hb,hWV.trans hV,preW,?_,?_⟩
  · exact fun hz => ht0 ((map_injective_of_isIntegral X (homOfLE hWV)) (hz.trans (map_zero res).symm))
  · rw [← p.ker.map_ideal (show W ≤ V from hWV),kerEq]
    exact sectionIdeal_map_eq_span_of_equation ε res ht (X.toRingedSpace.isUnit_res_basicOpen a) eqn

/-- The split principal chart can also be taken inside a prescribed neighborhood
of the section point, so it can carry a given line-bundle frame. -/
theorem smoothMarkedSection_exists_principalChart_le [IsIntegral X] (π : X ⟶ B) [IsSeparated π]
    [SmoothOfRelativeDimension 1 π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (b : B) (T : X.Opens) (hbT : p b ∈ T) :
    ∃ (U : B.affineOpens) (W : X.affineOpens) (g : Γ(X,W.1)),
      b ∈ U.1 ∧ W.1 ≤ T ∧ W.1 ≤ π ⁻¹ᵁ U.1 ∧ p ⁻¹ᵁ W.1 = U.1 ∧
        g ≠ 0 ∧ p.ker.ideal W = Ideal.span {g} := by
  have sec (z : B) : π (p z) = z := congrArg (fun f : B ⟶ B => f z) hp
  obtain ⟨U,V,t,hb,hVU,pre,ht,he⟩ := smoothMarkedSection_exists_principalChart π p hp b
  have hxV : p b ∈ V.1 := show b ∈ p ⁻¹ᵁ V.1 from pre ▸ hb
  obtain ⟨r,hr,hxr⟩ := V.2.exists_basicOpen_le ⟨p b,hbT⟩ hxV
  let s := p.appLE V.1 U.1 pre.ge r
  have hs : B.basicOpen s = p ⁻¹ᵁ X.basicOpen r := by
    simp only [s,Scheme.Hom.appLE,CommRingCat.comp_apply,Scheme.basicOpen_res,← Scheme.preimage_basicOpen]
    apply inf_eq_right.mpr
    exact pre ▸ fun x hx => X.basicOpen_le r hx
  let a := r * π.appLE U.1 V.1 hVU s
  have ha : X.basicOpen a = X.basicOpen r ⊓ π ⁻¹ᵁ B.basicOpen s := by
    simp [a,Scheme.basicOpen_mul,Scheme.Hom.appLE,← Scheme.preimage_basicOpen,← inf_assoc,
      inf_eq_left.mpr (X.basicOpen_le r)]
  have hpre : p ⁻¹ᵁ X.basicOpen a = B.basicOpen s := by
    ext x
    change p x ∈ X.basicOpen a ↔ _
    rw [ha]
    change (_ ∧ π (p x) ∈ B.basicOpen s) ↔ _
    rw [sec]
    exact ⟨And.right,fun h => ⟨show x ∈ p ⁻¹ᵁ X.basicOpen r from hs ▸ h,h⟩⟩
  let W := X.affineBasicOpen (U := V) a
  let res := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  have hbs : b ∈ B.basicOpen s := hs ▸ hxr
  have : Nonempty (X.basicOpen a) := ⟨⟨p b,show b ∈ p ⁻¹ᵁ X.basicOpen a from hpre ▸ hbs⟩⟩
  have hW : W.1 = X.basicOpen r ⊓ π ⁻¹ᵁ B.basicOpen s := ha
  refine ⟨⟨_,U.2.basicOpen s⟩,W,res t,hbs,hW ▸ inf_le_left.trans hr,hW ▸ inf_le_right,hpre,?_,?_⟩
  · exact fun hz => ht ((map_injective_of_isIntegral X (homOfLE (X.basicOpen_le a))) (hz.trans (map_zero res).symm))
  · rw [← p.ker.map_ideal (show W ≤ V from X.affineBasicOpen_le _),he,Ideal.map_span,Set.image_singleton]
    rfl

/-- The ideal of a section of a separated smooth relative curve on an integral total space
is invertible. The local equation is obtained from the conormal derivation. -/
theorem smoothMarkedSection_ideal_lineCharts [IsIntegral X] (π : X ⟶ B) [IsSeparated π]
    [SmoothOfRelativeDimension 1 π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) :
    schemeLineCharts (schemeEffectiveDivisorIdeal p.ker) := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  intro x
  by_cases hx : x ∈ Set.range p
  · obtain ⟨b,rfl⟩ := hx
    obtain ⟨U,W,g,hb,_,pre,hg,heq⟩ := smoothMarkedSection_exists_principalChart π p hp b
    exact schemeDivisorIdealHasFrameAt_of_affineEquation p.ker (p b) W (show b ∈ p ⁻¹ᵁ W.1 from pre ▸ hb) g hg heq
  · apply schemeDivisorIdealHasFrameAt_off_support
    change x ∉ (p.ker.support : Set X)
    rwa [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq]

end Normalizer
