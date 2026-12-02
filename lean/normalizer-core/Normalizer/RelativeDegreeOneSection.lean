import Normalizer.FiniteSchemeSections
import Normalizer.SmoothCurveAffineCover
import Normalizer.SectionDegreeFormula
import Normalizer.RelativeLineCohomology
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.LocalRing.Module

/-! A degree-one closed divisor on a proper family gives a section over its entire base. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
universe u
variable {B X Z : Scheme.{u}} {k : Type u} [Field k]

/-- A finite scheme over a field with exactly one independent global function
is isomorphic to the field spectrum by its specified structure morphism. -/
theorem finiteScheme_isIso_of_globalFunctions_finrank_one (q : Z ⟶ Spec (.of k)) [IsFinite q]
    (hone : letI := schemeGlobalFunctionsAlgebra q; Module.finrank k Γ(Z, ⊤) = 1) : IsIso q := by
  let := schemeGlobalFunctionsAlgebra q
  have hbij : Function.Bijective (schemeConstantMap q) := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone
  let e := Scheme.ΓSpecIso (.of k)
  have hcomp : IsIso (e.inv ≫ q.appTop) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso q.appTop := (isIso_comp_left_iff e.inv _).mp hcomp
  have : IsAffine Z := isAffine_of_isAffineHom q
  apply (isIso_comp_right_iff _ (Spec (.of k)).isoSpec.hom).mp
  rw [← Scheme.isoSpec_hom_naturality]
  infer_instance

/-- The numerical input is the dimension of the actual fibre algebra over
its own residue field; it counts scheme-theoretic multiplicities. -/
abbrev schemeFibreAlgebraDimension (q : Z ⟶ B) (b : B) : ℕ :=
  letI := schemeGlobalFunctionsAlgebra (k := ↑(B.residueField b)) (q.fiberToSpecResidueField b)
  Module.finrank (B.residueField b) Γ(q.fiber b, ⊤)

/-- For a finite flat family on a connected base, one fibre of length one
forces the whole structure morphism to be an isomorphism. -/
theorem finiteFlat_isIso_of_one_fibre [PreconnectedSpace B] (q : Z ⟶ B)
    [Flat q] [IsFinite q] [LocallyOfFinitePresentation q] (b : B)
    (hone : schemeFibreAlgebraDimension q b = 1) : IsIso q := by
  have hfin : IsFinite (q.fiberToSpecResidueField b) :=
    inferInstanceAs (IsFinite (Limits.pullback.snd q (B.fromSpecResidueField b)))
  have hf := finiteScheme_isIso_of_globalFunctions_finrank_one (k := ↑(B.residueField b)) (q.fiberToSpecResidueField b) hone
  let t := IsLocalRing.closedPoint (B.residueField b)
  have h := congrFun (Scheme.Hom.finrank_eq_one_of_isIso (q.fiberToSpecResidueField b)) t
  change (Limits.pullback.snd q (B.fromSpecResidueField b)).finrank t = 1 at h
  rw [Scheme.Hom.finrank_pullback_snd, Scheme.fromSpecResidueField_apply] at h
  apply (Scheme.Hom.isIso_iff_finrank_eq q).mpr
  ext y
  exact ((q.isLocallyConstant_finrank).apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ y) (Set.mem_univ b)).trans h

/-- A closed divisor in a proper family with finite point fibres, flat over
the connected base and of length one on one scheme fibre, is the image of a
section. Its structure morphism is inverse to the displayed factorization. -/
theorem properFamily_degreeOneDivisor_section [PreconnectedSpace B]
    (π : X ⟶ B) [IsProper π] (D : X.IdealSheafData)
    [Flat (D.subschemeι ≫ π)] [LocallyOfFinitePresentation (D.subschemeι ≫ π)]
    (hfinite : ∀ b : B, ((D.subschemeι ≫ π) ⁻¹' {b}).Finite)
    (b : B) (hone : schemeFibreAlgebraDimension (D.subschemeι ≫ π) b = 1) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  let q := D.subschemeι ≫ π
  have : IsProper q := inferInstanceAs (IsProper (D.subschemeι ≫ π))
  have : LocallyQuasiFinite q := LocallyQuasiFinite.of_finite_preimage_singleton q hfinite
  have : IsFinite q := IsFinite.of_isProper_of_locallyQuasiFinite q
  have : IsIso q := finiteFlat_isIso_of_one_fibre q b hone
  let u := (asIso q).symm
  exact ⟨u.hom ≫ D.subschemeι, u, by rw [Category.assoc]; exact u.hom_inv_id, rfl, rfl⟩

private theorem algebraMap_surjective_of_residueFibres {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S]
    (hf : ∀ p : PrimeSpectrum R, Function.Surjective (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S))) :
    Function.Surjective (algebraMap R S) := by
  let I := LinearMap.range (Algebra.linearMap R S)
  let Q := S ⧸ I
  suffices h : Subsingleton Q by
    intro s
    exact (Submodule.Quotient.mk_eq_zero I).mp (Subsingleton.elim (I.mkQ s) 0)
  apply (Module.support_eq_empty_iff (R := R) (M := Q)).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hn := (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := Q) p).mp hp
  apply @not_subsingleton _ hn
  let K := p.asIdeal.ResidueField
  have hzero (z : K ⊗[R] Q) : z = 0 := by
    obtain ⟨w, rfl⟩ := I.mkQ.lTensor_surjective K I.mkQ_surjective z
    obtain ⟨a, rfl⟩ := hf p w
    change a ⊗ₜ[R] I.mkQ (1 : S) = 0
    suffices h : I.mkQ (1 : S) = 0 by rw [h, TensorProduct.tmul_zero]
    exact (Submodule.Quotient.mk_eq_zero I).mpr ⟨1, map_one (algebraMap R S)⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

/-- A finite morphism whose residue-field fibres are single reduced rational
points is a closed immersion, even over a base with nilpotents. -/
theorem finite_isClosedImmersion_of_fibre_isIso (q : Z ⟶ B) [IsFinite q]
    (hf : ∀ b : B, IsIso (q.fiberToSpecResidueField b)) : IsClosedImmersion q := by
  wlog hB : ∃ R, B = Spec R generalizing Z B
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) B.affineCover]
    intro i
    dsimp only [Scheme.Cover.pullbackHom]
    apply this _ _ ⟨_, rfl⟩
    intro b
    exact (isPullback_fiberToSpecResidueField_of_isPullback (.of_hasPullback q (B.affineCover.f i)) b).isIso_snd_of_isIso (hf _)
  obtain ⟨R, rfl⟩ := hB
  wlog hZ : ∃ S, Z = Spec S generalizing Z
  · have haff : IsAffine Z := isAffine_of_isAffineHom q
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion Z.isoSpec.inv]
    apply this _ _ ⟨_, rfl⟩
    intro b
    have hs : IsPullback Z.isoSpec.inv (Z.isoSpec.inv ≫ q) q (𝟙 _) := IsPullback.of_horiz_isIso (by simp)
    exact (isPullback_fiberToSpecResidueField_of_isPullback hs b).isIso_snd_of_isIso (hf _)
  obtain ⟨S, rfl⟩ := hZ
  obtain ⟨φ, rfl⟩ := Spec.map_surjective q
  have hfin : φ.hom.Finite := by simpa only [IsFinite.SpecMap_iff] using ‹IsFinite (Spec.map φ)›
  let := φ.hom.toAlgebra
  have : Module.Finite R S := hfin
  apply IsClosedImmersion.spec_of_surjective
  apply algebraMap_surjective_of_residueFibres (R := R) (S := S)
  intro b
  let ψ := CommRingCat.ofHom (algebraMap b.asIdeal.ResidueField (b.asIdeal.Fiber S))
  have hψ : IsIso (Spec.map ψ) := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (Spec.fiberToSpecResidueFieldIso R S b)).mp (hf b)
  exact (isIso_SpecMap_iff.mp hψ).surjective

/-- Finite, degree-one fibre algebras identify a morphism with its base when
the base is reduced. Flatness follows from the resulting isomorphism. -/
theorem finite_isIso_of_all_fibreDimensions_one [IsReduced B] (q : Z ⟶ B) [IsFinite q]
    (hone : ∀ b : B, schemeFibreAlgebraDimension q b = 1) : IsIso q := by
  have h (b : B) : IsIso (q.fiberToSpecResidueField b) := by
    have : IsFinite (q.fiberToSpecResidueField b) :=
      inferInstanceAs (IsFinite (Limits.pullback.snd q (B.fromSpecResidueField b)))
    exact finiteScheme_isIso_of_globalFunctions_finrank_one (k := ↑(B.residueField b)) _ (hone b)
  have : IsClosedImmersion q := finite_isClosedImmersion_of_fibre_isIso q h
  have : Surjective q := ⟨fun b => by
    let t := IsLocalRing.closedPoint (B.residueField b)
    obtain ⟨z, _⟩ := (q.fiberToSpecResidueField b).surjective t
    exact ⟨q.fiberι b z, ((q.range_fiberι b).subset ⟨z, rfl⟩ : _ ∈ ({b} : Set B))⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective q

/-- On a reduced base, a relative divisor in a proper family with finite
point fibres of scheme-theoretic length one is the image of a section over
that entire base. No flatness or connectedness input is needed. -/
theorem properFamily_degreeOneDivisor_section_of_reduced [IsReduced B]
    (π : X ⟶ B) [IsProper π] (D : X.IdealSheafData)
    (hfinite : ∀ b : B, ((D.subschemeι ≫ π) ⁻¹' {b}).Finite)
    (hone : ∀ b : B, schemeFibreAlgebraDimension (D.subschemeι ≫ π) b = 1) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  let q := D.subschemeι ≫ π
  have : IsProper q := inferInstanceAs (IsProper (D.subschemeι ≫ π))
  have : LocallyQuasiFinite q := LocallyQuasiFinite.of_finite_preimage_singleton q hfinite
  have : IsFinite q := IsFinite.of_isProper_of_locallyQuasiFinite q
  have : IsIso q := finite_isIso_of_all_fibreDimensions_one q hone
  let u := (asIso q).symm
  exact ⟨u.hom ≫ D.subschemeι, u, by rw [Category.assoc]; exact u.hom_inv_id, rfl, rfl⟩

/-- In a proper family of irreducible curves, the composite from a closed
subscheme is finite if the subscheme omits a point on every fibre. -/
theorem properCurveFamily_divisor_isFinite_of_properFibreSupport
    (π : X ⟶ B) [IsProper π] (D : X.IdealSheafData)
    [∀ b : B, IrreducibleSpace (π.fiber b)] (hdim : ∀ b : B, topologicalKrullDim (π.fiber b) ≤ 1)
    (hproper : ∀ b : B, ∃ x : π.fiber b, π.fiberι b x ∉ D.support) :
    IsFinite (D.subschemeι ≫ π) := by
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨inferInstance, ?_⟩
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro b
  have : IsProper (π.fiberToSpecResidueField b) :=
    inferInstanceAs (IsProper (Limits.pullback.snd π (B.fromSpecResidueField b)))
  have := properScheme_isNoetherian_overField (π.fiberToSpecResidueField b)
  let T : Set (π.fiber b) := π.fiberι b ⁻¹' D.support
  have hT : T ≠ Set.univ := by
    obtain ⟨x, hx⟩ := hproper b
    exact fun he => hx (show x ∈ T from he ▸ Set.mem_univ x)
  have hfin := curve_properClosedSubset_finite (hdim b) T (D.support.isClosed.preimage (π.fiberι b).continuous) hT
  apply (Set.finite_image_iff D.subschemeι.isClosedEmbedding.injective.injOn).mp
  apply (hfin.image (π.fiberι b)).subset
  rintro y ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ := (π.range_fiberι b).superset (show D.subschemeι z ∈ π ⁻¹' {b} from hz)
  refine ⟨w, ?_, hw⟩
  change π.fiberι b w ∈ D.support
  rw [hw]
  exact D.range_subschemeι.subset (Set.mem_range_self z)

/-- A fibrewise degree-one effective divisor in a proper family of irreducible
curves over a reduced base is the scheme-theoretic image of a global section.
Each curve fibre need only contain one point outside the divisor. -/
theorem properCurveFamily_degreeOneDivisor_section [IsReduced B]
    (π : X ⟶ B) [IsProper π] (D : X.IdealSheafData)
    [∀ b : B, IrreducibleSpace (π.fiber b)] (hdim : ∀ b : B, topologicalKrullDim (π.fiber b) ≤ 1)
    (hproper : ∀ b : B, ∃ x : π.fiber b, π.fiberι b x ∉ D.support)
    (hone : ∀ b : B, schemeFibreAlgebraDimension (D.subschemeι ≫ π) b = 1) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  have := properCurveFamily_divisor_isFinite_of_properFibreSupport π D hdim hproper
  exact properFamily_degreeOneDivisor_section_of_reduced π D (D.subschemeι ≫ π).finite_preimage_singleton hone

section TestFibre

variable [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]
  (p : C ⟶ Spec (.of k)) [IsProper p] [Smooth p] (dimC : topologicalKrullDim C ≤ 1)
  (J : C.Modules) (s : Γ(J, ⊤)) (hs : s ≠ 0)
  {ι : Type u} [Finite ι] (U : ι → C.Opens) [∀ i, QuasiCompact (U i).ι]
  (e : ∀ i, (SheafOfModules.unit C.ringCatSheaf).over (U i) ≅ J.over (U i)) (hU : iSup U = ⊤)
local notation "Zs" => schemeSectionZeroScheme (schemeSectionDualEvaluation J s)
  U (fun i => schemeDualLineFrameIso J (e i)) hU
local notation "ιs" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation J s)
  U (fun i => schemeDualLineFrameIso J (e i)) hU

include hs dimC

/-- The actual zero scheme of a nonzero section of a degree-one line is a
single reduced rational point, including its scheme structure. -/
theorem properSmoothCurve_degreeOne_sectionZero_isIso (hd : schemeCohomologicalLineDegree p J = 1) :
    IsIso (ιs ≫ p) := by
  have := schemeSectionZeroScheme_isFinite_of_ne_zero J s U hU e hs p dimC
  apply finiteScheme_isIso_of_globalFunctions_finrank_one
  let := schemeGlobalFunctionsAlgebra (ιs ≫ p)
  have hl := properSmoothCurve_section_degree_eq_length p J s U e hU hs dimC
  exact_mod_cast hl.symm.trans hd

/-- A Cartesian comparison with the actual zero scheme transfers ordinary
line degree one to the geometric-fibre isomorphism used for descent. -/
theorem degreeOne_sectionZero_cartesian_fibre_isIso (q : Z ⟶ B)
    (point : Spec (.of k) ⟶ B) (j : Zs ⟶ Z)
    (cartesian : IsPullback j (ιs ≫ p) q point) (hd : schemeCohomologicalLineDegree p J = 1) :
    IsIso (Limits.pullback.snd q point) := by
  have hiso := properSmoothCurve_degreeOne_sectionZero_isIso p dimC J s hs U e hU hd
  apply (isIso_comp_left_iff cartesian.isoPullback.hom _).mp
  rwa [cartesian.isoPullback_hom_snd]

/-- One Cartesian test fibre with a nonzero section of an ordinary degree-one
line suffices for the full relative divisor to be a section, provided its
structure map is flat of locally finite presentation over a connected base. -/
theorem properFamily_section_of_degreeOne_zeroScheme_testFibre [PreconnectedSpace B]
    (π : X ⟶ B) [IsProper π] (D : X.IdealSheafData)
    [Flat (D.subschemeι ≫ π)] [LocallyOfFinitePresentation (D.subschemeι ≫ π)]
    (hfinite : ∀ b : B, ((D.subschemeι ≫ π) ⁻¹' {b}).Finite)
    (point : Spec (.of k) ⟶ B) (j : Zs ⟶ D.subscheme)
    (cartesian : IsPullback j (ιs ≫ p) (D.subschemeι ≫ π) point)
    (hd : schemeCohomologicalLineDegree p J = 1) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  let q := D.subschemeι ≫ π
  have : IsProper q := inferInstanceAs (IsProper (D.subschemeι ≫ π))
  have : LocallyQuasiFinite q := LocallyQuasiFinite.of_finite_preimage_singleton q hfinite
  have : IsFinite q := IsFinite.of_isProper_of_locallyQuasiFinite q
  have := properSmoothCurve_degreeOne_sectionZero_isIso p dimC J s hs U e hU hd
  let t := IsLocalRing.closedPoint k
  have h := Scheme.Hom.finrank_of_isPullback j (ιs ≫ p) q point cartesian t
  rw [Scheme.Hom.finrank_eq_one_of_isIso (ιs ≫ p), Pi.one_apply] at h
  have : IsIso q := (Scheme.Hom.isIso_iff_finrank_eq q).mpr (funext fun b =>
    ((q.isLocallyConstant_finrank).apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ b) (Set.mem_univ (point t))).trans h.symm)
  let u := (asIso q).symm
  exact ⟨u.hom ≫ D.subschemeι, u, by rw [Category.assoc]; exact u.hom_inv_id, rfl, rfl⟩

end TestFibre

private theorem fibre_isIso_of_geometricFibre_isIso (q : Z ⟶ B) (b : B)
    (h : IsIso (schemeGeometricFibreMap q b)) : IsIso (q.fiberToSpecResidueField b) := by
  let K := B.residueField b
  let φ := CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  let t := Spec.map φ
  have hflat : φ.hom.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff φ).mpr hflat
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (g := t) ⟨⟨hsurj, hflat⟩, inferInstance⟩
  change IsIso (Limits.pullback.snd (Limits.pullback.snd q (B.fromSpecResidueField b)) t)
  have : IsIso (Limits.pullback.snd q (t ≫ B.fromSpecResidueField b)) := h
  rw [← Limits.pullbackLeftPullbackSndIso_hom_snd]
  infer_instance

/-- Over a reduced base, a proper morphism with geometric fibres single
reduced rational points is an isomorphism. Finiteness and flatness follow. -/
theorem proper_isIso_of_geometricFibre_isIso [IsReduced B] (q : Z ⟶ B) [IsProper q]
    (h : ∀ b : B, IsIso (schemeGeometricFibreMap q b)) : IsIso q := by
  have hres (b : B) := fibre_isIso_of_geometricFibre_isIso q b (h b)
  have : LocallyQuasiFinite q := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro b
    have : Subsingleton (q.fiber b) := (q.fiberToSpecResidueField b).isOpenEmbedding.injective.subsingleton
    rw [← q.range_fiberι b]
    exact Set.finite_range _
  have : IsFinite q := IsFinite.of_isProper_of_locallyQuasiFinite q
  have : IsClosedImmersion q := finite_isClosedImmersion_of_fibre_isIso q hres
  have : Surjective q := ⟨fun b => by
    obtain ⟨z, _⟩ := (q.fiberToSpecResidueField b).surjective (IsLocalRing.closedPoint (B.residueField b))
    exact ⟨q.fiberι b z, (q.range_fiberι b).subset ⟨z, rfl⟩⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective q

/-- A relative closed divisor that cuts out one reduced point on each
geometric fibre is exactly the image of a section of the full family. -/
theorem properFamily_section_of_geometricFibre_isIso [IsReduced B]
    (π : X ⟶ B) [IsProper π] (D : X.IdealSheafData)
    (h : ∀ b : B, IsIso (schemeGeometricFibreMap (D.subschemeι ≫ π) b)) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  have := proper_isIso_of_geometricFibre_isIso (D.subschemeι ≫ π) h
  let u := (asIso (D.subschemeι ≫ π)).symm
  exact ⟨u.hom ≫ D.subschemeι, u, by rw [Category.assoc]; exact u.hom_inv_id, rfl, rfl⟩

/-- Restricting the divisor ideal to a test fibre computes the actual base
change of the divisor, by the closed-subscheme pullback isomorphism. -/
theorem relativeDivisor_fibre_isIso_of_comap {T : Scheme.{u}} (π : X ⟶ B)
    (D : X.IdealSheafData) (point : T ⟶ B)
    (h : IsIso ((D.comap (Limits.pullback.fst π point)).subschemeι ≫ Limits.pullback.snd π point)) :
    IsIso (Limits.pullback.snd (D.subschemeι ≫ π) point) := by
  let f := Limits.pullback.fst π point
  let e := D.comapIso f ≪≫ Limits.pullbackSymmetry f D.subschemeι ≪≫
    Limits.pullbackRightPullbackFstIso π point D.subschemeι
  apply (isIso_comp_left_iff e.hom _).mp
  simpa [e, f] using h

/-- On an integral base, a relative divisor whose geometric fibre ideals
are the zero ideals of nonzero sections of one relative line is a global
section when the line has locally constant degree and generic degree one.
All flatness, finiteness, fibre lengths and Cartesian comparisons of
subschemes are derived. -/
theorem properSmoothFamily_section_of_geometricFibreZeroIdeals [IsIntegral B]
    (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (D : X.IdealSheafData) (J : X.Modules) (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (dconst : IsLocallyConstant (schemeGeometricFibreLineDegree π J))
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (s : ∀ b : B, Γ(schemeGeometricFibreModule π J b, ⊤)) (hs : ∀ b, s b ≠ 0)
    {ι : B → Type u} [∀ b, Finite (ι b)] (U : ∀ b : B, ι b → (schemeGeometricFibreAt π b).Opens)
    [∀ b i, QuasiCompact (U b i).ι]
    (e : ∀ b i, (SheafOfModules.unit (schemeGeometricFibreAt π b).ringCatSheaf).over (U b i) ≅
      (schemeGeometricFibreModule π J b).over (U b i)) (hU : ∀ b, iSup (U b) = ⊤)
    (hD : ∀ b, D.comap (Limits.pullback.fst π (schemeGeometricPointAt B b)) =
      schemeSectionZeroIdeal (schemeSectionDualEvaluation _ (s b)) (U b)
        (fun i => schemeDualLineFrameIso _ (e b i)) (hU b)) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  apply properFamily_section_of_geometricFibre_isIso π D
  intro b
  have : IsIntegral (schemeGeometricFibreAt π b) :=
    GeometricallyIntegral.geometrically_isIntegral (f := π) (schemeGeometricPointAt B b)
      (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) (.of_hasPullback _ _)
  have hb : schemeGeometricFibreLineDegree π J b = 1 :=
    (dconst.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ b) (Set.mem_univ _)).trans degree
  apply relativeDivisor_fibre_isIso_of_comap π D (schemeGeometricPointAt B b)
  rw [hD b]
  exact properSmoothCurve_degreeOne_sectionZero_isIso (schemeGeometricFibreMap π b) (dimC b)
    (schemeGeometricFibreModule π J b) (s b) (hs b) (U b) (e b) (hU b) hb

/-- The base ideal of the complete linear system on an open: all evaluations
of global sections against all local dual sections generate this ideal. -/
def schemeCompleteLinearSystemBaseIdealOn (L : X.Modules) (V : X.Opens) : Ideal Γ(X, V) :=
  ⨆ t : Γ(L, ⊤), schemeSectionImageIdeal (schemeSectionDualEvaluation L t) V

/-- In a one-dimensional space of sections the base ideal is exactly the
evaluation image of any nonzero generator. -/
theorem schemeCompleteLinearSystemBaseIdealOn_eq_of_generator (p : X ⟶ Spec (.of k)) (L : X.Modules)
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (h₀ : letI := schemeGlobalSectionsModuleOfMorphism p L
      Module.finrank k Γ(L, ⊤) = 1) (V : X.Opens) :
    schemeCompleteLinearSystemBaseIdealOn L V = schemeSectionImageIdeal (schemeSectionDualEvaluation L s) V := by
  let := schemeGlobalSectionsModuleOfMorphism p L
  apply le_antisymm (iSup_le ?_) (le_iSup _ s)
  intro t
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h₀ hs t
  intro r hr
  obtain ⟨m, rfl⟩ := (mem_schemeSectionImageIdeal _ _ _).mp hr
  let a := schemeConstantMap p c
  let a' := X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op a
  have heq : (schemeSectionDualEvaluation L (a • s)).val.app (.op V) m =
      HMul.hMul (α := Γ(X, V)) (β := Γ(X, V)) (γ := Γ(X, V)) a'
        ((schemeSectionDualEvaluation L s).val.app (.op V) m) := by
    dsimp only [schemeSectionDualEvaluation_app, schemeSectionDualEvaluationAt, LinearMap.coe_mk, AddHom.coe_mk]
    erw [L.val.map_smul, map_smul]
    rfl
  change (schemeSectionDualEvaluation L (a • s)).val.app (.op V) m ∈ _
  rw [heq]
  exact (schemeSectionImageIdeal (schemeSectionDualEvaluation L s) V).mul_mem_left a' ⟨m, rfl⟩

private theorem zeroIdeal_eq_of_completeLinearSystem (p : X ⟶ Spec (.of k)) (L : X.Modules)
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (h₀ : letI := schemeGlobalSectionsModuleOfMorphism p L
      Module.finrank k Γ(L, ⊤) = 1) (D : X.IdealSheafData)
    (hd : ∀ V : X.affineOpens, D.ideal V = schemeCompleteLinearSystemBaseIdealOn L V.1)
    {ι : Type u} [Finite ι] (U : ι → X.Opens) [∀ i, QuasiCompact (U i).ι]
    (e : ∀ i, (SheafOfModules.unit X.ringCatSheaf).over (U i) ≅ L.over (U i)) (hU : iSup U = ⊤) :
    D = schemeSectionZeroIdeal (schemeSectionDualEvaluation L s) U (fun i => schemeDualLineFrameIso L (e i)) hU := by
  have hx (x : X) : ∃ (i : ι) (W : X.affineOpens), x ∈ W.1 ∧ W.1 ≤ U i := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    obtain ⟨T, hT, hx, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) hi
    exact ⟨i, ⟨T,hT⟩, hx, hsub⟩
  choose i W hxW hsub using hx
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top W (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hxW x⟩)
  intro x
  rw [hd, schemeCompleteLinearSystemBaseIdealOn_eq_of_generator p L s hs h₀,
    schemeSectionZeroIdeal_ideal_of_le _ _ _ _ (i x) (W x) (hsub x)]

/-- A full-family relative divisor is a section if its restrictions to the
geometric fibres are the base ideals of the complete linear systems of the
specified line. The cohomological family hypotheses produce one-dimensional
section spaces, and the proof constructs generators and local frames. -/
theorem properSmoothFamily_section_of_geometricFibreBaseIdeals [IsIntegral B]
    (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π]
    (D : X.IdealSheafData) (J : X.Modules) (hJ : schemeLineCharts J)
    (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b)
    (usc : UpperSemicontinuous (schemeGeometricFibreCohomologyDimension π J 0))
    (dconst : IsLocallyConstant (schemeGeometricFibreLineDegree π J))
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0)
    (baseChange : ∀ b (V : (schemeGeometricFibreAt π b).affineOpens),
      (D.comap (Limits.pullback.fst π (schemeGeometricPointAt B b))).ideal V =
        schemeCompleteLinearSystemBaseIdealOn (schemeGeometricFibreModule π J b) V.1) :
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π := by
  apply properFamily_section_of_geometricFibre_isIso π D
  intro b
  let C := schemeGeometricFibreAt π b
  let L := schemeGeometricFibreModule π J b
  let q := schemeGeometricFibreMap π b
  let K := AlgebraicClosure (B.residueField b)
  have : IsIntegral C := GeometricallyIntegral.geometrically_isIntegral (f := π) (schemeGeometricPointAt B b)
    (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) (.of_hasPullback _ _)
  have := properScheme_isNoetherian_overField q
  let := schemeGlobalSectionsModuleOfMorphism q L
  let := schemeModuleCohomologyModule q L 0
  have hcoh := (properSmoothFamily_effectiveDegreeOneLine_geometricFibreCohomology π J hJ dimC genus
    usc dconst degree effective b).1
  have heq : schemeGeometricFibreCohomologyDimension π J 0 b = Module.finrank K Γ(L, ⊤) :=
    (schemeModuleCohomologyEquiv₀ q L).finrank_eq
  have h₀ : Module.finrank K Γ(L, ⊤) = 1 := heq.symm.trans hcoh
  have : Nontrivial Γ(L, ⊤) := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K Γ(L, ⊤))
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(L, ⊤))
  obtain ⟨_, U, hU, ⟨e⟩⟩ := exists_finite_lineCharts L (schemePullback_lineCharts _ J hJ)
  have hI := zeroIdeal_eq_of_completeLinearSystem q L s hs h₀ _ (baseChange b) U e hU
  apply relativeDivisor_fibre_isIso_of_comap π D (schemeGeometricPointAt B b)
  rw [hI]
  apply properSmoothCurve_degreeOne_sectionZero_isIso q (dimC b) L s hs U e hU
  exact (dconst.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ b) (Set.mem_univ _)).trans degree

local notation "rcO" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

/-- The evaluation morphism of the actual relative direct image, defined as
the counit of pullback and pushforward of module sheaves. -/
def schemeRelativeEvaluation (π : X ⟶ B) (J : X.Modules) :
    (Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J) ⟶ J :=
  (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app J

/-- The actual relative evaluation, viewed as a global section of its Hom line. -/
def schemeRelativeEvaluationSection (π : X ⟶ B) (J : X.Modules) :
    Γ(moduleHomSheaf ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J)) J rcO, ⊤) :=
  (moduleHomOverEquiv _ _ rcO ⊤).symm ((schemeRelativeEvaluation π J).over ⊤)

/-- The zero ideal of the relative evaluation. In line frames it is the
principal ideal of the counit's single coefficient. A finite cover is
constructed from local triviality on the Noetherian total space. -/
def schemeRelativeEvaluationZeroIdeal [IsNoetherian X] (π : X ⟶ B) (J : X.Modules)
    (hJ : schemeLineCharts J) (hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J)) :
    X.IdealSheafData := by
  let A := (Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J)
  let L := moduleHomSheaf A J rcO
  have hl : schemeLineCharts L := schemeLineCharts_internalHom A J (schemePullback_lineCharts π _ hpush) hJ
  let t := (exists_finite_lineCharts L hl).choose
  let U : t → X.Opens := (exists_finite_lineCharts L hl).choose_spec.choose
  have hU : iSup U = ⊤ := (exists_finite_lineCharts L hl).choose_spec.choose_spec.1
  let e := (exists_finite_lineCharts L hl).choose_spec.choose_spec.2.some
  exact schemeSectionZeroIdeal (schemeSectionDualEvaluation L (schemeRelativeEvaluationSection π J)) U
    (fun i => schemeDualLineFrameIso L (e i)) hU

/-- The zero ideal of the relative counit can be calculated in any finite
line-frame cover, independently of the cover used to define it. -/
theorem schemeRelativeEvaluationZeroIdeal_eq_on_charts [IsNoetherian X]
    (π : X ⟶ B) (J : X.Modules) (hJ : schemeLineCharts J)
    (hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J))
    {ι : Type u} [Finite ι] (U : ι → X.Opens) [∀ i, QuasiCompact (U i).ι]
    (e : ∀ i, (SheafOfModules.unit X.ringCatSheaf).over (U i) ≅ (moduleHomSheaf ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J)) J rcO).over (U i))
    (hU : iSup U = ⊤) :
    schemeRelativeEvaluationZeroIdeal π J hJ hpush =
      schemeSectionZeroIdeal (schemeSectionDualEvaluation _ (schemeRelativeEvaluationSection π J)) U
        (fun i => schemeDualLineFrameIso _ (e i)) hU := by
  let A := (Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward π).obj J)
  let L := moduleHomSheaf A J rcO
  have hl : schemeLineCharts L := schemeLineCharts_internalHom A J (schemePullback_lineCharts π _ hpush) hJ
  let t := (exists_finite_lineCharts L hl).choose
  let V : t → X.Opens := (exists_finite_lineCharts L hl).choose_spec.choose
  have hV : iSup V = ⊤ := (exists_finite_lineCharts L hl).choose_spec.choose_spec.1
  let d := (exists_finite_lineCharts L hl).choose_spec.choose_spec.2.some
  let φ := schemeSectionDualEvaluation L (schemeRelativeEvaluationSection π J)
  change schemeSectionZeroIdeal φ V (fun i => schemeDualLineFrameIso L (d i)) hV = _
  have h (x : X) : ∃ (i : ι) (j : t) (W : X.affineOpens), x ∈ W.1 ∧ W.1 ≤ U i ⊓ V j := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hV.ge (Set.mem_univ x))
    obtain ⟨T, hT, hmem, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X)
      (show x ∈ U i ⊓ V j from ⟨hi, hj⟩)
    exact ⟨i, j, ⟨T, hT⟩, hmem, hsub⟩
  choose i j W hW hsub using h
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top W (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hW x⟩)
  intro x
  rw [schemeSectionZeroIdeal_ideal_of_le _ _ _ _ (j x) (W x) ((hsub x).trans inf_le_right),
    schemeSectionZeroIdeal_ideal_of_le _ _ _ _ (i x) (W x) ((hsub x).trans inf_le_left)]

/-- The whole-family section is cut out by the actual relative-evaluation
counit. The comparison hypothesis identifies its geometric fibre ideal
with the ideal of the complete fibre linear system. -/
theorem properSmoothFamily_relativeEvaluationZero_section [IsIntegral B] [IsNoetherian X]
    (π : X ⟶ B) [IsProper π] [Smooth π] [GeometricallyIntegral π] (J : X.Modules)
    (hJ : schemeLineCharts J) (hpush : schemeLineCharts ((Scheme.Modules.pushforward π).obj J))
    (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1)
    (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b)
    (usc : UpperSemicontinuous (schemeGeometricFibreCohomologyDimension π J 0))
    (dconst : IsLocallyConstant (schemeGeometricFibreLineDegree π J))
    (degree : schemeGeometricFibreLineDegree π J (genericPoint B) = 1)
    (effective : ∃ s : Γ(schemeGeometricFibreModule π J (genericPoint B), ⊤), s ≠ 0)
    (baseChange : ∀ b (V : (schemeGeometricFibreAt π b).affineOpens),
      ((schemeRelativeEvaluationZeroIdeal π J hJ hpush).comap
        (Limits.pullback.fst π (schemeGeometricPointAt B b))).ideal V =
        schemeCompleteLinearSystemBaseIdealOn (schemeGeometricFibreModule π J b) V.1) :
    let D := schemeRelativeEvaluationZeroIdeal π J hJ hpush
    ∃ (σ : B ⟶ X) (u : B ≅ D.subscheme), σ ≫ π = 𝟙 B ∧
      u.hom ≫ D.subschemeι = σ ∧ u.inv = D.subschemeι ≫ π :=
  properSmoothFamily_section_of_geometricFibreBaseIdeals π (schemeRelativeEvaluationZeroIdeal π J hJ hpush)
    J hJ dimC genus usc dconst degree effective baseChange

end Normalizer
