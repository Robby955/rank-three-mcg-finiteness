import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Nakayama

/-! A section of a standard smooth affine curve has a principal equation near its image. -/
noncomputable section
namespace Normalizer
open scoped Pointwise
variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] (ε : C →ₐ[A] A)
local notation "I" => RingHom.ker ε.toRingHom

private def sectionIdealProjection : C →ₗ[A] I where
  toFun x := ⟨x - algebraMap A C (ε x), by simp [RingHom.mem_ker]⟩
  map_add' x y := Subtype.ext (by
    change x + y - algebraMap A C (ε (x + y)) =
      (x - algebraMap A C (ε x)) + (y - algebraMap A C (ε y))
    rw [map_add, map_add]
    abel)
  map_smul' r x := Subtype.ext (by
    change r • x - algebraMap A C (ε (r • x)) = r • (x - algebraMap A C (ε x))
    simp [Algebra.smul_def, mul_sub])

/-- The conormal derivation of an augmented algebra is the difference from its retraction
modulo the square of the section ideal. -/
def sectionConormalDerivation : Derivation A C (I).Cotangent :=
  Derivation.mk' (((I).toCotangent.restrictScalars A).comp (sectionIdealProjection ε)) (by
    intro x y
    change (I).toCotangent _ = x • (I).toCotangent _ + y • (I).toCotangent _
    rw [← (I).toCotangent.map_smul x, ← (I).toCotangent.map_smul y, ← (I).toCotangent.map_add,
      (I).toCotangent_eq]
    let px := sectionIdealProjection ε x
    let py := sectionIdealProjection ε y
    have h : -(px.val * py.val) ∈ I ^ 2 := by
      rw [pow_two]
      exact (I * I).neg_mem (Ideal.mul_mem_mul px.prop py.prop)
    convert h using 1
    change x * y - algebraMap A C (ε (x * y)) -
      (x * (y - algebraMap A C (ε y)) + y * (x - algebraMap A C (ε x))) =
      -((x - algebraMap A C (ε x)) * (y - algebraMap A C (ε y)))
    rw [map_mul, map_mul]
    ring)

/-- Every conormal class is the differential of a lift in the section ideal. -/
theorem sectionConormalDerivation_surjective :
    Function.Surjective (sectionConormalDerivation ε).liftKaehlerDifferential := by
  intro z
  obtain ⟨x,rfl⟩ := (I).toCotangent_surjective z
  refine ⟨KaehlerDifferential.D A C x.val, ?_⟩
  rw [Derivation.liftKaehlerDifferential_comp_D]
  change (I).toCotangent (sectionIdealProjection ε x.val) = (I).toCotangent x
  congr 1
  apply Subtype.ext
  have hx : ε x.val = 0 := x.prop
  change x.val - algebraMap A C (ε x.val) = x.val
  rw [hx, map_zero, sub_zero]

/-- A finite section ideal with cyclic relative differentials is principal after
inverting one element that restricts to one on the entire section. -/
theorem section_exists_equation_of_cyclic_differentials (hfg : (I).FG)
    (cyclic : ∃ v : KaehlerDifferential A C, ∀ w, ∃ c : C, c • v = w) :
    ∃ t ∈ I, ∃ a : C, ε a = 1 ∧ ∀ x ∈ I, a * x ∈ Ideal.span {t} := by
  obtain ⟨v,hv⟩ := cyclic
  let f := (sectionConormalDerivation ε).liftKaehlerDifferential
  obtain ⟨t,ht⟩ := (I).toCotangent_surjective (f v)
  have hle : I ≤ Ideal.span {t.val} ⊔ I * I := by
    intro x hx
    let z : I := ⟨x,hx⟩
    obtain ⟨w,hw⟩ := sectionConormalDerivation_surjective ε ((I).toCotangent z)
    obtain ⟨r,hr⟩ := hv w
    have eqn : (I).toCotangent z = (I).toCotangent (r • t) := by
      rw [map_smul, ht, ← map_smul, hr]
      exact hw.symm
    have diff := (I).toCotangent_eq.mp eqn
    change x - r * t.val ∈ I ^ 2 at diff
    rw [pow_two] at diff
    have rt : r * t.val ∈ Ideal.span {t.val} :=
      Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_singleton _))
    exact (sub_add_cancel x (r * t.val)) ▸
      (Ideal.span {t.val} ⊔ I * I).add_mem (Submodule.mem_sup_right diff) (Submodule.mem_sup_left rt)
  have hle' : I ≤ Ideal.span {t.val} ⊔ I • I := hle
  obtain ⟨a,ha,haI⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl hle'
  refine ⟨t,t.prop,a,?_,fun x hx => haI ?_⟩
  · have h : ε (a - 1) = 0 := ha
    exact sub_eq_zero.mp (by simpa using h)
  · exact Set.smul_mem_smul_set hx

/-- In a split standard smooth algebra of relative dimension one, a single equation
generates the section ideal on an open containing its whole image. -/
theorem smoothSection_exists_principal_equation [Algebra.IsStandardSmoothOfRelativeDimension 1 A C]
    : ∃ t ∈ I, ∃ a : C, ε a = 1 ∧ ∀ x ∈ I, a * x ∈ Ideal.span {t} := by
  have : Algebra.IsStandardSmooth A C := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  apply section_exists_equation_of_cyclic_differentials ε
    (Algebra.FinitePresentation.ker_fG_of_surjective ε (fun x => ⟨algebraMap A C x, ε.commutes x⟩))
  cases subsingleton_or_nontrivial C
  · exact ⟨0,fun w => ⟨0,(Module.subsingleton C _).elim _ _⟩⟩
  · have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := C) 1
    obtain ⟨v,_,hv⟩ := rank_eq_one_iff.mp (by simpa using h : Module.rank C (KaehlerDifferential A C) = 1)
    exact ⟨v,hv⟩

/-- The same equation generates the extended ideal under any ring map inverting the cutoff. -/
theorem sectionIdeal_map_eq_span_of_equation {T : Type*} [CommRing T] (f : C →+* T)
    {t a : C} (ht : t ∈ I) (ha : IsUnit (f a))
    (eqn : ∀ x ∈ I, a * x ∈ Ideal.span {t}) :
    (I).map f = Ideal.span {f t} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change f x ∈ Ideal.span {f t}
    apply (Ideal.unit_mul_mem_iff_mem _ ha).mp
    have h := Ideal.mem_map_of_mem f (eqn x hx)
    simpa [Ideal.map_span, Set.image_singleton] using h
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem f ht))

/-- In relative dimension one the section ideal of a nontrivial affine chart is nonzero. -/
theorem smoothSection_ker_ne_bot [Nontrivial C] [Algebra.IsStandardSmoothOfRelativeDimension 1 A C] :
    I ≠ ⊥ := by
  intro h
  have hi : Function.Injective ε := (RingHom.injective_iff_ker_eq_bot ε.toRingHom).mpr h
  have hs : Function.Surjective (algebraMap A C) := fun x => ⟨ε x, hi (ε.commutes _)⟩
  have : Subsingleton (KaehlerDifferential A C) := KaehlerDifferential.subsingleton_of_surjective A C hs
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := C) 1
  simp [rank_subsingleton'] at hr

/-- On an integral affine chart we can choose a nonzero local equation, and it generates
the section ideal after every extension in which the cutoff is a unit. -/
theorem smoothSection_exists_nonzero_equation [IsDomain C] [Algebra.IsStandardSmoothOfRelativeDimension 1 A C] :
    ∃ t ∈ I, t ≠ 0 ∧ ∃ a : C, ε a = 1 ∧ ∀ x ∈ I, a * x ∈ Ideal.span {t} := by
  obtain ⟨t,ht,a,ha,eqn⟩ := smoothSection_exists_principal_equation ε
  refine ⟨t,ht,?_,a,ha,eqn⟩
  rintro rfl
  have : Nontrivial A := (algebraMap A C).domain_nontrivial
  have han : a ≠ 0 := fun ha0 => zero_ne_one ((map_zero ε).symm.trans (ha0 ▸ ha))
  apply smoothSection_ker_ne_bot ε
  apply eq_bot_iff.mpr
  intro x hx
  have hm := eqn x hx
  simp only [Ideal.span_singleton_zero, Submodule.mem_bot] at hm
  exact (mul_eq_zero.mp hm).resolve_left han

end Normalizer
