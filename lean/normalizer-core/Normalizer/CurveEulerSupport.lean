import Normalizer.ModuleSheafCohomologyScalars
import Normalizer.SectionCohomologyExact
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Euler characteristic of the actual scheme-module cohomology.
The full graded object uses the structure morphism's scalar action in every
degree. The curve truncation requires actual higher-cohomology vanishing;
it does not assign line degree or replace that vanishing by zero finranks. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (L : X.Modules)

/-- The actual cohomology groups, with their original base-field scalars,
as one graded object. -/
def schemeModuleCohomologyGraded : GradedObject ℕ (ModuleCat k) :=
  fun n => by
    letI := schemeModuleCohomologyModule p L n
    exact ModuleCat.of k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) n)

/-- The full alternating sum on actual sheaf cohomology. Finiteness and
support must be established separately before using it as Euler characteristic. -/
def schemeModuleCohomologyEuler : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℕ) (schemeModuleCohomologyGraded p L)

/-- Actual vanishing above degree one bounds the rank support of the full
cohomology graded object. The premise is vanishing, not a finrank equality. -/
theorem schemeModuleCohomology_support_subset_zero_one
    (higher : ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) n)) :
    GradedObject.finrankSupport (schemeModuleCohomologyGraded p L) ⊆
      ({0, 1} : Finset ℕ) := by
  apply (GradedObject.finrankSupport_subset_iff _ _).mpr
  intro n hn
  have hn2 : 2 ≤ n := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  let : Subsingleton ((schemeModuleCohomologyGraded p L) n) := higher n hn2
  exact Module.finrank_zero_of_subsingleton

/-- Low-degree finiteness and actual higher vanishing establish finite
cohomology in every degree, rather than relying on finrank's default value. -/
theorem schemeModuleCohomology_finite_of_curve_support
    (finite₀ : letI := schemeModuleCohomologyModule p L 0
      Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 0))
    (finite₁ : letI := schemeModuleCohomologyModule p L 1
      Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 1))
    (higher : ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) n)) :
    ∀ n : ℕ, Module.Finite k ((schemeModuleCohomologyGraded p L) n) := by
  intro n
  rcases n with _ | n
  · exact finite₀
  rcases n with _ | n
  · exact finite₁
  let : Subsingleton ((schemeModuleCohomologyGraded p L) (n + 1 + 1)) :=
    higher (n + 1 + 1) (by omega)
  infer_instance

/-- With finite low cohomology and actual vanishing in all higher degrees,
the full mathlib Euler sum is exactly h⁰ minus h¹. -/
theorem schemeModuleCohomologyEuler_eq_zero_sub_one
    (finite₀ : letI := schemeModuleCohomologyModule p L 0
      Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 0))
    (finite₁ : letI := schemeModuleCohomologyModule p L 1
      Module.Finite k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 1))
    (higher : ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) n)) :
    letI := schemeModuleCohomologyModule p L 0
    letI := schemeModuleCohomologyModule p L 1
    schemeModuleCohomologyEuler p L =
      (Module.finrank k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 0) : ℤ) -
        Module.finrank k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) 1) := by
  let := schemeModuleCohomologyModule p L 0
  let := schemeModuleCohomologyModule p L 1
  have finite_all := schemeModuleCohomology_finite_of_curve_support p L finite₀ finite₁ higher
  let : ∀ n : ℕ, Module.Finite k ((schemeModuleCohomologyGraded p L) n) := finite_all
  rw [schemeModuleCohomologyEuler,
    GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset
      (ComplexShape.up ℕ) (schemeModuleCohomologyGraded p L) {0, 1}
      (schemeModuleCohomology_support_subset_zero_one p L higher)]
  simp [ComplexShape.χ, ComplexShape.EulerCharSigns.χ,
    schemeModuleCohomologyGraded, sub_eq_add_neg]

section SectionSupport

variable [IsIntegral X] (s : Γ(L, ⊤)) {ι : Type u} [Finite ι]
  (U : ι → X.Opens) [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0)
  [LocallyOfFiniteType p] [QuasiCompact p] (hdim : topologicalKrullDim X ≤ 1)

include p U e hU hs hdim in
/-- The actual section map is surjective on every positive cohomology group,
because the actual finite-support restriction quotient is acyclic. -/
theorem schemeSectionLine_positiveCohomology_surjective (n : ℕ) :
    Function.Surjective (Sheaf.H.map
      ((schemeModulesToAbelianSheaves X).map (schemeSectionHom L s)) (n + 1)) := by
  have hcharts : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over W ≅ L.over W) := by
    intro x
    have hx : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U i, hi, ⟨e i⟩⟩
  have hg := (lineSheaf_genericGerm_ne_zero_iff L hcharts s).mpr hs
  let := schemeSectionLineRestriction_positiveCohomology_subsingleton
    L s U e hU hg p hdim n
  have hz : ∀ z : Sheaf.H ((schemeModulesToAbelianSheaves X).obj
      (schemeSectionLineRestrictionSheaf L s U e hU)) (n + 1), z = 0 :=
    fun z => Subsingleton.elim z 0
  intro y
  exact Abelian.Ext.covariant_sequence_exact₂ _
    (schemeSectionLineAbelianComplex_shortExact L s U e hU hs) y (hz _)

include p U e hU hs hdim in
/-- For a line with a nonzero section, its higher vanishing follows from the
structure sheaf's higher vanishing. This isolates the remaining geometric
curve-vanishing input instead of assuming it separately for every line. -/
theorem schemeSectionLine_higher_vanishing_of_structure
    (higher : ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj
        (SheafOfModules.unit X.ringCatSheaf)) n)) :
    ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj L) n) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let := higher (m + 1) hn
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := schemeSectionLine_positiveCohomology_surjective p L s U e hU hs hdim m x
  obtain ⟨b, rfl⟩ := schemeSectionLine_positiveCohomology_surjective p L s U e hU hs hdim m y
  exact congrArg _ (Subsingleton.elim a b)

end SectionSupport
end Normalizer
