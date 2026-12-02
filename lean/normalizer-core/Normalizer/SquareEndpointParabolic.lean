import Normalizer.SquareEndpointPairing
import Normalizer.MarkedTwistTransition
import Normalizer.OverAbelianExtension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Ordinary quotient degrees of a canonical dual of a parabolic bundle.
Landesman–Litt, *Geometric local systems on very general curves and
isomonodromy*, §§2.1–2.4, give induced weights by intersecting the marked
flags. For the canonical dual the quotient bound in Lemma 6.3.4 can also
be read from the original parabolic subbundle by duality. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
universe u

/-- A normalized parabolic flag on a marked fibre, ordered as in
Landesman–Litt §2.1. A step of the induced flag can have multiplicity zero. -/
structure SchemeEndpointFibreFlag (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  length : ℕ
  step : Fin (length + 1) → Submodule k V
  strict : StrictAnti step
  first : step 0 = ⊤
  last : step (Fin.last length) = ⊥
  weight : Fin length → ℝ
  increasing : StrictMono weight
  nonnegative : ∀ i, 0 ≤ weight i
  normalized : ∀ i, weight i < 1

/-- The residue-field fibre of a scheme module at a point. -/
abbrev schemeEndpointMarkedFibre {X : Scheme.{u}} (E : X.Modules) (x : X) :=
  IsLocalRing.ResidueField (X.presheaf.stalk x) ⊗[X.presheaf.stalk x] E.presheaf.stalk x

/-- The reduction of the actual stalk morphism to the residue field. -/
def schemeEndpointMarkedFibreMap {X : Scheme.{u}} {B E : X.Modules} (j : B ⟶ E) (x : X) :
    schemeEndpointMarkedFibre B x →ₗ[IsLocalRing.ResidueField (X.presheaf.stalk x)]
      schemeEndpointMarkedFibre E x :=
  (schemeModuleStalkMap j x).baseChange _

/-- Restriction to any open preserves an epimorphism of module sheaves.
On the underlying abelian sheaves this is restriction to the slice site. -/
theorem schemeEndpoint_epi_over {X : Scheme.{u}} {F Q : X.Modules} (q : F ⟶ Q)
    [Epi q] (U : X.Opens) : Epi (q.over U) := by
  let J := Opens.grothendieckTopology X
  let S := SheafOfModules.toSheaf (X.ringCatSheaf.over U)
  let := overAbelianRestriction_preservesEpimorphisms U J
  have h : Epi (S.map (q.over U)) := by
    change Epi ((J.overPullback AddCommGrpCat.{u} U).map ((schemeModulesToAbelianSheaves X).map q))
    have := schemeModulesToAbelianSheaves_map_epi q
    infer_instance
  exact S.epi_of_epi_map h

/-- The canonical dual of an actual quotient embeds in the canonical dual
of its source, by restriction and cancellation of epimorphisms. -/
theorem schemeEndpoint_canonicalDual_mono {X : Scheme.{u}} {F Q : X.Modules}
    (q : F ⟶ Q) [Epi q] (K : X.Modules) : Mono (schemeModuleHomPrecompose q K) := by
  apply (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U a b eq
  let rc := fun V l r => @mul_comm (X.presheaf.obj V) _ l r
  have := schemeEndpoint_epi_over q U.unop
  apply (moduleHomOverEquiv Q K rc U.unop).injective
  apply (cancel_epi (q.over U.unop)).mp
  apply (moduleHomOverEquiv F K rc U.unop).symm.injective
  exact eq

variable {l V : Type*} [Field l] [AddCommGroup V] [Module l V]

/-- Contribution of a fibre subspace to parabolic degree. Each weight is
counted by the drop of the intersection dimensions at that step. -/
def SchemeEndpointFibreFlag.weightOn (P : SchemeEndpointFibreFlag l V) (W : Submodule l V) : ℝ :=
  ∑ i : Fin P.length, P.weight i *
    ((Module.finrank l (W ⊓ P.step i.castSucc : Submodule l V) -
      Module.finrank l (W ⊓ P.step i.succ : Submodule l V) : ℕ) : ℝ)

/-- Every induced parabolic weight contribution is nonnegative. -/
theorem SchemeEndpointFibreFlag.weightOn_nonneg (P : SchemeEndpointFibreFlag l V)
    (W : Submodule l V) : 0 ≤ P.weightOn W :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonnegative i) (Nat.cast_nonneg _)

/-- Induced weight on the quotient V/W. Projecting the marked flag gives
the quotient flag, with repeated steps contributing multiplicity zero. -/
def SchemeEndpointFibreFlag.quotientWeight (P : SchemeEndpointFibreFlag l V) (W : Submodule l V) : ℝ :=
  ∑ i : Fin P.length, P.weight i *
    ((Module.finrank l ((P.step i.castSucc).map W.mkQ) -
      Module.finrank l ((P.step i.succ).map W.mkQ) : ℕ) : ℝ)

private theorem quotient_step_rank [FiniteDimensional l V] (W C : Submodule l V) :
    Module.finrank l (W ⊓ C : Submodule l V) + Module.finrank l (C.map W.mkQ) = Module.finrank l C := by
  have r := (W.mkQ.comp C.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ] at r
  have h := (Submodule.equivMapOfInjective C.subtype C.subtype_injective (W.comap C.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype, inf_comm] at h
  omega

/-- The full marked-fibre contribution is the sum of the induced
subbundle and quotient contributions, including unequal multiplicities. -/
theorem SchemeEndpointFibreFlag.weight_add_quotient [FiniteDimensional l V]
    (P : SchemeEndpointFibreFlag l V) (W : Submodule l V) :
    P.weightOn W + P.quotientWeight W = P.weightOn ⊤ := by
  unfold SchemeEndpointFibreFlag.weightOn SchemeEndpointFibreFlag.quotientWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (⊤ : Submodule l V) ⊓ P.step i.castSucc = P.step i.castSucc from inf_of_le_right le_top,
    show (⊤ : Submodule l V) ⊓ P.step i.succ = P.step i.succ from inf_of_le_right le_top,
    ← mul_add, ← Nat.cast_add]
  congr 2
  have le : P.step i.succ ≤ P.step i.castSucc := (P.strict Fin.castSucc_lt_succ).le
  have a := quotient_step_rank W (P.step i.castSucc)
  have b := quotient_step_rank W (P.step i.succ)
  have h₁ := Submodule.finrank_mono (inf_le_inf_left W le)
  have h₂ := Submodule.finrank_mono (Submodule.map_mono (f := W.mkQ) le)
  omega

variable {X : Scheme.{u}} {α : Type*} (E : X.Modules) (mark : α → X)

/-- Parabolic structure on actual residue fibres at the specified marks.
The same calculus works for any finite marking; distinct closed marks
give the usual reduced divisor of pointed-curve applications. -/
abbrev SchemeEndpointParabolicFlags :=
  ∀ a, SchemeEndpointFibreFlag (IsLocalRing.ResidueField (X.presheaf.stalk (mark a)))
    (schemeEndpointMarkedFibre E (mark a))

variable {E mark} [Fintype α] {k : Type u} [Field k] [IsIntegral X] (p : X ⟶ Spec (.of k))
local notation "deg" => schemeCurveBundleDegree p
local notation "rk" => schemeGenericBundleRank (X := X)

/-- Ordinary degree plus the weight of each full marked fibre. -/
def schemeEndpointParabolicDegree (P : SchemeEndpointParabolicFlags E mark) : ℝ :=
  (deg E : ℝ) + ∑ a, (P a).weightOn ⊤

/-- Degree for the induced parabolic structure on a subbundle. Its filtration
is obtained by intersecting each ambient flag with the image of its fibre. -/
def schemeEndpointParabolicSubdegree (P : SchemeEndpointParabolicFlags E mark)
    {B : X.Modules} (j : B ⟶ E) : ℝ :=
  (deg B : ℝ) + ∑ a, (P a).weightOn (schemeEndpointMarkedFibreMap j (mark a)).range

/-- A finite vector subbundle has a locally free finitely presented quotient. -/
structure SchemeEndpointIsSubbundle {B E : X.Modules} (j : B ⟶ E) : Prop where
  mono : Mono j
  finite : B.IsFinitePresentation
  free : B.IsLocallyFree
  quotientFinite : (cokernel j).IsFinitePresentation
  quotientFree : (cokernel j).IsLocallyFree

/-- Parabolic semistability at parabolic degree zero, tested on all
subbundles with their induced parabolic structures. -/
def SchemeEndpointParabolicallySemistable (P : SchemeEndpointParabolicFlags E mark) : Prop :=
  schemeEndpointParabolicDegree p P = 0 ∧
  ∀ {B : X.Modules} (j : B ⟶ E), SchemeEndpointIsSubbundle j → schemeEndpointParabolicSubdegree p P j ≤ 0

/-- Parabolic stability at parabolic degree zero. -/
def SchemeEndpointParabolicallyStable (P : SchemeEndpointParabolicFlags E mark) : Prop :=
  SchemeEndpointParabolicallySemistable p P ∧
  ∀ {B : X.Modules} (j : B ⟶ E), SchemeEndpointIsSubbundle j → 0 < rk B → rk B < rk E →
    schemeEndpointParabolicSubdegree p P j < 0

/-- The ordinary degree of a subbundle is bounded by its induced parabolic degree. -/
theorem schemeEndpoint_degree_le_parabolicSubdegree (P : SchemeEndpointParabolicFlags E mark)
    {B : X.Modules} (j : B ⟶ E) : (deg B : ℝ) ≤ schemeEndpointParabolicSubdegree p P j :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => (P a).weightOn_nonneg _)

/-- The two Serre pairings of Q with its canonical dual D exchange the
actual cohomology groups in degrees zero and one. -/
structure SchemeEndpointSerrePairings (Q D : X.Modules) : Prop where
  zero : letI := schemeModuleCohomologyModule p Q 0
         letI := schemeModuleCohomologyModule p D 1
         Nonempty (Sheaf.H ((schemeModulesToAbelianSheaves X).obj Q) 0 ≃ₗ[k]
           Module.Dual k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj D) 1))
  one : letI := schemeModuleCohomologyModule p Q 1
        letI := schemeModuleCohomologyModule p D 0
        Nonempty (Sheaf.H ((schemeModulesToAbelianSheaves X).obj Q) 1 ≃ₗ[k]
          Module.Dual k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj D) 0))

/-- The canonical-dual degree formula follows from the two perfect Serre
pairings by Riemann–Roch; no identity of ordinary degrees is an input. -/
theorem schemeEndpoint_serre_dual_degree (g : ℕ)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    {Q D : X.Modules} (hQ : schemeFiniteCurveCohomology p Q) (hD : schemeFiniteCurveCohomology p D)
    (rank : rk D = rk Q) (serre : SchemeEndpointSerrePairings p Q D) :
    deg D + deg Q = (2 * (g : ℤ) - 2) * rk Q := by
  let := schemeModuleCohomologyModule p Q 0
  let := schemeModuleCohomologyModule p Q 1
  let := schemeModuleCohomologyModule p D 0
  let := schemeModuleCohomologyModule p D 1
  let := hD.1
  let := hD.2.1
  have z := serre.zero.some.finrank_eq.trans (Subspace.dual_finrank_eq (K := k))
  have o := serre.one.some.finrank_eq.trans (Subspace.dual_finrank_eq (K := k))
  rw [schemeCurveBundleDegree, schemeCurveBundleDegree, genus, rank,
    schemeModuleCohomologyEuler_eq_zero_sub_one p Q hQ.1 hQ.2.1 hQ.2.2,
    schemeModuleCohomologyEuler_eq_zero_sub_one p D hD.1 hD.2.1 hD.2.2, z, o]
  ring

/-- The ordinary degree of Q is at least its canonical degree times rank
when its Serre dual is a subbundle of a degree-zero parabolically
semistable bundle. This applies to each vector-bundle quotient of the
canonical dual through the dual inclusion. -/
theorem schemeEndpoint_parabolic_dual_quotient_bound (P : SchemeEndpointParabolicFlags E mark)
    (semistable : SchemeEndpointParabolicallySemistable p P) (g : ℕ)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    {Q D : X.Modules} (j : D ⟶ E) (sub : SchemeEndpointIsSubbundle j)
    (hQ : schemeFiniteCurveCohomology p Q) (hD : schemeFiniteCurveCohomology p D)
    (rank : rk D = rk Q) (serre : SchemeEndpointSerrePairings p Q D) :
    (2 * (g : ℤ) - 2) * rk Q ≤ deg Q := by
  have h : (deg D : ℝ) ≤ 0 := (schemeEndpoint_degree_le_parabolicSubdegree p P j).trans (semistable.2 j sub)
  have hi : deg D ≤ 0 := by exact_mod_cast h
  linarith only [hi, schemeEndpoint_serre_dual_degree p g genus hQ hD rank serre]

/-- A quotient of positive proper rank has strict ordinary degree bound
when the original bundle is parabolically stable. -/
theorem schemeEndpoint_parabolic_dual_quotient_strict (P : SchemeEndpointParabolicFlags E mark)
    (stable : SchemeEndpointParabolicallyStable p P) (g : ℕ)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    {Q D : X.Modules} (j : D ⟶ E) (sub : SchemeEndpointIsSubbundle j)
    (hQ : schemeFiniteCurveCohomology p Q) (hD : schemeFiniteCurveCohomology p D)
    (rank : rk D = rk Q) (pos : 0 < rk Q) (proper : rk Q < rk E)
    (serre : SchemeEndpointSerrePairings p Q D) : (2 * (g : ℤ) - 2) * rk Q < deg Q := by
  have h : (deg D : ℝ) < 0 := (schemeEndpoint_degree_le_parabolicSubdegree p P j).trans_lt
    (stable.2 j sub (rank.symm ▸ pos) (rank.symm ▸ proper))
  have hi : deg D < 0 := by exact_mod_cast h
  linarith only [hi, schemeEndpoint_serre_dual_degree p g genus hQ hD rank serre]

end Normalizer
