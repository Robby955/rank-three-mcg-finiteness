import Normalizer.LocalFrameStalk
import Normalizer.SheafStalkMap
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Semicontinuity.Basic

/-! Choosing one rational test fibre satisfying finitely many open conditions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {B M X : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k]

/-- Every nonempty open condition on the target of a dominant map holds
at the generic point of an irreducible source. -/
private theorem genericPoint_mem_moduliOpen [IrreducibleSpace B]
    (c : B ⟶ M) [IsDominant c] (U : M.Opens) (hU : (U : Set M).Nonempty) :
    c (genericPoint B) ∈ U := by
  obtain ⟨_, hb, ⟨b, rfl⟩⟩ := c.denseRange.inter_open_nonempty _ U.isOpen hU
  exact (genericPoint_specializes b).mem_open (c ⁻¹ᵁ U).isOpen hb

/-- Over an algebraically closed field, a single closed rational base point
can realize all finitely many nonempty base and moduli open conditions.
The moduli map may be any dominant morphism from the irreducible base. -/
theorem exists_closedPoint_simultaneous_goodOpens [IrreducibleSpace B]
    (p : B ⟶ Spec (.of k)) [LocallyOfFiniteType p] (c : B ⟶ M) [IsDominant c]
    {ι κ : Type*} [Finite ι] [Finite κ]
    (U : ι → B.Opens) (hU : ∀ i, ((U i) : Set B).Nonempty)
    (V : κ → M.Opens) (hV : ∀ j, ((V j) : Set M).Nonempty) :
    ∃ b : B, IsClosed ({b} : Set B) ∧ (∀ i, b ∈ U i) ∧ (∀ j, c b ∈ V j) ∧
      ∃ s : Spec (.of k) ⟶ B, s ≫ p = 𝟙 _ ∧ ∀ x, s x = b := by
  have := LocallyOfFiniteType.jacobsonSpace p
  let W : B.Opens := (⨅ i, U i) ⊓ (⨅ j, c ⁻¹ᵁ V j)
  have hmem (b : B) : b ∈ W ↔ (∀ i, b ∈ U i) ∧ (∀ j, c b ∈ V j) := by
    change b ∈ ((⨅ i, U i : B.Opens) : Set B) ∩ ((⨅ j, c ⁻¹ᵁ V j : B.Opens) : Set B) ↔ _
    simp only [Opens.coe_iInf, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  have hη : genericPoint B ∈ W := by
    refine (hmem _).mpr ⟨?_, fun j => genericPoint_mem_moduliOpen c (V j) (hV j)⟩
    intro i
    obtain ⟨b, hb⟩ := hU i
    exact (genericPoint_specializes b).mem_open (U i).isOpen hb
  obtain ⟨b, hb, hclosed⟩ := nonempty_inter_closedPoints
    (show (W : Set B).Nonempty from ⟨_, hη⟩) W.isOpen.isLocallyClosed
  obtain ⟨hu, hv⟩ := (hmem _).mp hb
  exact ⟨b, hclosed, hu, hv, pointOfClosedPoint p b hclosed, pointOfClosedPoint_comp ..,
    fun x => pointOfClosedPoint_apply p b hclosed x⟩

/-- In a proper family, closed failure loci missing the generic fibre remain
absent on one entire closed rational fibre meeting every prescribed nonempty
moduli open. Properness is used to obtain the base opens. -/
theorem properFamily_exists_goodFibre [IrreducibleSpace B]
    (p : B ⟶ Spec (.of k)) [LocallyOfFiniteType p] (c : B ⟶ M) [IsDominant c]
    (π : X ⟶ B) [IsProper π] {ι κ : Type*} [Finite ι] [Finite κ]
    (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i))
    (hgeneric : ∀ i x, x ∈ Z i → π x ≠ genericPoint B)
    (V : κ → M.Opens) (hV : ∀ j, ((V j) : Set M).Nonempty) :
    ∃ b : B, IsClosed ({b} : Set B) ∧ (∀ i x, π x = b → x ∉ Z i) ∧
      (∀ j, c b ∈ V j) ∧
      ∃ s : Spec (.of k) ⟶ B, s ≫ p = 𝟙 _ ∧ ∀ x, s x = b := by
  let U : ι → B.Opens := fun i => ⟨(π '' Z i)ᶜ, (π.isClosedMap _ (hZ i)).isOpen_compl⟩
  have hU (i) : ((U i) : Set B).Nonempty :=
    ⟨genericPoint B, fun ⟨x, hx, hπ⟩ => hgeneric i x hx hπ⟩
  obtain ⟨b, hb, hu, hv, s⟩ := exists_closedPoint_simultaneous_goodOpens p c U hU V hV
  exact ⟨b, hb, fun i x hπ hx => hu i ⟨x, hx, hπ⟩, hv, s⟩

private theorem leftInverse_iff_unit_entry {R A E : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E] {n : ℕ}
    (a : Module.Basis (Fin 1) R A) (e : Module.Basis (Fin n) R E) (f : A →ₗ[R] E) :
    (∃ g : E →ₗ[R] A, g.comp f = LinearMap.id) ↔ ∃ j, IsUnit (e.repr (f (a 0)) j) := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    let q := (a.coord 0).comp g
    have hs : (∑ j, e.repr (f (a 0)) j * q (e j)) = 1 := by
      have h := congrArg q (e.sum_repr (f (a 0)))
      simp only [map_sum, map_smul, smul_eq_mul] at h
      rw [h]
      change a.coord 0 ((g.comp f) (a 0)) = 1
      simp [hg]
    have hunit : IsUnit (∑ j, e.repr (f (a 0)) j * q (e j)) := hs ▸ isUnit_one
    obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum hunit
    exact ⟨j, isUnit_of_mul_isUnit_left hj⟩
  · rintro ⟨j, u, hu⟩
    refine ⟨(e.coord j).smulRight ((↑u⁻¹ : R) • a 0), a.ext fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change e.repr (f (a 0)) j • ((↑u⁻¹ : R) • a 0) = a 0
    rw [← hu, smul_smul, Units.mul_inv, one_smul]

/-- The specified sheaf morphism admits a linear retraction on the stalk at x. -/
def schemeStalkMapHasLeftInverse {L E : X.Modules} (f : L ⟶ E) (x : X) : Prop :=
  ∃ g : E.presheaf.stalk x →ₗ[X.presheaf.stalk x] L.presheaf.stalk x,
    g.comp (schemeModuleStalkMap f x) = LinearMap.id

/-- The stalks where a morphism from a line into a finite-rank vector bundle
splits form an open of the total space. A unit matrix entry in one local
frame provides the neighborhood and a left inverse. -/
theorem isOpen_lineSubbundleStalks {L E : X.Modules} (f : L ⟶ E) {n : ℕ}
    (hframes : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X (ULift (Fin 1))).over U ≅ L.over U) ∧
      Nonempty ((schemeTrivialBundle X (ULift (Fin n))).over U ≅ E.over U)) :
    IsOpen {x : X | schemeStalkMapHasLeftInverse f x} := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, hxU, ⟨a⟩, ⟨e⟩⟩ := hframes x
  let a' := fun y (hy : y ∈ U) => schemeLocalFrameStalkBasis Equiv.ulift a y hy
  let e' := fun y (hy : y ∈ U) => schemeLocalFrameStalkBasis Equiv.ulift e y hy
  let s := f.app U (bundleLocalFrameBasis Equiv.ulift a U le_rfl 0)
  let entries := (bundleLocalFrameBasis Equiv.ulift e U le_rfl).repr s
  have heq (y : X) (hy : y ∈ U) (j : Fin n) :
      (e' y hy).repr (schemeModuleStalkMap f y ((a' y hy) 0)) j =
        X.presheaf.germ U y hy (entries j) := by
    dsimp only [a', e', s, entries]
    rw [schemeLocalFrameStalkBasis_apply, schemeModuleStalkMap_germ,
      schemeLocalFrameStalkBasis_repr_germ]
  obtain ⟨j, hj⟩ := (leftInverse_iff_unit_entry (a' x hxU) (e' x hxU) _).mp hx
  refine ⟨X.basicOpen (entries j), ?_, (X.basicOpen _).isOpen,
    (X.mem_basicOpen _ x hxU).mpr ((heq x hxU j) ▸ hj)⟩
  intro y hy
  have hyU := X.basicOpen_le (entries j) hy
  exact (leftInverse_iff_unit_entry (a' y hyU) (e' y hyU) _).mpr
    ⟨j, (heq y hyU j).symm ▸ (X.mem_basicOpen _ y hyU).mp hy⟩

/-- A generically fibrewise subbundle line in a proper family remains a
subbundle at every point of one closed rational fibre satisfying all the
nonempty open moduli conditions. The same fixed sheaf map is used throughout. -/
theorem properFamily_exists_goodFibre_preservingLine [IrreducibleSpace B]
    (p : B ⟶ Spec (.of k)) [LocallyOfFiniteType p] (c : B ⟶ M) [IsDominant c]
    (π : X ⟶ B) [IsProper π] {L E : X.Modules} (f : L ⟶ E) {n : ℕ}
    (hframes : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X (ULift (Fin 1))).over U ≅ L.over U) ∧
      Nonempty ((schemeTrivialBundle X (ULift (Fin n))).over U ≅ E.over U))
    (hgeneric : ∀ x : X, π x = genericPoint B → schemeStalkMapHasLeftInverse f x)
    {ι κ : Type*} [Finite ι] [Finite κ] (U : ι → B.Opens) (hU : ∀ i, ((U i) : Set B).Nonempty)
    (V : κ → M.Opens) (hV : ∀ j, ((V j) : Set M).Nonempty) :
    ∃ b : B, IsClosed ({b} : Set B) ∧
      (∀ x : X, π x = b → schemeStalkMapHasLeftInverse f x) ∧
      (∀ i, b ∈ U i) ∧ (∀ j, c b ∈ V j) ∧ ∃ s : Spec (.of k) ⟶ B, s ≫ p = 𝟙 _ ∧ ∀ x, s x = b := by
  classical
  let A : Set X := {x | schemeStalkMapHasLeftInverse f x}
  have hc : IsClosed Aᶜ := (isOpen_lineSubbundleStalks f hframes).isClosed_compl
  let W : B.Opens := ⟨(π '' Aᶜ)ᶜ, (π.isClosedMap _ hc).isOpen_compl⟩
  have hW : (W : Set B).Nonempty :=
    ⟨genericPoint B, fun ⟨x, hx, hπ⟩ => hx (hgeneric x hπ)⟩
  let U' : Option ι → B.Opens := fun i => i.elim W U
  have hU' (i) : ((U' i) : Set B).Nonempty := by cases i with
    | none => exact hW
    | some i => exact hU i
  obtain ⟨b, hclosed, hopen, hmod, hs⟩ := exists_closedPoint_simultaneous_goodOpens p c U' hU' V hV
  refine ⟨b, hclosed, ?_, fun i => hopen (some i), hmod, hs⟩
  intro x hπ
  exact not_not.mp (fun hx => hopen none ⟨x, hx, hπ⟩)

/-- An upper semicontinuous natural-valued fibre invariant can only increase
under specialization from the generic point. -/
theorem genericPoint_le_of_upperSemicontinuous [IrreducibleSpace B]
    (d : B → ℕ) (hd : UpperSemicontinuous d) (b : B) : d (genericPoint B) ≤ d b := by
  have hmem : b ∈ d ⁻¹' Set.Iio (d b + 1) := Nat.lt_succ_self _
  exact Nat.le_of_lt_succ ((genericPoint_specializes b).mem_open (hd.isOpen_preimage _) hmem)

/-- The generic value of an upper semicontinuous natural-valued fibre
invariant is attained on an open neighborhood of the generic point. -/
theorem isOpen_eq_genericPoint_of_upperSemicontinuous [IrreducibleSpace B]
    (d : B → ℕ) (hd : UpperSemicontinuous d) : IsOpen {b : B | d b = d (genericPoint B)} := by
  have heq : {b : B | d b = d (genericPoint B)} = d ⁻¹' Set.Iio (d (genericPoint B) + 1) := by
    ext b
    change d b = d (genericPoint B) ↔ d b < d (genericPoint B) + 1
    exact ⟨fun h => h ▸ Nat.lt_succ_self _, fun h =>
      le_antisymm (Nat.le_of_lt_succ h) (genericPoint_le_of_upperSemicontinuous d hd b)⟩
  rw [heq]
  exact hd.isOpen_preimage _

/-- For a fixed relative line, all finitely many upper semicontinuous
section dimensions retain their generic values on the same closed rational
fibre satisfying the HN and moduli opens. -/
theorem properFamily_exists_goodFibre_preservingLine_and_dimensions [IrreducibleSpace B]
    (p : B ⟶ Spec (.of k)) [LocallyOfFiniteType p] (c : B ⟶ M) [IsDominant c]
    (π : X ⟶ B) [IsProper π] {L E : X.Modules} (f : L ⟶ E) {n : ℕ}
    (hframes : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X (ULift (Fin 1))).over U ≅ L.over U) ∧
      Nonempty ((schemeTrivialBundle X (ULift (Fin n))).over U ≅ E.over U))
    (hgeneric : ∀ x : X, π x = genericPoint B → schemeStalkMapHasLeftInverse f x)
    {ι κ ιd : Type*} [Finite ι] [Finite κ] [Finite ιd]
    (U : ι → B.Opens) (hU : ∀ i, ((U i) : Set B).Nonempty)
    (V : κ → M.Opens) (hV : ∀ j, ((V j) : Set M).Nonempty)
    (d : ιd → B → ℕ) (hd : ∀ i, UpperSemicontinuous (d i)) :
    ∃ b : B, IsClosed ({b} : Set B) ∧
      (∀ x : X, π x = b → schemeStalkMapHasLeftInverse f x) ∧
      (∀ i, b ∈ U i) ∧ (∀ j, c b ∈ V j) ∧ (∀ i, d i b = d i (genericPoint B)) ∧
      ∃ s : Spec (.of k) ⟶ B, s ≫ p = 𝟙 _ ∧ ∀ x, s x = b := by
  let W : ιd → B.Opens := fun i =>
    ⟨{b | d i b = d i (genericPoint B)}, isOpen_eq_genericPoint_of_upperSemicontinuous _ (hd i)⟩
  let A : ι ⊕ ιd → B.Opens := Sum.elim U W
  have hA (i) : ((A i) : Set B).Nonempty := by
    cases i with
    | inl i => exact hU i
    | inr i => exact ⟨genericPoint B, rfl⟩
  obtain ⟨b, hb, hline, hbase, hmod, hs⟩ :=
    properFamily_exists_goodFibre_preservingLine p c π f hframes hgeneric A hA V hV
  exact ⟨b, hb, hline, fun i => hbase (.inl i), hmod, fun i => hbase (.inr i), hs⟩

end Normalizer
