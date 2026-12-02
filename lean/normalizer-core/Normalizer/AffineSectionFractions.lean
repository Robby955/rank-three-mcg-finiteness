import Normalizer.AffineCechOne
import Normalizer.ModuleAbelianPushforward
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Sheaves.Flasque

/-! Actual sections on arbitrary compact opens as compatible finite fractions.
The algebraic patching condition in the final theorem is explicit and is
not asserted here to follow from module injectivity. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {R : CommRingCat.{u}}

/-- An actual section on a compact open has a finite principal cover and
uniform-denominator representatives in the original module. Their overlap
compatibility is expressed by honest annihilator powers in that module. -/
theorem tilde_section_finite_fractions (M : ModuleCat.{u} R)
    (U : (Spec R).Opens) (hUc : IsCompact U.1)
    (s : (modulesSpecToSheaf.obj (tilde M)).obj.obj (op U)) :
    ∃ (ι : Type u) (_ : Finite ι) (f : ι → R)
      (hcover : U = ⨆ i, PrimeSpectrum.basicOpen (f i)) (n : ℕ) (m : ι → M),
      (∀ i, (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom (m i) =
        f i ^ n • affineModuleRestrict (modulesSpecToSheaf.obj (tilde M))
          (by rw [hcover]; exact le_iSup (fun j => PrimeSpectrum.basicOpen (f j)) i) s) ∧
      ∀ i j, ∃ N : ℕ,
        (f i * f j) ^ N • (f j ^ n • m i - f i ^ n • m j) = 0 := by
  classical
  let F : TopCat.Sheaf (ModuleCat.{u} R) (PrimeSpectrum.Top R) :=
    modulesSpecToSheaf.obj (tilde M)
  obtain ⟨ι, hι, f, hf⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact U hUc
  let := hι
  have hle (i : ι) : PrimeSpectrum.basicOpen (f i) ≤ U := by
    rw [hf]
    exact le_iSup (fun j => PrimeSpectrum.basicOpen (f j)) i
  have hs (i : ι) : ∃ (n : ℕ) (m : M),
      f i ^ n • affineModuleRestrict F (hle i) s =
        (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom m :=
    IsLocalizedModule.Away.surj
      (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom (f i) _
  choose n m hm using hs
  let N := ⨆ i, n i
  have hn (i : ι) : n i ≤ N := le_ciSup (Finite.bddAbove_range n) i
  let m' (i : ι) : M := f i ^ (N - n i) • m i
  have hm' (i : ι) :
      (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom (m' i) =
        f i ^ N • affineModuleRestrict F (hle i) s := by
    dsimp only [m']
    rw [map_smul, ← hm, ← mul_smul, ← pow_add, Nat.sub_add_cancel (hn i)]
  have hres (V W : (Spec R).Opens) (h : W ≤ V) (x : M) :
      affineModuleRestrict F h ((tilde.toOpen M V).hom x) =
        (tilde.toOpen M W).hom x := by
    change (tilde.toOpen M V ≫ F.obj.map (homOfLE h).op) x = _
    rw [tilde.toOpen_res]
  refine ⟨ι, hι, f, hf, N, m', hm', ?_⟩
  intro i j
  let W : (Spec R).Opens := PrimeSpectrum.basicOpen (f i * f j)
  have hWi : W ≤ PrimeSpectrum.basicOpen (f i) := PrimeSpectrum.basicOpen_mul_le_left _ _
  have hWj : W ≤ PrimeSpectrum.basicOpen (f j) := PrimeSpectrum.basicOpen_mul_le_right _ _
  have hmi : (tilde.toOpen M W).hom (m' i) =
      f i ^ N • affineModuleRestrict F (hWi.trans (hle i)) s := by
    calc
      _ = affineModuleRestrict F hWi
          ((tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom (m' i)) :=
        (hres _ _ hWi _).symm
      _ = affineModuleRestrict F hWi
          (f i ^ N • affineModuleRestrict F (hle i) s) := congrArg _ (hm' i)
      _ = _ := by rw [map_smul, affineModuleRestrict_comp]
  have hmj : (tilde.toOpen M W).hom (m' j) =
      f j ^ N • affineModuleRestrict F (hWj.trans (hle j)) s := by
    calc
      _ = affineModuleRestrict F hWj
          ((tilde.toOpen M (PrimeSpectrum.basicOpen (f j))).hom (m' j)) :=
        (hres _ _ hWj _).symm
      _ = affineModuleRestrict F hWj
          (f j ^ N • affineModuleRestrict F (hle j) s) := congrArg _ (hm' j)
      _ = _ := by rw [map_smul, affineModuleRestrict_comp]
  have hz : (tilde.toOpen M W).hom (f j ^ N • m' i - f i ^ N • m' j) = 0 := by
    calc
      _ = f j ^ N • (tilde.toOpen M W).hom (m' i) -
          f i ^ N • (tilde.toOpen M W).hom (m' j) := by
        rw [map_sub]
        exact congrArg₂ (fun a b => a - b)
          (map_smul (tilde.toOpen M W).hom (f j ^ N) (m' i))
          (map_smul (tilde.toOpen M W).hom (f i ^ N) (m' j))
      _ = 0 := by rw [hmi, hmj, smul_comm, sub_self]
  obtain ⟨q, hq⟩ := IsLocalizedModule.Away.exists_of_eq (f i * f j)
    (f := (tilde.toOpen M W).hom)
    (x := f j ^ N • m' i - f i ^ N • m' j) (y := 0)
    (by simpa only [map_zero] using hz)
  exact ⟨q, by simpa using hq⟩

/-- Finite compatible-fraction patching in the original module suffices to
extend an actual section from any compact open to the whole spectrum. -/
theorem tilde_section_extends_of_fraction_patching (M : ModuleCat.{u} R)
    (hPatch : ∀ (ι : Type u) [Finite ι] (f : ι → R) (n : ℕ) (m : ι → M),
      (∀ i j, ∃ N : ℕ,
        (f i * f j) ^ N • (f j ^ n • m i - f i ^ n • m j) = 0) →
      ∃ x : M, ∀ i, ∃ N : ℕ, f i ^ N • (f i ^ n • x - m i) = 0)
    (U : (Spec R).Opens) (hUc : IsCompact U.1)
    (s : (modulesSpecToSheaf.obj (tilde M)).obj.obj (op U)) :
    ∃ x : M, (tilde.toOpen M U).hom x = s := by
  classical
  let F : TopCat.Sheaf (ModuleCat.{u} R) (PrimeSpectrum.Top R) :=
    modulesSpecToSheaf.obj (tilde M)
  obtain ⟨ι, hι, f, hf, n, m, hm, hc⟩ := tilde_section_finite_fractions M U hUc s
  let := hι
  obtain ⟨x, hx⟩ := hPatch ι f n m hc
  refine ⟨x, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' F (fun i => PrimeSpectrum.basicOpen (f i)) U
    (fun i => homOfLE (by rw [hf]; exact le_iSup (fun j => PrimeSpectrum.basicOpen (f j)) i))
  · rw [hf]
  · intro i
    have hEq : (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom
        (f i ^ n • x - m i) = 0 := by
      obtain ⟨q, hq⟩ := hx i
      have hq' := congrArg (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom hq
      rw [map_smul, map_zero] at hq'
      exact ((tilde M).isSMulRegular_of_le_basicOpen
        (le_refl (PrimeSpectrum.basicOpen (f i)))).pow q |>.right_eq_zero_of_smul hq'
    rw [map_sub, map_smul, hm] at hEq
    have hEq' : (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom x =
        affineModuleRestrict F
          (by rw [hf]; exact le_iSup (fun j => PrimeSpectrum.basicOpen (f j)) i) s := by
      apply ((tilde M).isSMulRegular_of_le_basicOpen
        (le_refl (PrimeSpectrum.basicOpen (f i)))).pow n
      exact sub_eq_zero.mp hEq
    change (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom x = _
    exact hEq'

/-- On a Noetherian affine spectrum, actual arbitrary-open restriction
surjectivity follows from finite compatible-fraction patching. The patching
condition is algebraic and remains an explicit premise here. -/
theorem tilde_isFlasque_of_fraction_patching [IsNoetherianRing R]
    (M : ModuleCat.{u} R)
    (hPatch : ∀ (ι : Type u) [Finite ι] (f : ι → R) (n : ℕ) (m : ι → M),
      (∀ i j, ∃ N : ℕ,
        (f i * f j) ^ N • (f j ^ n • m i - f i ^ n • m j) = 0) →
      ∃ x : M, ∀ i, ∃ N : ℕ, f i ^ N • (f i ^ n • x - m i) = 0) :
    ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde M)).IsFlasque := by
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro s
  obtain ⟨x, hx⟩ := tilde_section_extends_of_fraction_patching M hPatch V.unop
    (NoetherianSpace.isCompact _) s
  refine ⟨(tilde.toOpen M U.unop).hom x, ?_⟩
  change (tilde.toOpen M V.unop).hom x = s
  exact hx

end Normalizer
