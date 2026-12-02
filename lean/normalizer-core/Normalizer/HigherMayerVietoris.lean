import Normalizer.TwoAffineCohomology

/-! Higher Mayer–Vietoris vanishing for actual sheaf cohomology.
The local vanishing inputs concern the actual opens and their intersection;
global vanishing is derived from the actual Ext exact sequence. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Abelian
universe u

variable {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤)

include hUV

/-- For an actual two-open cover, local vanishing in degree n+1 and
intersection vanishing in degree n force global vanishing in degree n+1. -/
theorem twoOpenCohomology_succ_subsingleton
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ)
    (hU : Subsingleton (F.H' (n + 1) U))
    (hV : Subsingleton (F.H' (n + 1) V))
    (hI : Subsingleton (F.H' n (U ⊓ V))) :
    Subsingleton (F.H (n + 1)) := by
  let S := twoOpenCoverSquare U V hUV
  let : Subsingleton (F.H' (n + 1) S.X₂) := hU
  let : Subsingleton (F.H' (n + 1) S.X₃) := hV
  have hz (x : F.H (n + 1)) : x = 0 := by
    let e := sheafCohomologyTerminalEquiv _ isTerminalTop F (n + 1)
    let y := e.symm x
    have ht : S.toBiprod F (n + 1) y = 0 := by
      apply (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.injective
      exact Subsingleton.elim _ _
    have hy : (Ext.mk₀ S.shortComplex.g).comp y (zero_add (n + 1)) = 0 := by
      rw [← S.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply, ht]
      simp only [map_zero]
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ S.shortComplex_shortExact F
      y hy (show 1 + n = n + 1 by omega)
    have hz0 : z = 0 :=
      @Subsingleton.elim (F.H' n (U ⊓ V)) hI z 0
    have hy0 : y = 0 := by
      rw [hz0] at hz
      simpa using hz.symm
    calc
      x = e y := (e.apply_symm_apply x).symm
      _ = 0 := by rw [hy0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The same actual Mayer–Vietoris implication in degree n≥2, with local
inputs expressed as cohomology of the actual restricted module sheaves. -/
theorem schemeTwoOpen_higherCohomology_subsingleton
    (F : X.Modules) (n : ℕ) (hn : 2 ≤ n)
    (hU : Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves U.toScheme).obj (F.restrict U.ι)) n))
    (hV : Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves V.toScheme).obj (F.restrict V.ι)) n))
    (hI : Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves (U ⊓ V).toScheme).obj
        (F.restrict (U ⊓ V).ι)) (n - 1))) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) n) := by
  let := hU
  let := hV
  let := hI
  have he : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hU' : Subsingleton (((schemeModulesToAbelianSheaves X).obj F).H' n U) :=
    (schemeOpenCohomologyEquiv U F n).injective.subsingleton
  have hV' : Subsingleton (((schemeModulesToAbelianSheaves X).obj F).H' n V) :=
    (schemeOpenCohomologyEquiv V F n).injective.subsingleton
  have hI' : Subsingleton
      (((schemeModulesToAbelianSheaves X).obj F).H' (n - 1) (U ⊓ V)) :=
    (schemeOpenCohomologyEquiv (U ⊓ V) F (n - 1)).injective.subsingleton
  have h := twoOpenCohomology_succ_subsingleton U V hUV
    ((schemeModulesToAbelianSheaves X).obj F) (n - 1)
    (by simpa only [he] using hU') (by simpa only [he] using hV') hI'
  simpa only [he] using h

/-- Positive acyclicity of the actual restrictions to the two opens and
their intersection gives all actual global cohomology vanishings above one. -/
theorem schemeTwoOpen_higherCohomology_of_local_positive
    (F : X.Modules)
    (hU : ∀ q : ℕ, Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves U.toScheme).obj (F.restrict U.ι)) (q + 1)))
    (hV : ∀ q : ℕ, Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves V.toScheme).obj (F.restrict V.ι)) (q + 1)))
    (hI : ∀ q : ℕ, Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves (U ⊓ V).toScheme).obj
        (F.restrict (U ⊓ V).ι)) (q + 1))) :
    ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) n) := by
  intro n hn
  apply schemeTwoOpen_higherCohomology_subsingleton U V hUV F n hn
  · simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hU (n - 1)
  · simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hV (n - 1)
  · have he : n - 2 + 1 = n - 1 := by omega
    simpa only [he] using hI (n - 2)

/-- Conditional two-affine vanishing: an affine-intersection cover and
positive acyclicity on the actual affine restrictions imply the global
higher vanishing. No global vanishing or dimension statement is an input. -/
theorem schemeTwoAffine_higherCohomology_of_affine_acyclicity
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hI : IsAffineOpen (U ⊓ V))
    (F : X.Modules)
    (hAffine : ∀ (W : X.Opens), IsAffineOpen W → ∀ q : ℕ,
      Subsingleton (Sheaf.H
        ((schemeModulesToAbelianSheaves W.toScheme).obj (F.restrict W.ι)) (q + 1))) :
    ∀ n : ℕ, 2 ≤ n →
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) n) :=
  schemeTwoOpen_higherCohomology_of_local_positive U V hUV F
    (hAffine U hU) (hAffine V hV) (hAffine (U ⊓ V) hI)

end Normalizer
