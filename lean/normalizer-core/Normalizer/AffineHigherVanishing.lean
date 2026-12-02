import Normalizer.FlasqueCohomology
import Normalizer.AffineH1Vanishing
import Normalizer.SectionCohomologyExact
import Normalizer.SchemeOpenCohomology
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-! Exact associated-sheaf dimension shifting for affine higher cohomology. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {R : CommRingCat.{u}}

/-- The associated-sheaf construction carries module injections to actual
monomorphisms of scheme-module sheaves. -/
theorem tilde_map_mono {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] :
    Mono (tilde.map f) := by
  constructor
  intro Z g h heq
  ext U x
  apply Subtype.ext
  funext y
  apply IsLocalizedModule.map_injective y.1.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap y.1.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap y.1.asIdeal.primeCompl N)
    f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)
  exact congrArg (fun s => s.1 y) (congrArg (fun k => k.app U x) heq)

/-- The actual associated-sheaf functor preserves monomorphisms. -/
theorem tilde_preservesMonomorphisms :
    (tilde.functor R).PreservesMonomorphisms where
  preserves f _ := tilde_map_mono f

/-- The actual associated-sheaf functor preserves exactness. -/
theorem tilde_preservesHomology : (tilde.functor R).PreservesHomology := by
  have := tilde_preservesMonomorphisms (R := R)
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- An injective-module flasqueness theorem suffices to establish actual
positive-degree cohomology vanishing for every associated module sheaf.
The flasqueness input is separate from the cohomology conclusion. -/
theorem tilde_positiveCohomology_of_injective_flasque
    (hFlasque : ∀ (I : ModuleCat.{u} R), Injective I →
      ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde I)).IsFlasque)
    (M : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde M))
      (n + 1)) := by
  have := tilde_preservesMonomorphisms (R := R)
  have := tilde_preservesHomology (R := R)
  have := schemeModulesToAbelianSheaves_additive (Spec R)
  induction n generalizing M with
  | zero => exact tilde_H1_subsingleton M
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let T := (S.map (tilde.functor R)).map (schemeModulesToAbelianSheaves (Spec R))
    have hT : T.ShortExact := schemeModulesToAbelianSheaves_shortExact _ (hS.map _)
    have : T.X₂.IsFlasque := hFlasque S.X₂ inferInstance
    have hI := flasqueAbelianSheaf_positiveCohomology_subsingleton T.X₂ (n + 1)
    have hQ : Subsingleton (Sheaf.H T.X₃ (n + 1)) := ih S.X₃
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hT x
      (Subsingleton.elim _ _) (rfl : (n + 1) + 1 = n + 1 + 1)
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [← hy, hy0, Abelian.Ext.zero_comp]

/-- The associated-sheaf result transports through the actual affine
quasicoherent presentation. -/
theorem quasicoherent_Spec_positiveCohomology_of_injective_flasque
    (hFlasque : ∀ (I : ModuleCat.{u} R), Injective I →
      ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde I)).IsFlasque)
    (F : (Spec R).Modules) [F.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves (Spec R)).obj F) (n + 1)) := by
  have hz := tilde_positiveCohomology_of_injective_flasque hFlasque
    ((modulesSpecToSheaf.obj F).presheaf.obj (op ⊤)) n
  let e := (schemeModulesToAbelianSheaves (Spec R)).mapIso (asIso F.fromTildeΓ)
  let c := ((Sheaf.functorH _ (n + 1)).mapIso e).addCommGroupIsoToAddEquiv
  refine ⟨fun x y => c.symm.injective ?_⟩
  exact hz.elim _ _

/-- The conditional affine result on an actual affine scheme, transported
through its canonical spectrum isomorphism. -/
theorem quasicoherent_affine_positiveCohomology_of_injective_flasque
    {X : Scheme.{u}} [IsAffine X]
    (hFlasque : ∀ (I : ModuleCat.{u} Γ(X, ⊤)), Injective I →
      ((schemeModulesToAbelianSheaves (Spec Γ(X, ⊤))).obj (tilde I)).IsFlasque)
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj F) (n + 1)) := by
  let i := X.isoSpec.inv
  have := schemeIsoRestriction_unit_isIso i F
  let e := (schemeModulesToAbelianSheaves X).mapIso
    (asIso ((Scheme.Modules.restrictAdjunction i).unit.app F))
  have := quasicoherent_Spec_positiveCohomology_of_injective_flasque
    hFlasque (F.restrict i) n
  let c := closedPushforwardCohomologyEquiv i.base
    (TopCat.homeoOfIso (asIso i.base)).isClosedEmbedding
    ((schemeModulesToAbelianSheaves _).obj (F.restrict i)) (n + 1)
  exact (((Sheaf.functorH _ (n + 1)).mapIso e).addCommGroupIsoToAddEquiv.trans c).injective.subsingleton

/-- The conditional affine result for ambient-open actual cohomology. -/
theorem quasicoherent_affineOpen_positiveCohomology_of_injective_flasque
    {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (hFlasque : ∀ (I : ModuleCat.{u} Γ(U.toScheme, ⊤)), Injective I →
      ((schemeModulesToAbelianSheaves (Spec Γ(U.toScheme, ⊤))).obj (tilde I)).IsFlasque)
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Subsingleton (((schemeModulesToAbelianSheaves X).obj F).H' (n + 1) U) := by
  have : IsAffine U.toScheme := hU
  have := quasicoherent_affine_positiveCohomology_of_injective_flasque
    hFlasque (F.restrict U.ι) n
  exact (schemeOpenCohomologyEquiv U F (n + 1)).injective.subsingleton

end Normalizer
