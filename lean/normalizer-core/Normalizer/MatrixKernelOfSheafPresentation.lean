import Normalizer.DirectImageFinitePresentation
import Normalizer.AffineHigherVanishing

/-! The direct image of the kernel in a short exact sheaf presentation is computed
by the finite matrix of the two other direct images on an affine chart. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u
variable {X B : Scheme.{u}} {m n : ℕ}

/-- Open restriction preserves finite limits of actual module sheaves. Its preservation
of monomorphisms follows by evaluating on the image open. -/
theorem schemeModuleRestriction_preservesFiniteLimits (f : X ⟶ B) [IsOpenImmersion f] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  let F := Scheme.Modules.restrictFunctor f
  have : F.Additive := Functor.additive_of_iso (Scheme.Modules.restrictFunctorIsoPullback f).symm
  have : F.PreservesMonomorphisms := by
    constructor
    intro M N φ hφ
    apply (Scheme.Modules.toPresheaf X).mono_of_mono_map
    have h := (Scheme.Modules.toPresheaf B).map_mono φ
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro V
    exact (NatTrans.mono_iff_mono_app φ.mapPresheaf).mp h (op (f ''ᵁ V.unop))
  have : PreservesColimitsOfSize.{u,u} F :=
    inferInstanceAs (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor f))
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  exact F.preservesFiniteLimits_of_preservesHomology

/-- The kernel in a short exact sheaf presentation has the affine matrix-kernel
chart obtained from the two direct-image charts and the commuting differential. -/
def schemeDirectImageAffineMatrixKernelIsoOfShortExact (π : X ⟶ B) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) (U : B.affineOpens) (A : Matrix (Fin m) (Fin n) Γ(B, U.1))
    (eMiddle : ((Scheme.Modules.pushforward π).obj S.X₂).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B, U.1) (Fin n → Γ(B, U.1))))
    (eLast : ((Scheme.Modules.pushforward π).obj S.X₃).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B, U.1) (Fin m → Γ(B, U.1))))
    (comm : (Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec).map S.g ≫
      eLast.hom = eMiddle.hom ≫ tilde.map (ModuleCat.ofHom A.mulVecLin)) :
    ((Scheme.Modules.pushforward π).obj S.X₁).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B, U.1) A.mulVecLin.ker) := by
  let F := Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec
  have := schemeModuleRestriction_preservesFiniteLimits U.2.fromSpec
  have : (Scheme.Modules.restrictFunctor U.2.fromSpec).Additive :=
    Functor.additive_of_iso (Scheme.Modules.restrictFunctorIsoPullback U.2.fromSpec).symm
  let d := ModuleCat.ofHom A.mulVecLin
  let T := tilde.functor Γ(B, U.1)
  have : T.PreservesHomology := tilde_preservesHomology
  have : PreservesFiniteLimits T := T.preservesFiniteLimits_of_preservesHomology
  exact F.mapIso (hS.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)) ≪≫
    PreservesKernel.iso F S.g ≪≫ kernel.mapIso _ _ eMiddle eLast comm ≪≫
    (PreservesKernel.iso T d).symm ≪≫ T.mapIso (ModuleCat.kernelIsoKer d)

/-- In the chart constructed from a short exact sequence, the inclusion into the middle
term is exactly the inclusion of the matrix kernel, with the stated middle frame. -/
theorem schemeDirectImageAffineMatrixKernelIsoOfShortExact_hom_inclusion (π : X ⟶ B) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) (U : B.affineOpens) (A : Matrix (Fin m) (Fin n) Γ(B, U.1))
    (eMiddle : ((Scheme.Modules.pushforward π).obj S.X₂).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B, U.1) (Fin n → Γ(B, U.1))))
    (eLast : ((Scheme.Modules.pushforward π).obj S.X₃).restrict U.2.fromSpec ≅
      tilde (ModuleCat.of Γ(B, U.1) (Fin m → Γ(B, U.1))))
    (comm : (Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec).map S.g ≫
      eLast.hom = eMiddle.hom ≫ tilde.map (ModuleCat.ofHom A.mulVecLin)) :
    (schemeDirectImageAffineMatrixKernelIsoOfShortExact π S hS U A eMiddle eLast comm).hom ≫
      tilde.map (ModuleCat.ofHom A.mulVecLin.ker.subtype) =
      (Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec).map S.f ≫
        eMiddle.hom := by
  let F := Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec
  let T := tilde.functor Γ(B, U.1)
  let d := ModuleCat.ofHom A.mulVecLin
  let I := hS.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)
  have hi : I.hom ≫ kernel.ι S.g = S.f :=
    hS.fIsKernel.conePointUniqueUpToIso_hom_comp (kernelIsKernel S.g) WalkingParallelPair.zero
  have he : T.map (ModuleCat.kernelIsoKer d).hom ≫ T.map (ModuleCat.ofHom d.hom.ker.subtype) =
      T.map (kernel.ι d) := by
    rw [← T.map_comp, ModuleCat.kernelIsoKer_hom_ker_subtype]
  have := schemeModuleRestriction_preservesFiniteLimits U.2.fromSpec
  have : (Scheme.Modules.restrictFunctor U.2.fromSpec).Additive :=
    Functor.additive_of_iso (Scheme.Modules.restrictFunctorIsoPullback U.2.fromSpec).symm
  have : T.PreservesHomology := tilde_preservesHomology
  have : PreservesFiniteLimits T := T.preservesFiniteLimits_of_preservesHomology
  change (F.map I.hom ≫ (PreservesKernel.iso F S.g).hom ≫
    (kernel.mapIso _ _ eMiddle eLast comm).hom ≫ (PreservesKernel.iso T d).inv ≫
    T.map (ModuleCat.kernelIsoKer d).hom) ≫ T.map (ModuleCat.ofHom d.hom.ker.subtype) = _
  simp only [Category.assoc, he, PreservesKernel.iso_inv_ι, kernel.mapIso_hom,
    PreservesKernel.iso_hom]
  change F.map I.hom ≫ kernelComparison S.g F ≫
    kernel.lift (T.map d) (kernel.ι (F.map S.g) ≫ eMiddle.hom) _ ≫ kernel.ι (T.map d) = _
  rw [kernel.lift_ι, kernelComparison_comp_ι_assoc, ← F.map_comp_assoc, hi]

end Normalizer
