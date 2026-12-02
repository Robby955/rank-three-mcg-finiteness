import Normalizer.MarkedTwistFibreExact
import Normalizer.AcyclicDirectImageModel
import Normalizer.PrincipalPartsVanishing

/-! Cohomology of the exact sequence obtained by twisting along a marking. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {X B : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (π : X ⟶ B) [IsProper π] [GeometricallyIntegral π] [SmoothOfRelativeDimension 1 π]
    (p : B ⟶ X) (hp : p ≫ π = 𝟙 B) (J : X.Modules) (hJ : schemeLineCharts J)
    (N : ℕ)
    (genus : ∀ b : B, 0 < schemeGeometricFibreGenus π b)
local notation "hI" => smoothMarkedSection_ideal_lineCharts π p hp
local notation "S" => schemeSmoothMarkedTwistSequence π p hp J hJ N
local notation "hS" => And.left (smoothMarkedTwistSequence_exact π p hp J hJ N genus)

include genus in
/-- The thickened marking's restriction sheaf on a geometric curve fibre has finite
degree-zero cohomology and vanishes in all positive cohomological degrees. -/
theorem schemeMarkedTwistQuotient_fibre_finiteAcyclic (b : B)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1) :
    schemeFiniteAcyclicCohomology (schemeGeometricFibreMap π b)
      (schemeGeometricFibreModule π (S).X₃ b) := by
  let i := pullback.fst π (schemeGeometricPointAt B b)
  let q := schemeGeometricFibreMap π b
  let F := Scheme.Modules.pullback i
  let T := (S).map F
  have : IsIntegral (schemeGeometricFibreAt π b) := GeometricallyIntegral.geometrically_isIntegral
    (f := π) (schemeGeometricPointAt B b) i q (.of_hasPullback _ _)
  have hT : T.ShortExact := (smoothMarkedTwistSequence_exact π p hp J hJ N genus).2 b
  have : Mono T.f := hT.mono_f
  have leftLine : schemeLineCharts T.X₁ := schemePullback_lineCharts i J hJ
  have middleLine : schemeLineCharts T.X₂ :=
    schemePullback_lineCharts i _ (schemeDivisorTwist_lineCharts _ J (schemeEffectiveDivisorIdeal_pow_lineCharts _ hI N) hJ)
  obtain ⟨D,j,_,_,⟨e⟩⟩ := properCurve_lineMono_cokernel_finiteClosedStructure q dimC T.f leftLine middleLine
  let e' : cokernel T.f ≅ T.X₃ := (cokernelIsCokernel T.f).coconePointUniqueUpToIso hT.gIsCokernel
  exact schemeFiniteAcyclicCohomology_of_iso q (e.symm ≪≫ e') (finiteClosedStructurePushforward_cohomology j q)

/-- The twist has vanishing first cohomology on a geometric curve fibre precisely
when every class in H¹(J) is a boundary of sections on the thickened marking. -/
theorem schemeMarkedTwist_fibre_H1_iff_jetBoundary_surjective (b : B)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1) :
    let q := schemeGeometricFibreMap π b
    let T := (S).map (Scheme.Modules.pullback (pullback.fst π (schemeGeometricPointAt B b)))
    Subsingleton (schemeModuleCohomologyGraded q T.X₂ 1) ↔
      Function.Surjective (schemeModuleShortExactCohomologyδLinear q T
        ((smoothMarkedTwistSequence_exact π p hp J hJ N genus).2 b)) := by
  apply schemeShortExact_H1_subsingleton_iff_boundary_surjective
  exact (schemeMarkedTwistQuotient_fibre_finiteAcyclic π p hp J hJ N genus b dimC).2 0

/-- Vanishing of the twist's first cohomology, free pushforward charts for the twist
and its restriction, and their section-coordinate comparisons give the natural
cohomology model for J. Exactness on each geometric fibre follows from the marking. -/
theorem schemeHasNaturalAffineCohomologyModel_of_markedTwist
    (vanish : ∀ b : B, Subsingleton (schemeModuleCohomologyGraded (schemeGeometricFibreMap π b)
      (schemeGeometricFibreModule π (S).X₂ b) 1))
    (charts : ∀ x : B, ∃ U : B.affineOpens, x ∈ U.1 ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B,U.1))
      (v : ((Scheme.Modules.pushforward π).obj (S).X₂).restrict U.2.fromSpec ≅
        tilde (ModuleCat.of Γ(B,U.1) (Fin n → Γ(B,U.1))))
      (w : ((Scheme.Modules.pushforward π).obj (S).X₃).restrict U.2.fromSpec ≅
        tilde (ModuleCat.of Γ(B,U.1) (Fin m → Γ(B,U.1))))
      (comm : (Scheme.Modules.pushforward π ⋙ Scheme.Modules.restrictFunctor U.2.fromSpec).map (S).g ≫ w.hom =
        v.hom ≫ tilde.map (ModuleCat.ofHom A.mulVecLin)),
      ∀ b : U.1, schemePresentationFibreCoordinates π S A
        (schemeDirectImageAffineMatrixKernelIsoOfShortExact π S hS U A v w comm) b) :
    schemeHasNaturalAffineCohomologyModel π J := by
  apply schemeHasNaturalAffineCohomologyModel_of_acyclicPresentation π S hS
  intro x
  obtain ⟨U,hx,m,n,A,v,w,comm,coord⟩ := charts x
  refine ⟨U,hx,m,n,A,v,w,comm,fun b => ⟨?_,vanish b,coord b⟩⟩
  exact (smoothMarkedTwistSequence_exact π p hp J hJ N genus).2 b

end Normalizer
