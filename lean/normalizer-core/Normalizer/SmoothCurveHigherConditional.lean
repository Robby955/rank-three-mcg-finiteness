import Normalizer.SmoothCurveAffineCover
import Normalizer.HigherMayerVietoris
import Normalizer.AffineHigherVanishing
import Normalizer.SectionDegreeConditional

/-! The actual smooth-curve higher-cohomology and degree endpoints,
conditional on the remaining Noetherian affine injective-flasqueness theorem.
The original curve, line, section and zero scheme are retained. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry
universe u

variable (hFlasque : ∀ (R : CommRingCat.{u}), IsNoetherianRing R →
  ∀ I : ModuleCat.{u} R, Injective I →
    ((schemeModulesToAbelianSheaves (Spec R)).obj (tilde I)).IsFlasque)
  {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
  (hdim : topologicalKrullDim X ≤ 1)

include hFlasque p hdim in
/-- Actual higher structure-sheaf vanishing reduces to the single
Noetherian affine injective-flasqueness interface. The affine cover and
all its geometric hypotheses are constructed, not supplied. -/
theorem properSmoothCurve_higherCohomology_of_injective_flasque :
    ∀ n : ℕ, 2 ≤ n → Subsingleton (Sheaf.H
      ((schemeModulesToAbelianSheaves X).obj
        (SheafOfModules.unit X.ringCatSheaf)) n) := by
  have : IsNoetherian X := properScheme_isNoetherian_overField p
  obtain ⟨U, V, hUV, hU, hV, hI⟩ :=
    properSmoothCurve_exists_twoAffineCover p hdim
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : F.IsLocallyFree := schemeUnit_isLocallyFree X
  apply schemeTwoAffine_higherCohomology_of_affine_acyclicity
    U V hUV hU hV hI F
  intro W hW q
  have : IsAffine W.toScheme := hW
  have : IsNoetherianRing Γ(W.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.toScheme⟩
  exact quasicoherent_affine_positiveCohomology_of_injective_flasque
    (hFlasque Γ(W.toScheme, ⊤) inferInstance) (F.restrict W.ι) q

variable [IsAlgClosed k] (L : X.Modules) (s : Γ(L, ⊤))
  {ι : Type u} [Finite ι] (U : ι → X.Opens)
  [∀ a, QuasiCompact (U a).ι]
  (e : ∀ a, (SheafOfModules.unit X.ringCatSheaf).over (U a) ≅ L.over (U a))
  (hU : iSup U = ⊤) (hs : s ≠ 0)

local notation "D" => schemeSectionZeroScheme (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU
local notation "iD" => schemeSectionZeroSchemeι (schemeSectionDualEvaluation L s)
  U (fun a => schemeDualLineFrameIso L (e a)) hU

include hFlasque hdim hs in
/-- The actual standard degree-to-length formula now has only the explicit
Noetherian affine injective-flasqueness interface as its cohomological input.
No global vanishing, affine cover, finiteness or length identity is assumed. -/
theorem properSmoothCurve_section_degree_eq_length_of_injective_flasque :
    letI := schemeGlobalFunctionsAlgebra (iD ≫ p)
    schemeCohomologicalLineDegree p L = (Module.finrank k Γ(D, ⊤) : ℤ) := by
  exact properSmoothCurve_section_degree_eq_length_of_structure_vanishing
    p L s U e hU hs hdim
    (properSmoothCurve_higherCohomology_of_injective_flasque hFlasque p hdim)

end Normalizer
