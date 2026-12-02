import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Comparing sections on affine opens and their coordinate spectra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} (F : X.Modules)

/-- Scalar restriction for sections on a smaller open. -/
@[instance_reducible] def sectionScalars {U V : X.Opens} (h : V ≤ U) :
    Module Γ(X, U) Γ(F, V) := Module.compHom _ (X.presheaf.map (homOfLE h).op).hom

/-- Restriction of sections, linear over the ring of the larger open. -/
def sectionRestriction {U V : X.Opens} (h : V ≤ U) :
    letI := sectionScalars F h
    Γ(F, U) →ₗ[Γ(X, U)] Γ(F, V) := by
  letI := sectionScalars F h
  exact { (F.presheaf.map (homOfLE h).op).hom with map_smul' := fun r m => F.val.map_smul _ r m }

private theorem affine_scalar {U : X.Opens} (hU : IsAffineOpen U) (V : (Spec Γ(X, U)).Opens)
    (r : Γ(X, U)) :
    (hU.fromSpec.appIso V).inv (algebraMap Γ(X, U) Γ(Spec Γ(X, U), V) r) =
      X.presheaf.map (homOfLE (show hU.fromSpec ''ᵁ V ≤ U from
        (hU.fromSpec.image_le_opensRange _).trans_eq hU.opensRange_fromSpec)).op r := by
  apply (ConcreteCategory.bijective_of_isIso (hU.fromSpec.appIso V).hom).injective
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  change algebraMap _ _ r = _
  rw [IsAffineOpen.algebraMap_Spec_obj, Scheme.Hom.appIso_hom]
  change _ = (X.presheaf.map _ ≫ hU.fromSpec.app _ ≫ (Spec _).presheaf.map _) r
  rw [hU.fromSpec.naturality_assoc, hU.fromSpec_app_of_le U le_rfl]
  simp [← Functor.map_comp]
  rfl

private def affineSectionsAdd {U W : X.Opens} (hU : IsAffineOpen U)
    (V : (Spec Γ(X, U)).Opens) (hW : W = hU.fromSpec ''ᵁ V) :
    Γ(F.restrict hU.fromSpec, V) ≃+ Γ(F, W) :=
  ((F.restrictAppIso hU.fromSpec V) ≪≫ F.presheaf.mapIso (eqToIso hW).op).addCommGroupIsoToAddEquiv

private theorem affineSectionsAdd_smul {U W : X.Opens} (hU : IsAffineOpen U)
    (V : (Spec Γ(X, U)).Opens) (hW : W = hU.fromSpec ''ᵁ V) (h : W ≤ U) (r : Γ(X, U))
    (s : Γ(F.restrict hU.fromSpec, V)) :
    affineSectionsAdd F hU V hW (r • s) =
      X.presheaf.map (homOfLE h).op r • affineSectionsAdd F hU V hW s := by
  subst W
  change F.presheaf.map (𝟙 _) ((hU.fromSpec.appIso V).inv (algebraMap Γ(X, U) Γ(Spec Γ(X, U), V) r) •
    (show Γ(F, hU.fromSpec ''ᵁ V) from s)) = _
  rw [affine_scalar]
  change F.presheaf.map (𝟙 _) (_ • (show Γ(F, hU.fromSpec ''ᵁ V) from s)) =
    _ • F.presheaf.map (𝟙 _) (show Γ(F, hU.fromSpec ''ᵁ V) from s)
  simp

private def affineSectionsEquiv {U W : X.Opens} (hU : IsAffineOpen U)
    (V : (Spec Γ(X, U)).Opens) (hW : W = hU.fromSpec ''ᵁ V) (h : W ≤ U) :
    letI := sectionScalars F h
    Γ(F.restrict hU.fromSpec, V) ≃ₗ[Γ(X, U)] Γ(F, W) := by
  letI := sectionScalars F h
  exact { affineSectionsAdd F hU V hW with map_smul' := affineSectionsAdd_smul F hU V hW h }

/-- Sections on the affine coordinate spectrum identify linearly with sections on the open. -/
def affineTopEquiv {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(F.restrict hU.fromSpec, ⊤) ≃ₗ[Γ(X, U)] Γ(F, U) := by
  let eqU : U = hU.fromSpec ''ᵁ ⊤ := (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec).symm
  refine { affineSectionsAdd F hU ⊤ eqU with map_smul' := ?_ }
  intro r s
  have h := affineSectionsAdd_smul F hU ⊤ eqU le_rfl r s
  change _ = X.presheaf.map (𝟙 _) r • _ at h
  simpa using h

/-- Localizing on an affine open can be tested on its coordinate spectrum. -/
theorem affineOpen_localizes_iff {U W : X.Opens} (hU : IsAffineOpen U)
    (r : Γ(X, U)) (h : W ≤ U) (hw : W = X.basicOpen r) :
    letI := sectionScalars F h
    IsLocalizedModule.Away r (sectionRestriction F h) ↔
      IsLocalizedModule.Away r (((modulesSpecToSheaf.obj (F.restrict hU.fromSpec)).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom) := by
  let j := hU.fromSpec
  let V := PrimeSpectrum.basicOpen r
  let P := F.restrict j
  let := sectionScalars F h
  let e := affineSectionsEquiv F hU V (hw.trans (hU.fromSpec_image_basicOpen r).symm) h
  let t := affineTopEquiv F hU
  let f := ((modulesSpecToSheaf.obj P).obj.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom
  have he : (sectionRestriction F h).comp t.toLinearMap = e.toLinearMap.comp f := by
    apply LinearMap.ext
    intro s
    let eU : U = j ''ᵁ ⊤ := (j.image_top_eq_opensRange.trans hU.opensRange_fromSpec).symm
    let eW : W = j ''ᵁ V := hw.trans (hU.fromSpec_image_basicOpen r).symm
    change F.val.map (homOfLE h).op (F.val.map (eqToHom eU).op (show Γ(F, j ''ᵁ ⊤) from s)) =
      F.val.map (eqToHom eW).op
        (F.val.map (homOfLE (j.image_mono (show V ≤ ⊤ from le_top))).op (show Γ(F, j ''ᵁ ⊤) from s))
    rw [← F.val.map_comp_apply, ← F.val.map_comp_apply]
    rfl
  refine (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers r) t.toLinearMap t.bijective).symm.trans ?_
  rw [he]
  exact IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers r) e.toLinearMap e.bijective

/-- Quasicoherent sections localize on the principal subopens of every affine chart. -/
theorem affineOpen_localizes [F.IsQuasicoherent] {U W : X.Opens} (hU : IsAffineOpen U)
    (r : Γ(X, U)) (h : W ≤ U) (hw : W = X.basicOpen r) :
    letI := sectionScalars F h
    IsLocalizedModule.Away r (sectionRestriction F h) :=
  (affineOpen_localizes_iff F hU r h hw).mpr
    ((isIso_fromTildeΓ_iff_isLocalizing (F.restrict hU.fromSpec)).mp inferInstance r)

end Normalizer
