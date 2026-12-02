import Normalizer.SheafCokernelFinitePresentation
import Normalizer.CorankOneFamilyModel
import Normalizer.AffineStalks
import Normalizer.RestrictionStalks
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! Finite presentation of sheaves with affine charts given by finite matrix kernels. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Normalizer

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
variable {B : Scheme.{u}} {m n : ℕ}

/-- An affine chart identifying an actual sheaf with the sheaf of a matrix kernel. -/
def schemeAffineMatrixKernelChart (P : B.Modules) (U : B.affineOpens)
    (A : Matrix (Fin m) (Fin n) Γ(B, U.1)) : Prop :=
  Nonempty (P.restrict (U.2.isoSpec.inv ≫ U.1.ι) ≅
    tilde (ModuleCat.of Γ(B, U.1) A.mulVecLin.ker))

/-- Over a locally Noetherian base, affine sheaf identifications with kernels of
finite matrices give finite presentation of the original sheaf. -/
theorem schemeSheaf_isFinitePresentation_of_affineMatrixKernelCharts [IsLocallyNoetherian B]
    (P : B.Modules) (h : ∀ x : B, ∃ U : B.affineOpens, x ∈ U.1 ∧
      ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Γ(B, U.1)),
        schemeAffineMatrixKernelChart P U A) : P.IsFinitePresentation := by
  classical
  choose U hx m n A hchart using h
  have cover : IsOpenCover (fun x ↦ (U x).1) := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  let 𝒰 := Scheme.AffineOpenCover.ofIsOpenCover (fun x ↦ (U x).1) cover (fun x ↦ (U x).2)
  apply sheaf_isFinitePresentation_of_affineCover P 𝒰
  intro x
  obtain ⟨e⟩ := hchart x
  have : IsNoetherianRing Γ(B, (U x).1) := IsLocallyNoetherian.component_noetherian (U x)
  let K := ModuleCat.of Γ(B, (U x).1) (A x).mulVecLin.ker
  have : Module.FinitePresentation Γ(B, (U x).1) K :=
    Module.finitePresentation_of_finite _ (A x).mulVecLin.ker
  obtain ⟨Q, hQ⟩ := tilde_exists_finitePresentation K
  let := hQ
  exact ⟨Q.ofIsIso e.inv, inferInstance⟩

private abbrev matrixLocalizationCoordinates {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] (k : ℕ) : (Fin k → R) →ₗ[R] (Fin k → S) :=
  LinearMap.pi fun i ↦ Algebra.linearMap R S ∘ₗ LinearMap.proj i

private theorem matrixLocalization_map {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] (T : Submonoid R) [IsLocalization T S]
    (A : Matrix (Fin m) (Fin n) R) :
    IsLocalizedModule.map T (matrixLocalizationCoordinates S n)
      (matrixLocalizationCoordinates S m) A.mulVecLin =
      (A.map (algebraMap R S)).mulVecLin.restrictScalars R := by
  apply IsLocalizedModule.linearMap_ext T (matrixLocalizationCoordinates S n)
    (matrixLocalizationCoordinates S m)
  rw [IsLocalizedModule.map_comp]
  apply LinearMap.ext
  intro v
  funext i
  exact RingHom.map_mulVec _ A v i

/-- The stalk of the associated sheaf of a finite matrix kernel identifies canonically
with the kernel of its matrix of local coefficients. This holds in every corank. -/
def affineMatrixKernelStalkEquiv {R : CommRingCat.{u}} (A : Matrix (Fin m) (Fin n) R)
    (x : PrimeSpectrum R) :
    (tilde (ModuleCat.of R A.mulVecLin.ker)).presheaf.stalk x ≃ₗ[(Spec R).presheaf.stalk x]
      (A.map (algebraMap R ((Spec R).presheaf.stalk x))).mulVecLin.ker := by
  let S := (Spec R).presheaf.stalk x
  let K := ModuleCat.of R A.mulVecLin.ker
  let := affineStalk_isScalarTower K x
  let : IsLocalization.AtPrime S x.asIdeal :=
    inferInstanceAs (IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk x) x.asIdeal)
  let T := x.asIdeal.primeCompl
  let f := matrixLocalizationCoordinates (R := R) S n
  let g := matrixLocalizationCoordinates (R := R) S m
  let N := A.mulVecLin.ker.localized' S T f
  let q := A.mulVecLin.ker.toLocalized' S T f
  let : IsLocalizedModule T (tilde.toStalk K x).hom :=
    tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk K x
  let e := IsLocalizedModule.linearEquiv T (tilde.toStalk K x).hom q
  let := IsLocalization.linearMap_compatibleSMul T S ((tilde K).presheaf.stalk x) N
  have hN : N = (A.map (algebraMap R S)).mulVecLin.ker := by
    change A.mulVecLin.ker.localized' S T f = _
    rw [LinearMap.localized'_ker_eq_ker_localizedMap S T f g]
    dsimp only [f, g]
    rw [matrixLocalization_map]
    rfl
  exact (e.restrictScalars S).trans (LinearEquiv.ofEq _ _ hN)

/-- On germs of vectors over the affine ring, the stalk equivalence localizes
each individual coordinate by the canonical ring homomorphism. -/
theorem affineMatrixKernelStalkEquiv_toStalk {R : CommRingCat.{u}}
    (A : Matrix (Fin m) (Fin n) R) (x : PrimeSpectrum R) (v : A.mulVecLin.ker) (i : Fin n) :
    (affineMatrixKernelStalkEquiv A x
      ((tilde.toStalk (ModuleCat.of R A.mulVecLin.ker) x).hom v)).val i =
      algebraMap R ((Spec R).presheaf.stalk x) (v.val i) := by
  let S := (Spec R).presheaf.stalk x
  let K := ModuleCat.of R A.mulVecLin.ker
  let T := x.asIdeal.primeCompl
  let : IsLocalization T S :=
    inferInstanceAs (IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk x) x.asIdeal)
  let f := matrixLocalizationCoordinates (R := R) S n
  let q := A.mulVecLin.ker.toLocalized' S T f
  let : IsLocalizedModule T (tilde.toStalk K x).hom :=
    tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk K x
  change ((IsLocalizedModule.linearEquiv T (tilde.toStalk K x).hom q)
    ((tilde.toStalk K x).hom v)).val i = _
  rw [IsLocalizedModule.linearEquiv_apply]
  rfl

attribute [local instance] RingHomInvPair.of_ringEquiv

private def matrixKernelChangeRing {R S : Type u} [CommRing R] [CommRing S]
    (σ : R ≃+* S) (A : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin m) (Fin n) S)
    (h : ∀ i j, σ (A i j) = C i j) :
    A.mulVecLin.ker ≃ₛₗ[RingHomClass.toRingHom σ] C.mulVecLin.ker := by
  have hC : C = A.map σ.toRingHom := Matrix.ext fun i j ↦ (h i j).symm
  have hA : A = C.map σ.symm.toRingHom := Matrix.ext fun i j ↦
    (σ.symm_apply_eq.mpr (h i j).symm).symm
  exact
    { toFun := fun v ↦ ⟨σ ∘ v.val, by rw [hC]; exact (matrixKernelSpecialize σ.toRingHom A v).2⟩
      invFun := fun v ↦ ⟨σ.symm ∘ v.val, by rw [hA]; exact (matrixKernelSpecialize σ.symm.toRingHom C v).2⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ σ.symm_apply_apply (v.val i))
      right_inv := fun v ↦ Subtype.ext (funext fun i ↦ σ.apply_symm_apply (v.val i))
      map_add' := fun v w ↦ Subtype.ext (funext fun i ↦ σ.map_add (v.val i) (w.val i))
      map_smul' := fun a v ↦ Subtype.ext (funext fun i ↦ σ.map_mul a (v.val i)) }

private theorem affineKernelChart_scalar (U : B.affineOpens) (y : PrimeSpectrum Γ(B, U.1))
    (a : Γ(B, U.1)) : restrictionLocalRingEquiv U.2.fromSpec y
      (algebraMap Γ(B, U.1) ((Spec Γ(B, U.1)).presheaf.stalk y) a) =
      B.presheaf.germ U.1 (U.2.fromSpec y) (U.2.isoSpec.inv y).2 a := by
  apply (ConcreteCategory.bijective_of_isIso (U.2.fromSpec.stalkMap y)).injective
  change (asIso (U.2.fromSpec.stalkMap y)).hom ((asIso (U.2.fromSpec.stalkMap y)).inv _) = _
  rw [Iso.inv_hom_id_apply, Scheme.Hom.germ_stalkMap_apply, U.2.fromSpec_app_self]
  simp only [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

/-- Transport a construction indexed by the affine spectrum to the points of its chart. -/
def affineChartPointRec (U : B.affineOpens) {T : U.1 → Sort*}
    (c : ∀ y : PrimeSpectrum Γ(B,U.1), T (U.2.isoSpec.inv y)) (b : U.1) : T b :=
  (Subtype.ext (U.2.fromSpec_primeIdealOf b) : U.2.isoSpec.inv (U.2.primeIdealOf b) = b) ▸ c _

theorem affineChartPointRec_fromSpec (U : B.affineOpens) {T : U.1 → Sort*}
    (c : ∀ y : PrimeSpectrum Γ(B,U.1), T (U.2.isoSpec.inv y)) (y : PrimeSpectrum Γ(B,U.1)) :
    affineChartPointRec U c (U.2.isoSpec.inv y) = c y := by
  have transport (t : PrimeSpectrum Γ(B,U.1)) (e : U.2.isoSpec.inv t = U.2.isoSpec.inv y)
      (h : t = y) : e ▸ c t = c y := by subst t; rfl
  exact transport _ _ (U.2.fromSpec.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf _))

set_option maxHeartbeats 800000 in
/-- The explicit stalk equivalence induced by an affine matrix-kernel chart sends
the stalk of the original sheaf to the kernel of the matrix of germs. -/
def schemeAffineMatrixKernelStalkEquiv (P : B.Modules) (U : B.affineOpens)
    (A : Matrix (Fin m) (Fin n) Γ(B, U.1))
    (e : P.restrict (U.2.isoSpec.inv ≫ U.1.ι) ≅
      tilde (ModuleCat.of Γ(B, U.1) A.mulVecLin.ker)) (b : U.1) :
    P.presheaf.stalk b ≃ₗ[B.presheaf.stalk b] (schemeStalkMatrix A b).mulVecLin.ker := by
  apply affineChartPointRec U (T := fun b => P.presheaf.stalk b ≃ₗ[B.presheaf.stalk b]
    (schemeStalkMatrix A b).mulVecLin.ker) _ b
  intro y
  let hb := (U.2.isoSpec.inv y).property
  let σ := restrictionLocalRingEquiv U.2.fromSpec y
  let res := (restrictionStalkEquiv U.2.fromSpec P y).symm
  let chart := (schemeModuleStalkIso e y).trans (affineMatrixKernelStalkEquiv A y)
  let coordinates := matrixKernelChangeRing σ
    (A.map (algebraMap Γ(B, U.1) ((Spec Γ(B, U.1)).presheaf.stalk y)))
    (schemeStalkMatrix A ⟨U.2.fromSpec y, hb⟩)
    (fun i j ↦ affineKernelChart_scalar U y (A i j))
  refine
    { toAddEquiv := (res.toAddEquiv.trans chart.toAddEquiv).trans coordinates.toAddEquiv
      map_smul' := ?_ }
  intro r v
  change coordinates (chart (res (r • v))) = r • coordinates (chart (res v))
  rw [res.map_smulₛₗ, chart.map_smul, coordinates.map_smulₛₗ]
  change σ (σ.symm r) • _ = _
  rw [σ.apply_symm_apply]

end Normalizer
