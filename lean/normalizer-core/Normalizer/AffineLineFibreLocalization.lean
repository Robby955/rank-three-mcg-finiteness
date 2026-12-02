import Normalizer.FlatFieldFibreLineSections
import Normalizer.AffinePushforwardChart
import Normalizer.FiniteBundlePresentation
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange

/-! Arbitrary field base change on affine opens for lines without a chosen global frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct Limits
universe u

section Algebra
variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [Module S N] [IsScalarTower R S N] [SMulCommClass S A N]

private abbrev scalarLift (f : M →ₗ[R] N) : S ⊗[R] M →ₗ[R] N :=
  TensorProduct.lift (((Algebra.linearMap S (Module.End S (M →ₗ[R] N))).flip f).restrictScalars R)

/-- The scalar-extension comparison, written on the right tensor product so that
the affine coordinate ring acts on the left factor. -/
def sectionBaseChangeTensorMap (f : M →ₗ[R] N) (h : ∀ a : A, ∀ m, f (a • m) = a • f m) :
    M ⊗[R] S →ₗ[A] N where
  toFun := (scalarLift (S := S) f).comp (TensorProduct.comm R M S).toLinearMap
  map_add' := map_add _
  map_smul' a z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m s =>
      change s • f (a • m) = a • (s • f m)
      rw [h,smul_comm]
    | add x y hx hy => simp only [smul_add,map_add,hx,hy]

/-- Bijectivity of the comparison in right-tensor coordinates is equivalent
to base change for the original map. -/
theorem sectionBaseChangeTensorMap_bijective_iff (f : M →ₗ[R] N) (h : ∀ a : A, ∀ m, f (a • m) = a • f m) :
    Function.Bijective (sectionBaseChangeTensorMap (S := S) f h) ↔ IsBaseChange S f := by
  change Function.Bijective ((scalarLift (S := S) f) ∘ (TensorProduct.comm R M S)) ↔ Function.Bijective _
  exact Function.Bijective.of_comp_iff _ (TensorProduct.comm R M S).bijective

end Algebra

/-- Local line frames give a finite presentation of the sheaf. -/
theorem schemeLineCharts_isFinitePresentation {X : Scheme.{u}} (L : X.Modules) (hL : schemeLineCharts L) : L.IsFinitePresentation := by
  let I := ULift.{u} (Fin 1)
  let O := (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  let := HasFiniteBiproducts.of_hasFiniteProducts (C := X.Modules)
  let e : schemeTrivialBundle X I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  apply schemeFinitePresentation_of_bundleCharts (I := I) L
  intro x
  obtain ⟨T,hx,⟨f⟩⟩ := hL x
  exact ⟨T,hx,⟨(SheafOfModules.overFunctor X.ringCatSheaf T).mapIso e ≪≫ f⟩⟩

variable {B X : Scheme.{u}} (π : X ⟶ B) {k : Type u} [Field k] (g : Spec (.of k) ⟶ B)

set_option maxRecDepth 5000 in
/-- Field base change on an affine source chart for an arbitrary line bundle,
including affine charts on which the line need not have a single frame. -/
theorem schemeBundleFibreSectionMap_affine_isBaseChange [IsAffine B] (L : X.Modules)
    (hL : schemeLineCharts L) (V : X.affineOpens) :
    letI := (schemeFieldPointScalar g).toAlgebra
    sectionsIsBaseChange (schemeBundleSectionsOverBase π L) (schemeFieldFibreSections π g L)
      (schemeBundleFibreSectionMap π g L) V.1 := by
  let R := Γ(B,⊤)
  let A := Γ(X,V.1)
  let i := pullback.fst π g
  let q := pullback.snd π g
  let L' := (Scheme.Modules.pullback i).obj L
  let P := (Scheme.Modules.pushforward i).obj L'
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
  let F := schemeBundleSectionsOverBase π L
  let G := schemeFieldFibreSections π g L
  let := (schemeFieldPointScalar g).toAlgebra
  let := (π.appLE ⊤ V.1 le_top).hom.toAlgebra
  let (Z : X.Opens) : Module R (G.obj.obj (op Z)) := Module.compHom _ (schemeFieldPointScalar g)
  let (Z : X.Opens) : IsScalarTower R k (G.obj.obj (op Z)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f (Z : X.Opens) : F.obj.obj (op Z) →ₗ[R] G.obj.obj (op Z) := ((schemeBundleFibreSectionMap π g L).app (op Z)).hom
  let M := F.obj.obj (op V.1)
  let N := G.obj.obj (op V.1)
  let : Module A M := (L.val.obj (op V.1)).isModule
  let : Module A N := (P.val.obj (op V.1)).isModule
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : SMulCommClass k A N := ⟨fun c a z => smul_comm (schemeConstantAt q (i ⁻¹ᵁ V.1) c) (i.app V.1 a) (show Γ(L',i ⁻¹ᵁ V.1) from z)⟩
  have lin (a : A) (z : M) : f V.1 (a • z) = a • f V.1 z := (η.val.app (op V.1)).hom.map_smul a z
  let α := sectionBaseChangeTensorMap (S := k) (f V.1) lin
  change IsBaseChange k (f V.1)
  apply (sectionBaseChangeTensorMap_bijective_iff (S := k) _ lin).mp
  let T : Set A := {r | Nonempty ((SheafOfModules.unit X.ringCatSheaf).over (X.basicOpen r) ≅ L.over (X.basicOpen r))}
  have cover : Ideal.span T = ⊤ := by
    apply (V.2.iSup_basicOpen_eq_self_iff (s := T)).mp
    refine le_antisymm (iSup_le fun r : T => X.basicOpen_le r.val) ?_
    intro x hx
    obtain ⟨O,hxO,⟨e⟩⟩ := hL x
    obtain ⟨r,hr,hxr⟩ := V.2.exists_basicOpen_le ⟨x,hxO⟩ hx
    exact Opens.mem_iSup.mpr ⟨⟨r,⟨schemeLineChartRestrict hr e⟩⟩,hxr⟩
  let D (r : T) := X.basicOpen r.val
  let j (r : T) := X.basicOpen_le r.val
  let Mr (r : T) := F.obj.obj (op (D r))
  let Nr (r : T) := G.obj.obj (op (D r))
  let (r : T) : Module A (Mr r) := sectionScalars L (j r)
  let (r : T) : Module A (Nr r) := sectionScalars P (j r)
  have (r : T) : IsScalarTower R A (Mr r) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a z
    change X.presheaf.map (homOfLE (j r)).op (π.appLE ⊤ V.1 le_top a) • (show Γ(L,D r) from z) = π.appLE ⊤ (D r) le_top a • (show Γ(L,D r) from z)
    exact congrArg (fun c : Γ(X,D r) => c • (show Γ(L,D r) from z)) (ConcreteCategory.congr_hom (π.appLE_map le_top (homOfLE (j r)).op) a)
  have (r : T) : SMulCommClass k A (Nr r) := ⟨fun c a z =>
    smul_comm (schemeConstantAt q (i ⁻¹ᵁ D r) c) (i.app (D r) (X.presheaf.map (homOfLE (j r)).op a))
      (show Γ(L',i ⁻¹ᵁ D r) from z)⟩
  let u (r : T) : M →ₗ[A] Mr r := sectionRestriction L (j r)
  let v (r : T) : N →ₗ[A] Nr r := sectionRestriction P (j r)
  have := schemeLineCharts_isFinitePresentation L hL
  have := schemeLineCharts_isFinitePresentation L' (schemePullback_lineCharts i L hL)
  have (r : T) : IsLocalizedModule.Away r.val (u r) := affineOpen_localizes L V.2 _ _ rfl
  have : IsAffineHom i := MorphismProperty.pullback_fst (P := @IsAffineHom) π g (isAffineHom_of_isAffine g)
  have (r : T) : IsLocalizedModule.Away r.val (v r) := affinePushforward_localizes i L' V.2 _ _ rfl
  let w (r : T) := AlgebraTensorModule.rTensor R k (u r)
  have lins (r : T) (a : A) (z : Mr r) : f (D r) (a • z) = a • f (D r) z :=
    (η.val.app (op (D r))).hom.map_smul (X.presheaf.map (homOfLE (j r)).op a) z
  let β (r : T) := sectionBaseChangeTensorMap (S := k) (f (D r)) (lins r)
  have hβ (r : T) : Function.Bijective (β r) :=
    (sectionBaseChangeTensorMap_bijective_iff (S := k) _ (lins r)).mpr
      (schemeBundleFibreSectionMap_affineLine_isBaseChange π g L ⟨D r,V.2.basicOpen r.val⟩ r.property.some)
  apply bijective_of_isLocalized_span T cover _ w _ v α
  intro r
  have h : IsLocalizedModule.map (Submonoid.powers r.val) (w r) (v r) α = β r := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers r.val) (w r) (v r)
    rw [IsLocalizedModule.map_comp]
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m c =>
      change (v r) (c • f V.1 m) = c • f (D r) (u r m)
      have nat := ConcreteCategory.congr_hom ((schemeBundleFibreSectionMap π g L).naturality (homOfLE (j r)).op) m
      change (G.obj.map (homOfLE (j r)).op) (c • f V.1 m) = c • f (D r) (u r m)
      rw [map_smul]
      exact congrArg (c • ·) nat.symm
    | add a b ha hb => simp only [map_add,ha,hb]
  rw [h]
  exact hβ r

end Normalizer
