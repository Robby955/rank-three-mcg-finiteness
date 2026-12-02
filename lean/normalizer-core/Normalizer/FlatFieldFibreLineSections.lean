import Normalizer.BundleSectionsOverConstants
import Normalizer.GenericFibreStalk
import Normalizer.RelativeLineCohomology
import Normalizer.FiniteLineCharts

/-! Flat field base change for global sections of a line bundle over an affine base. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct
universe u
variable {B X : Scheme.{u}} (π : X ⟶ B) {k : Type u} [Field k] (g : Spec (.of k) ⟶ B)

/-- A line on a quasi-compact scheme has a finite cover by affine open trivializations. -/
theorem schemeLine_exists_finite_affine_frames [CompactSpace X] (L : X.Modules) (hL : schemeLineCharts L) :
    ∃ (s : Finset X) (V : s → X.affineOpens), (⨆ i, (V i).1) = ⊤ ∧
      ∀ i, Nonempty ((SheafOfModules.unit X.ringCatSheaf).over (V i).1 ≅ L.over (V i).1) := by
  classical
  have localFrame (x : X) : ∃ V : X.affineOpens, x ∈ V.1 ∧
      Nonempty ((SheafOfModules.unit X.ringCatSheaf).over V.1 ≅ L.over V.1) := by
    obtain ⟨U,hx,⟨f⟩⟩ := hL x
    obtain ⟨V,hV,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset (X := X) hx
    exact ⟨⟨V,hV⟩,hxV,⟨schemeLineChartRestrict hVU f⟩⟩
  choose V hv e using localFrame
  have cover : IsOpenCover (fun x => (V x).1) :=
    IsOpenCover.mk (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hv x⟩)
  obtain ⟨s,hs⟩ := cover.exists_finite_of_compactSpace
  exact ⟨s,fun i => V i.val,hs.iSup_eq_top,fun i => e i.val⟩

/-- The fibre section map on an affine trivialization presents scalar extension. -/
theorem schemeBundleFibreSectionMap_affineLine_isBaseChange [IsAffine B] (L : X.Modules)
    (V : X.affineOpens) (e : (SheafOfModules.unit X.ringCatSheaf).over V.1 ≅ L.over V.1) :
    letI := (schemeFieldPointScalar g).toAlgebra
    sectionsIsBaseChange (schemeBundleSectionsOverBase π L) (schemeFieldFibreSections π g L)
      (schemeBundleFibreSectionMap π g L) V.1 := by
  let U : B.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let gU := g ≫ B.topIso.inv
  have hg : gU ≫ U.1.ι = g := by simp [gU,U]
  have hc : (U.1.topIso.inv ≫ gU.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom = schemeFieldPointScalar g := by
    change _ = (g.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
    have eq : U.1.topIso.inv = U.1.ι.appTop := by
      change B.presheaf.map _ = B.presheaf.map _
      congr 1
    rw [eq,← Category.assoc,← Scheme.Hom.comp_appTop,hg]
  have he := schemeFieldFibre_affineLine_tensorSections π g U V le_top gU hg L e
  dsimp only at he
  rw [hc] at he
  obtain ⟨φ,hφ⟩ := he
  let := (schemeFieldPointScalar g).toAlgebra
  let G := schemeFieldFibreSections π g L
  let := Module.compHom (G.obj.obj (op V.1)) (schemeFieldPointScalar g)
  let : IsScalarTower Γ(B,⊤) k (G.obj.obj (op V.1)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : (schemeBundleSectionsOverBase π L).obj.obj (op V.1) →ₗ[Γ(B,⊤)] G.obj.obj (op V.1) :=
    ((schemeBundleFibreSectionMap π g L).app (op V.1)).hom
  change IsBaseChange k f
  exact IsBaseChange.of_equiv φ hφ

/-- Over an affine base, any flat field-valued point commutes with global sections
of a line on a quasi-compact separated family. -/
theorem schemeBundleFibreSectionMap_flat_isBaseChange [IsAffine B] [CompactSpace X] [IsSeparated π]
    (L : X.Modules) (hL : schemeLineCharts L)
    (flat : letI := (schemeFieldPointScalar g).toAlgebra; Module.Flat Γ(B,⊤) k) :
    letI := (schemeFieldPointScalar g).toAlgebra
    sectionsIsBaseChange (schemeBundleSectionsOverBase π L) (schemeFieldFibreSections π g L)
      (schemeBundleFibreSectionMap π g L) ⊤ := by
  let := (schemeFieldPointScalar g).toAlgebra
  obtain ⟨s,V,h,frame⟩ := schemeLine_exists_finite_affine_frames L hL
  apply sectionsIsBaseChange_of_finite_cover _ (fun i => (V i).1) ⊤ (fun _ => le_top) _ _ h
  · intro i
    exact schemeBundleFibreSectionMap_affineLine_isBaseChange π g L (V i) (frame i).some
  · intro i j
    have hd := (isAffineHom_diagonal_iff (f := π)).mp (inferInstance : IsAffineHom (pullback.diagonal π))
    have ha : IsAffineOpen ((V i).1 ⊓ (V j).1) :=
      hd ⊤ (isAffineOpen_top _) _ le_top _ le_top (V i).2 (V j).2
    exact schemeBundleFibreSectionMap_affineLine_isBaseChange π g L ⟨_,ha⟩ (schemeLineChartRestrict inf_le_left (frame i).some)

/-- A flat field-valued morphism to an affine scheme is flat on global scalars. -/
theorem schemeFieldPointScalar_flat [IsAffine B] [Flat g] : (schemeFieldPointScalar g).Flat :=
  g.flat_appTop.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of k)).hom))

/-- The algebraic closure of the generic residue field defines a flat geometric point. -/
theorem schemeGeometricGenericPoint_flat (B : Scheme.{u}) [IsIntegral B] :
    Flat (schemeGeometricPointAt B (genericPoint B)) := by
  let b := genericPoint B
  let k := B.residueField b
  let j := CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))
  have : Flat (Spec.map j) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have := schemeGenericPoint_flat B
  exact (inferInstance : Flat (Spec.map j ≫ B.fromSpecResidueField b))

/-- The comparison at the geometric generic point is an isomorphism on global
sections, with its source and target given by the actual family and fibre sheaves. -/
theorem schemeBundleFibreSectionMap_geometricGeneric_isBaseChange [IsAffine B] [IsIntegral B]
    [CompactSpace X] [IsSeparated π] (L : X.Modules) (hL : schemeLineCharts L) :
    let g := schemeGeometricPointAt B (genericPoint B)
    letI := (schemeFieldPointScalar g).toAlgebra
    sectionsIsBaseChange (schemeBundleSectionsOverBase π L) (schemeFieldFibreSections π g L)
      (schemeBundleFibreSectionMap π g L) ⊤ := by
  have := schemeGeometricGenericPoint_flat B
  exact schemeBundleFibreSectionMap_flat_isBaseChange π _ L hL (schemeFieldPointScalar_flat _)

/-- In the usual direct-image and fibre modules, the scalar-extension comparison
takes each original section to its image under the pullback unit. -/
theorem schemeBundleFibreSectionMap_tensorGlobalSections (L : X.Modules)
    (h : letI := (schemeFieldPointScalar g).toAlgebra
         sectionsIsBaseChange (schemeBundleSectionsOverBase π L) (schemeFieldFibreSections π g L)
           (schemeBundleFibreSectionMap π g L) ⊤) :
    let i := pullback.fst π g
    let M := (Scheme.Modules.pullback i).obj L
    letI := (schemeFieldPointScalar g).toAlgebra
    letI := schemeGlobalSectionsModuleOfMorphism (pullback.snd π g) M
    ∃ e : k ⊗[Γ(B,⊤)] Γ((Scheme.Modules.pushforward π).obj L,⊤) ≃ₗ[k] Γ(M,⊤),
      ∀ z, e (1 ⊗ₜ z) = ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).app ⊤ z := by
  let := (schemeFieldPointScalar g).toAlgebra
  let G := schemeFieldFibreSections π g L
  let := Module.compHom (G.obj.obj (op ⊤)) (schemeFieldPointScalar g)
  let : IsScalarTower Γ(B,⊤) k (G.obj.obj (op ⊤)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : (schemeBundleSectionsOverBase π L).obj.obj (op ⊤) →ₗ[Γ(B,⊤)] G.obj.obj (op ⊤) :=
    ((schemeBundleFibreSectionMap π g L).app (op ⊤)).hom
  change IsBaseChange k f at h
  let e := schemeGlobalBaseSectionEquiv π L
  let d := schemeFieldFibreSectionEquiv π g L
  refine ⟨(e.symm.baseChange Γ(B,⊤) k).trans (h.equiv.trans d),fun z => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,LinearEquiv.trans_apply,h.equiv_tmul,one_smul]
  rfl

end Normalizer
