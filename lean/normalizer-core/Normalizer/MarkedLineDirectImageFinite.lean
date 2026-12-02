import Normalizer.MarkedProperConstants
import Normalizer.BundleCohomologyFiniteness
import Normalizer.BundlePushforwardChart
import Normalizer.FactorialCommonLine
import Normalizer.CommonLineFiniteNeighborhood
import Normalizer.MarkedCommonLineFibre
import Normalizer.MarkedSectionCartier

/-! Finite generation of sections of a line bundle on the inverse images
of affine neighborhoods in a locally factorial marked family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u

/-- A line chart is a one-element finite free bundle chart. -/
theorem schemeLineCharts_finiteFrame {Z : Scheme.{u}} (M : Z.Modules) (hM : schemeLineCharts M) (z : Z) :
    ∃ W : Z.Opens, z ∈ W ∧ Nonempty ((schemeTrivialBundle Z (ULift.{u} (Fin 1))).over W ≅ M.over W) := by
  let I := ULift.{u} (Fin 1)
  let O := (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)
  let e : schemeTrivialBundle Z I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  obtain ⟨W,hz,⟨m⟩⟩ := hM z
  exact ⟨W,hz,⟨(SheafOfModules.overFunctor Z.ringCatSheaf W).mapIso e ≪≫ m⟩⟩

private theorem finite_line_on_finite_chart {Z B : Scheme.{u}} (q : Z ⟶ B)
    (M : Z.Modules) (hM : schemeLineCharts M) (V : B.affineOpens)
    [IsFinite (pullback.snd q V.2.fromSpec)] :
    Module.Finite Γ(B,V.1) Γ((Scheme.Modules.pushforward q).obj M,V.1) := by
  have cancel : V.2.isoSpec.hom ≫ V.2.fromSpec = V.1.ι := by rw [← V.2.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have : IsFinite (pullback.snd q V.1.ι) := by
    rw [← cancel, ← pullbackLeftPullbackSndIso_inv_snd_snd q V.2.fromSpec V.2.isoSpec.hom]
    infer_instance
  have : IsFinite (q ∣_ V.1) := by unfold morphismRestrict; infer_instance
  have : IsAffine V.1.toScheme := V.2
  have hW : IsAffineOpen (q ⁻¹ᵁ V.1) := isAffine_of_isAffineHom (q ∣_ V.1)
  let := (q.app V.1).hom.toAlgebra
  have h := (q ∣_ V.1).finite_appTop
  rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso] at h
  change (q.app (V.1.ι ''ᵁ ⊤)).hom.Finite at h
  rw [Scheme.Opens.ι_image_top] at h
  have : Module.Finite Γ(B,V.1) Γ(Z,q ⁻¹ᵁ V.1) := h
  have : Module.Finite Γ(Z,q ⁻¹ᵁ V.1) Γ(M,q ⁻¹ᵁ V.1) :=
    schemeBundle_affineOpen_sections_finite M (schemeLineCharts_finiteFrame M hM) hW
  let := Module.compHom Γ(M,q ⁻¹ᵁ V.1) (q.app V.1).hom
  have : IsScalarTower Γ(B,V.1) Γ(Z,q ⁻¹ᵁ V.1) Γ(M,q ⁻¹ᵁ V.1) := IsScalarTower.of_compHom ..
  exact Module.Finite.trans Γ(Z,q ⁻¹ᵁ V.1) Γ(M,q ⁻¹ᵁ V.1)

/-- Sections of an arbitrary line in the family are finite over the affine base
chart: compare a common subline with the structure sheaf and the given line.
The finite numerator divisor bounds the quotient on sections. -/
theorem markedFamily_exists_finite_lineSections {X B : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (π : X ⟶ B) [IsProper π] [GeometricallyIntegral π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (J : X.Modules) (hJ : schemeLineCharts J) (b : B)
    (dimC : topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1) :
    ∃ V : B.affineOpens, b ∈ V.1 ∧ Module.Finite Γ(B,V.1) Γ((Scheme.Modules.pushforward π).obj J,V.1) := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let O := (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  have hO : schemeLineCharts O := fun _ => ⟨⊤,trivial,⟨Iso.refl _⟩⟩
  obtain ⟨U,hb,A,f,j,hA,hf,hj⟩ := schemeLocallyFactorial_commonLine_chart factorial J hJ (p b)
  have : IsIntegral (π.fiber b) := GeometricallyIntegral.geometrically_isIntegral
    (f := π) (B.fromSpecResidueField b) (π.fiberι b) (π.fiberToSpecResidueField b) (.of_hasPullback _ _)
  obtain ⟨V,hV,_,hfinite⟩ := markedLineMorphismZeroIdeal_exists_finiteChart π p hp j hA hJ U b hb
    (schemeFibre_dim_le_one_of_geometric π b dimC)
  let : Nonempty V.1 := ⟨⟨b,hV⟩⟩
  have : IsNoetherianRing Γ(B,V.1) := IsLocallyNoetherian.component_noetherian V
  let P := Scheme.Modules.pushforward π
  let E := SheafOfModules.evaluation B.ringCatSheaf (op V.1)
  let F := P ⋙ E
  have hconst := markedProperFamily_affine_functions_bijective π p hp V
  let := (π.app V.1).hom.toAlgebra
  have : Module.Finite Γ(B,V.1) Γ(P.obj O,V.1) :=
    Module.Finite.of_surjective (Algebra.linearMap Γ(B,V.1) Γ(X,π ⁻¹ᵁ V.1)) hconst.surjective
  have mono {L : X.Modules} (u : A ⟶ L) (hL : schemeLineCharts L) [IsIso (u.over U)] : Mono u := by
    apply schemeLineMorphism_mono_of_ne_zero u hA hL
    have hn := schemeMarkedFibre_lineMorphism_ne_zero π p hp u hA hL b
      (schemeLineMorphismZeroIdeal_notMem_of_isIso_over u hA hL U _ hb)
    exact fun zero => hn (zero ▸ Functor.map_zero ..)
  have := mono f hO
  have := mono j hJ
  let R := B.ringCatSheaf.obj.obj (op V.1)
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing Γ(B,V.1))
  let H := SheafOfModules.evaluation X.ringCatSheaf (op (π ⁻¹ᵁ V.1))
  have inj : Function.Injective (F.map f).hom := (ModuleCat.mono_iff_injective (H.map f)).mp inferInstance
  have : Module.Finite R (F.obj O) := inferInstanceAs (Module.Finite Γ(B,V.1) Γ(P.obj O,V.1))
  have hAf : Module.Finite R (F.obj A) := Module.Finite.of_injective (F.map f).hom inj
  let D := schemeLineMorphismZeroIdeal j hA hJ
  let T := schemeLineMorphismDivisorComplex j hA hJ D rfl
  have hT : T.ShortExact := by
    apply ShortComplex.shortExact_of_iso (schemeLineMorphismDivisorComplexIso j hA hJ D rfl)
    exact { exact := ShortComplex.exact_cokernel j
            mono_f := inferInstanceAs (Mono j)
            epi_g := inferInstanceAs (Epi (cokernel.π j)) }
  let a := (F.map T.f).hom
  let d := (F.map T.g).hom
  have : Module.Finite R (F.obj T.X₁) := hAf
  have : Module.Finite R (F.obj T.X₃) := finite_line_on_finite_chart (D.subschemeι ≫ π)
    ((Scheme.Modules.pullback D.subschemeι).obj J) (schemePullback_lineCharts _ _ hJ) V
  have : H.PreservesZeroMorphisms := inferInstanceAs (SheafOfModules.evaluation X.ringCatSheaf (op (π ⁻¹ᵁ V.1))).PreservesZeroMorphisms
  have : PreservesLimit (parallelPair T.g 0) H := inferInstanceAs (PreservesLimit _ (SheafOfModules.evaluation X.ringCatSheaf (op (π ⁻¹ᵁ V.1))))
  have h := (ShortComplex.moduleCat_exact_iff _).mp (hT.exact.map_of_mono_of_preservesKernel H hT.mono_f inferInstance)
  have h' : Function.Exact a d.rangeRestrict := by
    intro x
    constructor
    · intro hx
      exact h x (congrArg Subtype.val hx)
    · rintro ⟨y,rfl⟩
      apply Subtype.ext
      exact congrArg (fun l : H.obj T.X₁ ⟶ H.obj T.X₃ => l y) ((T.map H).zero)
  have hfin : Module.Finite R (F.obj T.X₂) := Module.Finite.of_exact h' d.surjective_rangeRestrict
  exact ⟨V,hV,hfin⟩

/-- The direct image of every line on the locally factorial marked family is
finitely presented, including the high twist used in the principal-parts model. -/
theorem markedFamily_lineDirectImage_isFinitePresentation {X B : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (π : X ⟶ B) [IsProper π] [GeometricallyIntegral π] (p : B ⟶ X) (hp : p ≫ π = 𝟙 B)
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (J : X.Modules) (hJ : schemeLineCharts J)
    (dimC : ∀ b : B, topologicalKrullDim (schemeGeometricFibreAt π b) ≤ 1) :
    ((Scheme.Modules.pushforward π).obj J).IsFinitePresentation := by
  classical
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  have : IsClosedImmersion p := IsClosedImmersion.of_comp p π
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let P := (Scheme.Modules.pushforward π).obj J
  choose V hb hfin using fun b => markedFamily_exists_finite_lineSections π p hp factorial J hJ b (dimC b)
  have cov : IsOpenCover (fun b => (V b).1) := top_unique fun b _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨b,hb b⟩
  let cover := Scheme.AffineOpenCover.ofIsOpenCover (fun b => (V b).1) cov (fun b => (V b).2)
  apply sheaf_isFinitePresentation_of_affineCover P cover
  intro b
  let R := Γ(B,(V b).1)
  let K := ModuleCat.of R Γ(P,(V b).1)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian (V b)
  have : Module.Finite R K := hfin b
  have : Module.FinitePresentation R K := Module.finitePresentation_of_finite _ _
  obtain ⟨Q,hQ⟩ := tilde_exists_finitePresentation K
  let := hQ
  let e := bundlePushforward_chartIso J (schemeLineCharts_finiteFrame J hJ) π (V b)
  exact ⟨Q.ofIsIso e.inv,inferInstance⟩

end Normalizer
