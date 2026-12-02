import Normalizer.SquareEndpointSectionImage
import Normalizer.SquareEndpointHN
import Normalizer.CommonLineFibreDegree
import Normalizer.MatrixKernelOfSheafPresentation
import Normalizer.AffineLineFibreLocalization

/-! Vanishing on the high-slope factors in the ordinary Harder–Narasimhan
truncation. A nonzero map to a line has a quotient line as its sheaf image;
the difference of line degrees is the length of its zero scheme.
This gives the Hom vanishing in the Serre-duality proof of Landesman–Litt,
*Geometric local systems on very general curves and isomonodromy*, Lemma 6.3.5. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
universe u

private theorem affine_kernel_finitePresentation {R : CommRingCat.{u}} [IsNoetherianRing R]
    {E H : (Spec R).Modules} (f : E ⟶ H)
    (PE : E.Presentation) [PE.IsFinite] (PH : H.Presentation) [PH.IsFinite] :
    ∃ P : (kernel f).Presentation, P.IsFinite := by
  let T := tilde.functor R
  let ME := (moduleSpecΓFunctor (R := R)).obj E
  let MH := (moduleSpecΓFunctor (R := R)).obj H
  let : Module.FinitePresentation R ME := affinePresentation_sections_finitePresentation E PE
  let : E.IsQuasicoherent := PE.isQuasicoherent
  let : H.IsQuasicoherent := PH.isQuasicoherent
  let eE : tilde ME ≅ E := asIso E.fromTildeΓ
  let eH : tilde MH ≅ H := asIso H.fromTildeΓ
  let g : ME ⟶ MH := T.preimage (eE.hom ≫ f ≫ eH.inv)
  let := Module.finitePresentation_of_finite R g.hom.ker
  let : Module.FinitePresentation R ↑(kernel g) :=
    Module.FinitePresentation.of_equiv (ModuleCat.kernelIsoKer g).symm.toLinearEquiv
  have : T.PreservesHomology := tilde_preservesHomology
  have : PreservesFiniteLimits T := T.preservesFiniteLimits_of_preservesHomology
  let e : tilde (kernel g) ≅ kernel f := PreservesKernel.iso T g ≪≫ kernel.mapIso _ _ eE eH (by simp [g])
  obtain ⟨P, hP⟩ := tilde_exists_finitePresentation (kernel g)
  let := hP
  exact ⟨P.ofIsIso e.hom, inferInstance⟩

/-- Kernels of maps between finitely presented module sheaves on a locally
Noetherian scheme are finitely presented. -/
theorem schemeSquareEndpoint_kernel_finitePresentation {X : Scheme.{u}} [IsLocallyNoetherian X]
    {G L : X.Modules} (f : G ⟶ L) [G.IsFinitePresentation] [L.IsFinitePresentation] :
    (kernel f).IsFinitePresentation := by
  obtain ⟨𝒰, h⟩ := exists_common_affineOpenCover_finitePresentation G L
  apply sheaf_isFinitePresentation_of_affineCover (kernel f) 𝒰
  intro i
  obtain ⟨⟨PE, hPE⟩, ⟨PL, hPL⟩⟩ := h i
  let := hPE
  let := hPL
  let F := Scheme.Modules.restrictFunctor (𝒰.f i)
  have := schemeModuleRestriction_preservesFiniteLimits (𝒰.f i)
  have noeth := (isLocallyNoetherian_iff_openCover 𝒰.openCover).mp inferInstance i
  have := isLocallyNoetherian_Spec.mp noeth
  obtain ⟨P, hP⟩ := affine_kernel_finitePresentation (F.map f) PE PL
  let := hP
  exact ⟨P.ofIsIso (PreservesKernel.iso F f).inv, inferInstance⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
local notation "η" => genericPoint X
local notation "rk" => schemeGenericBundleRank (X := X)
local notation "deg" => schemeCurveBundleDegree p

variable [Smooth p] [IsProper p]

include p

/-- The actual image of a nonzero morphism to a line is a quotient line
on a smooth proper integral curve. Its inclusion into the target can
vanish on fibres. -/
theorem schemeSquareEndpoint_coimage_line (dimX : topologicalKrullDim X ≤ 1)
    {G L : X.Modules} [G.IsFinitePresentation] (f : G ⟶ L) (line : schemeLineCharts L)
    (nonzero : f ≠ 0) : schemeLineCharts (cokernel (kernel.ι f)) := by
  classical
  have := properScheme_isNoetherian_overField p
  have := schemeLineCharts_isFinitePresentation L line
  have := schemeSquareEndpoint_kernel_finitePresentation f
  have := sheaf_cokernel_isFinitePresentation (kernel.ι f)
  let Q := cokernel (kernel.ι f)
  let inc := kernel.ι f
  have ex : (ShortComplex.cokernelSequence inc).ShortExact :=
    { exact := ShortComplex.exact_cokernel inc
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := inferInstanceAs (Epi (cokernel.π inc)) }
  have finite := sheaf_stalk_finite_of_finitePresentation G η
  have add := schemeGenericBundleRank_shortExact _ ex finite
  change rk (kernel f) + rk Q = rk G at add
  have cut := schemeEndpointKernel_rank f line nonzero
  have rank : rk Q = 1 := by omega
  have order : Order.krullDim X ≤ 1 := by
    rwa [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  intro x
  obtain ⟨V, hxV, ⟨eL⟩⟩ := line x
  let lineStalk := (schemeLocalStalkEquiv eL.symm x hxV).trans (schemeUnitStalkEquiv x)
  have : Module.IsTorsionFree (X.presheaf.stalk x) (L.presheaf.stalk x) :=
    lineStalk.injective.moduleIsTorsionFree _ lineStalk.map_smul
  have : Mono (kernelCokernelToTarget f) := kernelCokernelToTarget_mono f
  let emb := schemeModuleStalkMap (kernelCokernelToTarget f) x
  have : Module.IsTorsionFree (X.presheaf.stalk x) (Q.presheaf.stalk x) :=
    (schemeModuleStalkMap_injective (kernelCokernelToTarget f) x).moduleIsTorsionFree _ emb.map_smul
  have := smoothScheme_stalk_isRegularLocalRing k p x
  have := principalIdealRing_of_regularLocal_dim_le_one _ ((scheme_stalk_ringKrullDim_le x).trans order)
  have := sheaf_stalk_finite_of_finitePresentation Q x
  have : Module.Free (X.presheaf.stalk x) (Q.presheaf.stalk x) := Module.free_of_finite_type_torsion_free'
  obtain ⟨Y, j, hj, hx, I, hI, ⟨frame⟩⟩ := sheafStalk_exists_finiteFree_neighborhood Q x
  let := hj
  let := hI
  let := Fintype.ofFinite I
  let U := j.opensRange
  let e : (schemeTrivialBundle X I).over U ≅ Q.over U :=
    schemeTrivialBundleOverIsoFree U ≪≫ (openImmersionOverFreeIso Q j I frame).symm
  have hη := (genericPoint_specializes x).mem_open U.isOpen hx
  have n := Module.finrank_eq_card_basis (schemeLocalFrameStalkBasis (Fintype.equivFin I) e η hη)
  rw [Fintype.card_fin] at n
  change rk Q = Fintype.card I at n
  let := (Fintype.card_eq_one_iff_nonempty_unique.mp (n.symm.trans rank)).some
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let triv : schemeTrivialBundle X I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  exact ⟨U, hx, ⟨(SheafOfModules.overFunctor X.ringCatSheaf U).mapIso triv.symm ≪≫ e⟩⟩

variable [IsAlgClosed k]

/-- A semistable sheaf of slope strictly greater than that of a line has
no morphism to it. Only the rank-one case of quotient semistability is needed. -/
theorem schemeSquareEndpoint_highSlope_hom_zero (dimX : topologicalKrullDim X ≤ 1)
    {G L : X.Modules} [G.IsFinitePresentation] (line : schemeLineCharts L)
    (slope : deg L * (rk G : ℤ) < deg G)
    (semistable : ∀ (Q : X.Modules) (q : G ⟶ Q), Epi q → schemeLineCharts Q →
      deg G ≤ deg Q * (rk G : ℤ)) (f : G ⟶ L) : f = 0 := by
  by_contra nonzero
  let Q := cokernel (kernel.ι f)
  let q := cokernel.π (kernel.ι f)
  let j := kernelCokernelToTarget f
  have charts := schemeSquareEndpoint_coimage_line p dimX f line nonzero
  have nonzero' : j ≠ 0 := fun hj => nonzero (by rw [← kernelCokernelToTarget_projection f]; change q ≫ j = 0; simp [hj])
  have := properScheme_isNoetherian_overField p
  have length := properSmoothCurve_lineMorphism_degree_sub_eq_zero_length p dimX j charts line nonzero'
  have le : deg Q ≤ deg L := by
    rw [schemeCurveBundleDegree_eq_lineDegree p Q charts, schemeCurveBundleDegree_eq_lineDegree p L line]
    linarith only [length, (Int.natCast_nonneg (schemeFieldFibreLength
      ((schemeLineMorphismZeroIdeal j charts line).subschemeι ≫ p)))]
  exact slope.not_ge ((semistable Q q inferInstance charts).trans (mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _)))

/-- Serre duality for a given sheaf turns the high-slope Hom vanishing into
vanishing of its actual first cohomology. The duality input is independent
of the slopes and of the dimensions of both spaces. -/
theorem schemeSquareEndpoint_highSlope_h1_vanish (dimX : topologicalKrullDim X ≤ 1)
    {G K : X.Modules} [G.IsFinitePresentation] (line : schemeLineCharts K)
    (slope : deg K * (rk G : ℤ) < deg G)
    (semistable : ∀ (Q : X.Modules) (q : G ⟶ Q), Epi q → schemeLineCharts Q →
      deg G ≤ deg Q * (rk G : ℤ))
    (duality : letI := schemeModuleCohomologyModule p G 1
      (G ⟶ K) ≃ Module.Dual k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj G) 1)) :
    Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj G) 1) := by
  let := schemeModuleCohomologyModule p G 1
  have : Module.Free k (Sheaf.H ((schemeModulesToAbelianSheaves X).obj G) 1) := Module.Free.of_divisionRing ..
  have zero := schemeSquareEndpoint_highSlope_hom_zero p dimX line slope semistable
  have : Subsingleton (G ⟶ K) := ⟨fun f g => (zero f).trans (zero g).symm⟩
  have := duality.surjective.subsingleton
  apply subsingleton_of_forall_eq 0
  intro v
  exact (Module.forall_dual_apply_eq_zero_iff k v).mp fun a =>
    (congrArg (fun t : Module.Dual k _ => t v) (Subsingleton.elim a 0))

end Normalizer
