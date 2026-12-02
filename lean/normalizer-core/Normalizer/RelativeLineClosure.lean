import Normalizer.GenericSubspaceClosure
import Normalizer.RelativeLineSaturation
import Normalizer.StalkLineSpreading
import Normalizer.FiniteBundlePresentation
import Normalizer.SimultaneousGoodFibre

/-! Local generators of the saturated closure of a generic line on the total space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [IsIntegral X] {E : X.Modules}
local notation "η" => genericPoint X
local notation "K" => X.functionField
variable {ι : Type u} [Fintype ι] {n : ℕ} (j : ι ≃ Fin n)
variable {U : X.Opens} (e : (schemeTrivialBundle X ι).over U ≅ E.over U)

include j e

omit [IsIntegral X] in
private theorem clear_stalk_coordinates (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (v : E.presheaf.stalk x) :
    ∃ (a : Γ(E,U)) (r : Γ(X,U)), IsUnit (X.presheaf.germ U x hx r) ∧
      E.presheaf.germ U x hx a = X.presheaf.germ U x hx r • v := by
  let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x,hx⟩ : U)
  have : IsLocalization P (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x,hx⟩
  let bx := schemeLocalFrameStalkBasis j e x hx
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples_of_finite P (bx.equivFun v)
  choose c hc using hr
  let b := bundleLocalFrameBasis j e U le_rfl
  refine ⟨b.equivFun.symm c, r.val, IsLocalization.map_units (X.presheaf.stalk x) r, ?_⟩
  apply bx.equivFun.injective
  funext i
  rw [map_smul]
  change bx.repr (E.presheaf.germ U x hx (b.equivFun.symm c)) i =
    X.presheaf.germ U x hx r.val * bx.repr v i
  rw [schemeLocalFrameStalkBasis_repr_germ j e x hx U le_rfl]
  change X.presheaf.germ U x hx (b.equivFun (b.equivFun.symm c) i) = _
  rw [b.equivFun.apply_symm_apply]
  exact hc i

/-- A finite family of sections of the closure on a Noetherian affine bundle chart
generates its actual stalk at every point of that chart. -/
theorem schemeGenericSubspaceClosure_affine_generators (hU : IsAffineOpen U)
    [IsNoetherianRing Γ(X,U)] (W : Submodule K (E.presheaf.stalk η)) :
    let N : X.Modules := (schemeGenericSubspaceClosure E W).toSheafOfModules
    ∃ (m : ℕ) (s : Fin m → Γ(N,U)), ∀ (y : X) (hy : y ∈ U),
      Submodule.span (X.presheaf.stalk y) (Set.range (fun i => N.presheaf.germ U y hy (s i))) = ⊤ := by
  classical
  let S := schemeGenericSubspaceClosure E W
  let N : X.Modules := S.toSheafOfModules
  let b := bundleLocalFrameBasis j e U le_rfl
  have : Module.Finite Γ(X,U) Γ(E,U) := Module.Finite.of_basis b
  let P : Submodule Γ(X,U) Γ(E,U) := S.obj (op U)
  have : Module.Finite Γ(X,U) Γ(N,U) := inferInstanceAs (Module.Finite Γ(X,U) P)
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R := Γ(X,U)) (M := Γ(N,U))
  refine ⟨m,s, fun y hy => top_unique fun z _ => ?_⟩
  let i := schemeModuleStalkMap S.ι y
  obtain ⟨a,r,hr,eq⟩ := clear_stalk_coordinates j e hU y hy (i z)
  have ha : a ∈ S.obj (op U) := by
    intro hη
    rw [← schemeStalkToGeneric_germ E y hy a, eq, schemeStalkToGeneric_smul]
    exact W.smul_mem _ ((schemeGenericSubspaceClosure_stalk E W y (i z)).mp ⟨z,rfl⟩)
  let a' : Γ(N,U) := ⟨a,ha⟩
  let T := Submodule.span (X.presheaf.stalk y) (Set.range (fun i => N.presheaf.germ U y hy (s i)))
  have mem (b' : Γ(N,U)) : N.presheaf.germ U y hy b' ∈ T := by
    have h : b' ∈ Submodule.span Γ(X,U) (Set.range s) := hs ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem _ hs => obtain ⟨i,rfl⟩ := hs; exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | smul r z _ hz => rw [schemeModule_germ_smul]; exact T.smul_mem _ hz
  have eq' : N.presheaf.germ U y hy a' = X.presheaf.germ U y hy r • z := by
    apply schemeSubmoduleStalk_injective E S y
    rw [schemeModuleStalkMap_germ, map_smul]
    exact eq
  have hz := mem a'
  rw [eq'] at hz
  exact (T.smul_mem_iff_of_isUnit hr).mp hz

/-- On a factorial local ring the actual stalk of the saturated closure of a
nonzero generic line is cyclic, with a nonzero generator. -/
theorem schemeGenericLineClosure_stalk_generator (x : X) (hx : x ∈ U)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] (v : E.presheaf.stalk η) (hv : v ≠ 0) :
    let N : X.Modules := (schemeGenericSubspaceClosure E (Submodule.span K {v})).toSheafOfModules
    ∃ w : N.presheaf.stalk x, w ≠ 0 ∧ Function.Surjective (fun r : X.presheaf.stalk x => r • w) := by
  classical
  let R := X.presheaf.stalk x
  let W := Submodule.span K {v}
  let S := schemeGenericSubspaceClosure E W
  let i := schemeModuleStalkMap S.ι x
  let bx := (schemeLocalFrameStalkBasis j e x hx).equivFun
  let bg := (schemeLocalFrameStalkBasis j e η ((genericPoint_specializes x).mem_open U.isOpen hx)).equivFun
  have hgv : bg v ≠ 0 := fun h => hv (bg.map_eq_zero_iff.mp h)
  obtain ⟨w, hw, _, h⟩ := factorial_fractionLine_exists_generator R K (bg v) hgv
  let z := bx.symm w
  have test (m : E.presheaf.stalk x) : m ∈ i.range ↔ ∃ r : R, m = r • z := by
    rw [show i = schemeModuleStalkMap S.ι x from rfl, schemeGenericSubspaceClosure_stalk,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨r,hr⟩ := (h (bx m)).mp ⟨a,fun l => (schemeStalkToGeneric_coord j e x hx m l).symm.trans (by
        change bg (schemeStalkToGeneric E x m) l = _
        rw [← ha, map_smul]; rfl)⟩
      exact ⟨r,bx.injective (by rw [map_smul, bx.apply_symm_apply]; exact hr)⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨a,ha⟩ := (h (bx (r • z))).mpr ⟨r, by rw [map_smul, bx.apply_symm_apply]⟩
      refine ⟨a, bg.injective (funext fun l => ?_)⟩
      rw [map_smul]
      exact (ha l).symm.trans (schemeStalkToGeneric_coord j e x hx (r • z) l).symm
  have hz : z ∈ i.range := (test z).mpr ⟨1,(one_smul R z).symm⟩
  obtain ⟨g,hg⟩ := hz
  refine ⟨g, fun hzero => hw ?_, fun t => ?_⟩
  · have z0 : z = 0 := hg.symm.trans (hzero ▸ i.map_zero)
    exact bx.symm.injective (z0.trans bx.symm.map_zero.symm)
  · obtain ⟨r,hr⟩ := (test (i t)).mp ⟨t,rfl⟩
    refine ⟨r,schemeSubmoduleStalk_injective E S x ?_⟩
    change i (r • g) = i t
    rw [map_smul, hg, hr]

omit j e in
/-- On a locally factorial, locally Noetherian integral total space, every nonzero
line in a vector bundle's generic fibre has a canonical saturated invertible
subsheaf on the full space. A local generator may vanish in the ambient residue fibre. -/
theorem schemeGenericLineClosure_lineCharts [IsLocallyNoetherian X]
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (v : E.presheaf.stalk η) (hv : v ≠ 0) :
    schemeLineCharts (schemeGenericSubspaceClosure E (Submodule.span K {v})).toSheafOfModules := by
  classical
  intro x
  let j := Fintype.equivFin ι
  let W := Submodule.span K {v}
  let S := schemeGenericSubspaceClosure E W
  let N : X.Modules := S.toSheafOfModules
  obtain ⟨V,hxV,⟨eV⟩⟩ := charts x
  let := factorial x
  obtain ⟨g,hg,gen⟩ := schemeGenericLineClosure_stalk_generator j eV x hxV v hv
  obtain ⟨O',hxO,b,hb⟩ := N.presheaf.exists_germ_eq g
  obtain ⟨A,hA,hxA,hAV⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (show x ∈ V ⊓ O' from ⟨hxV,hxO⟩)
  let f := homOfLE (hAV.trans inf_le_right)
  let bA := N.presheaf.map f.op b
  have hbx : N.presheaf.germ A x hxA bA = g := (N.presheaf.germ_res_apply f x hxA b).trans hb
  let eA := ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE (hAV.trans inf_le_left))).app
    (schemeTrivialBundle X ι)).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE (hAV.trans inf_le_left))).mapIso eV ≪≫
    (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE (hAV.trans inf_le_left))).app E
  have : IsNoetherianRing Γ(X,A) := IsLocallyNoetherian.component_noetherian ⟨A,hA⟩
  obtain ⟨m,s,hs⟩ := schemeGenericSubspaceClosure_affine_generators j eA hA W
  let c : Γ(E,A) := S.ι.val.app (op A) bA
  have hc (y : X) (hy : y ∈ A) : E.presheaf.germ A y hy c ≠ 0 := by
    intro zero
    have hη : E.presheaf.germ A η ((genericPoint_specializes x).mem_open A.isOpen hxA) c = 0 := by
      rw [← schemeStalkToGeneric_germ E y hy c, zero, map_zero]
    have hzero : E.presheaf.germ A x hxA c = 0 :=
      (schemeStalkToGeneric_injective_of_frame j eA x hxA) (by
        rw [schemeStalkToGeneric_germ, map_zero]; exact hη)
    apply hg
    apply schemeSubmoduleStalk_injective E S x
    rw [map_zero, ← hbx, schemeModuleStalkMap_germ]
    exact hzero
  have inj (y : X) (hy : y ∈ A) :
      Function.Injective (fun r : X.presheaf.stalk y => r • N.presheaf.germ A y hy bA) := by
    have basis := schemeLocalFrameStalkBasis j eA y hy
    let := Module.Free.of_basis basis
    let i := schemeModuleStalkMap S.ι y
    intro r t h
    have h' := congrArg i h
    have hi : i (N.presheaf.germ A y hy bA) = E.presheaf.germ A y hy c :=
      schemeModuleStalkMap_germ S.ι y A hy bA
    simp only [map_smul, hi] at h'
    exact (smul_left_injective _ (hc y hy)) h'
  obtain ⟨T,hxT,_,chart⟩ := schemeLineChart_of_finiteStalkGenerators N bA s x hxA hs inj
    (by simpa only [hbx] using gen)
  exact ⟨T,hxT,chart⟩

omit j e in
/-- The invertible closure is intrinsic to the generic subspace and independent
of a choice of a nonzero vector spanning it. -/
theorem schemeGenericLineClosure_lineCharts_of_finrank_one [IsLocallyNoetherian X]
    (factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ E.over U))
    (W : Submodule K (E.presheaf.stalk η)) (hW : Module.finrank K W = 1) :
    schemeLineCharts (schemeGenericSubspaceClosure E W).toSheafOfModules := by
  obtain ⟨w,hw,gen⟩ := finrank_eq_one_iff'.mp hW
  have he : Submodule.span K {w.val} = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr w.property)
    · intro y hy
      obtain ⟨a,ha⟩ := gen ⟨y,hy⟩
      exact Submodule.mem_span_singleton.mpr ⟨a,congrArg Subtype.val ha⟩
  rw [← he]
  exact schemeGenericLineClosure_lineCharts factorial charts w.val (fun h => hw (Subtype.ext h))

end Normalizer
