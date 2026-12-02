import Normalizer.SquareEndpointCanonicalStep
import Normalizer.SquareEndpointSlopeTruncation

/-! The strict section estimate by successive maps into the canonical line.
A line subsheaf has at most g sections, with equality only for the entire
canonical sheaf. No Clifford inequality for vector bundles is needed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
universe u
attribute [local instance] schemeModulesToAbelianSheaves_additive
variable {X : Scheme.{u}} [IsIntegral X] (F : X.Modules)
  {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
local notation "η" => genericPoint X
local notation "Space" => Submodule X.functionField (F.presheaf.stalk η)
private abbrev saturation (W : Space) : X.Modules := (schemeGenericSubspaceClosure F W).toSheafOfModules
local notation "sat" => saturation F
local notation "inc" => schemeEndpointSaturationInclusion F
local notation "incl" W => SheafOfModules.Submodule.ι (schemeGenericSubspaceClosure F W)
local notation "rk" => schemeGenericBundleRank (X := X)
local notation "deg" => schemeCurveBundleDegree p
local notation "h₀" => squareEndpointH0 p
local notation "H₁" M => Sheaf.H (Functor.obj (schemeModulesToAbelianSheaves X) M) 1

omit [IsIntegral X] in
private theorem monoExact {A B : X.Modules} (i : A ⟶ B) [Mono i] :
    (ShortComplex.cokernelSequence i).ShortExact :=
  { exact := ShortComplex.exact_cokernel i
    mono_f := inferInstanceAs (Mono i)
    epi_g := inferInstanceAs (Epi (cokernel.π i)) }

omit [IsIntegral X] in
private theorem h0Iso {A B : X.Modules} (e : A ≅ B) : h₀ A = h₀ B := by
  let := schemeGlobalSectionsModuleOfMorphism p A
  let := schemeGlobalSectionsModuleOfMorphism p B
  exact (schemeGlobalSectionsIso p e).finrank_eq

variable [Module.Finite X.functionField (F.presheaf.stalk (genericPoint X))]

/-- Successively taking the kernel of a nonzero map to the canonical sheaf
gives an acyclic subbundle. Equality in the section bound for the quotient
determines its degree. -/
theorem schemeEndpoint_canonical_cut [IsAlgClosed k] [IsProper p] [Smooth p]
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ F.over U))
    (dimX : topologicalKrullDim X ≤ 1) (ω : X.Modules) (line : schemeLineCharts ω)
    (generated : schemeEndpointGeneratedBySections ω) (g : ℕ) (sections : h₀ ω = g)
    (degree : deg ω = 2*(g : ℤ)-2)
    (duality : ∀ W : Space, letI := schemeModuleCohomologyModule p (sat W) 1
      ((sat W) ⟶ ω) ≃ Module.Dual k (H₁ (sat W))) (V : Space) :
    ∃ (W : Space) (wv : W ≤ V), Subsingleton (H₁ (sat W)) ∧
      h₀ (cokernel (inc wv)) ≤ g*rk (cokernel (inc wv)) ∧
      (h₀ (cokernel (inc wv)) = g*rk (cokernel (inc wv)) →
        deg (cokernel (inc wv)) = (2*(g : ℤ)-2)*rk (cokernel (inc wv))) := by
  classical
  have finiteSat (W : Space) := properSmoothCurve_genericSubspaceClosure_finiteCohomology F W charts p dimX
  have finiteQuot {U W : Space} (le : U ≤ W) : schemeFiniteCurveCohomology p (cokernel (inc le)) :=
    schemeFiniteCurveCohomology_quotient_of_shortExact p _ (monoExact (inc le)) (finiteSat U) (finiteSat W)
  generalize size : Module.finrank X.functionField V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases van : Subsingleton (H₁ (sat V))
    · refine ⟨V,le_rfl,van,?_⟩
      have self : inc (le_refl V) = 𝟙 _ := by ext T x; rfl
      have zero : IsZero (cokernel (inc (le_refl V))) := by rw [self]; exact isZero_cokernel_of_epi _
      let B := cokernel (inc (le_refl V))
      have hB : h₀ B = 0 := by
        let := schemeGlobalSectionsModuleOfMorphism p B
        let := schemeModuleCohomologyModule p B 0
        have := Sheaf.subsingleton_H_of_isZero ((schemeModulesToAbelianSheaves X).map_isZero zero) 0
        exact (schemeModuleCohomologyEquiv₀ p B).finrank_eq.symm.trans (Module.finrank_eq_zero_of_subsingleton ..)
      obtain ⟨r,d,_⟩ := schemeEndpoint_interval_quotient p F (le_refl V) (finiteSat V) (finiteSat V)
      simp only [Nat.sub_self] at r
      simp only [sub_self] at d
      change h₀ B ≤ g*rk B ∧ (h₀ B = g*rk B → deg B = (2*(g:ℤ)-2)*rk B)
      simp [hB,show rk B = 0 from r,show deg B = 0 from d]
    · obtain ⟨U,uv,L,r,h,ex,_,drop,upper,sharp⟩ :=
        schemeEndpoint_canonical_step F p charts dimX V ω line generated (duality V) (not_subsingleton_iff_nontrivial.mp van)
      obtain ⟨W,wu,acyclic,bound,eqDegree⟩ :=
        ih _ (size ▸ Submodule.finrank_lt_finrank_of_lt uv) U rfl
      let B := cokernel (inc wu)
      let C := cokernel (inc (wu.trans uv.le))
      let T := cokernel (inc uv.le)
      let e : T ≅ L := (cokernelIsCokernel (inc uv.le)).coconePointUniqueUpToIso ex.gIsCokernel
      have hT : h₀ T ≤ g := (h0Iso p e).trans_le (upper.trans_eq sections)
      have dT (h : h₀ T = g) : deg T = 2*(g:ℤ)-2 := (schemeCurveBundleDegree_iso p e).trans
        ((sharp ((h0Iso p e).symm.trans (h.trans sections.symm))).trans degree)
      obtain ⟨S,es,e₁,e₂,e₃⟩ := schemeEndpoint_three_quotients F wu uv.le
      have add := schemeSquareEndpoint_h0_le_add p S es (e₁ ▸ finiteQuot wu)
        (e₂ ▸ finiteQuot (wu.trans uv.le)) (e₃ ▸ finiteQuot uv.le)
      rw [e₁,e₂,e₃] at add
      change h₀ C ≤ h₀ B + h₀ T at add
      obtain ⟨rb,db,_⟩ := schemeEndpoint_interval_quotient p F wu (finiteSat W) (finiteSat U)
      obtain ⟨rc,dc,_⟩ := schemeEndpoint_interval_quotient p F (wu.trans uv.le) (finiteSat W) (finiteSat V)
      obtain ⟨_,dt,_⟩ := schemeEndpoint_interval_quotient p F uv.le (finiteSat U) (finiteSat V)
      rw [schemeEndpoint_saturation_rank, schemeEndpoint_saturation_rank] at drop
      have mono := Submodule.finrank_mono wu
      change rk B = _ at rb
      change rk C = _ at rc
      change deg B = _ at db
      change deg C = _ at dc
      change deg T = _ at dt
      have ranks : rk C = rk B + 1 := by omega
      have degrees : deg C = deg B + deg T := by omega
      change h₀ B ≤ g*rk B at bound
      refine ⟨W,wu.trans uv.le,acyclic,?_,?_⟩
      · change h₀ C ≤ g*rk C
        rw [ranks,Nat.mul_add,Nat.mul_one]
        omega
      · change h₀ C = g*rk C → deg C = (2*(g:ℤ)-2)*rk C
        rw [ranks,Nat.mul_add,Nat.mul_one,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
        intro eqn
        rw [degrees,eqDegree (by change h₀ B = g*rk B; omega),dT (by omega)]

/-- Equality in the two section counts forces all ranks and both numerical
bounds to be sharp. -/
theorem squareEndpoint_canonical_counts {g d a h m b s q u D : ℤ}
    (genus : 2 ≤ g) (proper : a < d) (nonneg : 0 ≤ h)
    (ambient : m+h=d) (sub : b+h=a) (deficit : q=u+s)
    (rr : D+(1-g)*m ≤ q) (lower : (2*g-2)*m ≤ D) (upper : u ≤ g*b)
    (endpoint : d+s ≤ g) :
    h=0 ∧ a+1=d ∧ d+s=g ∧ u=g*b ∧ D=(2*g-2)*m := by
  have bound : g*(d-a) ≤ d-h+s := by
    rw [← ambient,← sub]
    nlinarith only [rr,lower,upper,deficit]
  have corank : d-a=1 := by
    by_contra ne
    have two : 2 ≤ d-a := by omega
    have twice := mul_le_mul_of_nonneg_left two (show 0 ≤ g by omega)
    omega
  rw [corank,mul_one] at bound
  have zero : h=0 := by omega
  have eqn : d+s=g := by omega
  refine ⟨zero,by omega,eqn,?_⟩
  subst h
  simp only [add_zero] at ambient sub
  subst d
  subst a
  have mb : m=b+1 := by omega
  subst m
  subst g
  constructor <;> nlinarith only [rr,lower,deficit,upper]

set_option maxHeartbeats 1400000 in
/-- Under the weak quotient bound, endpoint equality exhibits the actual
saturated kernel-section image as a corank-one subbundle of the same slope
as the ambient bundle. -/
theorem schemeEndpoint_canonical_equality (g : ℕ) (hg : 2 ≤ g)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    {L : X.Modules} (f : F ⟶ L) (line : schemeLineCharts L) (ne : f ≠ 0)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ F.over U))
    (finiteF : schemeFiniteCurveCohomology p F)
    (finiteSat : ∀ W : Space, schemeFiniteCurveCohomology p (sat W))
    (quot : ∀ W : Space, let Q := cokernel (incl W)
      (2*(g : ℤ)-2)*rk Q ≤ deg Q)
    (cut : ∀ V : Space, ∃ (W : Space) (wv : W ≤ V), Subsingleton (H₁ (sat W)) ∧
      h₀ (cokernel (inc wv)) ≤ g*rk (cokernel (inc wv)) ∧
      (h₀ (cokernel (inc wv)) = g*rk (cokernel (inc wv)) →
        deg (cokernel (inc wv)) = (2*(g : ℤ)-2)*rk (cokernel (inc wv))))
    (endpoint : rk F + squareEndpointSectionRank p f ≤ g) :
    let A := sat (schemeEndpointKernelSpan f)
    rk A + 1 = rk F ∧ rk F + squareEndpointSectionRank p f = g ∧
      deg F = (2*(g:ℤ)-2)*rk F ∧ deg A = (2*(g:ℤ)-2)*rk A := by
  let V := schemeEndpointKernelSpan f
  let A := sat V
  let j : A ⟶ F := incl V
  have : Mono j := inferInstanceAs (Mono (schemeGenericSubspaceClosure F V).ι)
  have rF : Module.Finite X.functionField (F.presheaf.stalk η) := inferInstance
  have rA : Module.Finite X.functionField (A.presheaf.stalk η) :=
    Module.Finite.of_injective _ (schemeModuleStalkMap_injective j η)
  let := schemeGlobalSectionsModuleOfMorphism p F
  let := schemeModuleCohomologyModule p F 0
  let := finiteF.1
  have finsec : Module.Finite k Γ(F,⊤) := Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p F)
  have deficit : h₀ A + squareEndpointSectionRank p f = h₀ F :=
    schemeEndpointEvaluationImage_deficit f p line finsec
  have proper : rk A + 1 ≤ rk F := (schemeEndpointEvaluationImage_corank f line ne).2
  obtain ⟨W,wv,van,upper,sharp⟩ := cut V
  let N := sat W
  let i := inc wv
  let k' : N ⟶ F := incl W
  have : Mono i := inferInstanceAs (Mono (inc wv))
  have : Mono k' := inferInstanceAs (Mono (schemeGenericSubspaceClosure F W).ι)
  let B := cokernel i
  let Q := cokernel k'
  obtain ⟨pres,subR,ambR⟩ := schemeSquareEndpoint_truncation p i k' van (finiteSat V) finiteF rA rF
  have h0eq (M : X.Modules) : schemeCurveCohomologyDimension p M 0 = h₀ M := by
    let := schemeModuleCohomologyModule p M 0
    let := schemeGlobalSectionsModuleOfMorphism p M
    exact (schemeModuleCohomologyEquiv₀ p M).finrank_eq
  simp only [h0eq] at pres
  change h₀ Q + h₀ A = h₀ F + h₀ B at pres
  have rr := squareEndpoint_degree_le_sections p Q g genus
    (schemeFiniteCurveCohomology_quotient_of_shortExact p _ (monoExact k') (finiteSat W) finiteF)
  have lower : (2*(g:ℤ)-2)*rk Q ≤ deg Q := quot W
  change h₀ B ≤ g*rk B at upper
  obtain ⟨z,one,endpointEq,equal,degQ⟩ := squareEndpoint_canonical_counts
    (d := (rk F : ℤ)) (a := (rk A : ℤ)) (h := (rk N : ℤ))
    (u := (h₀ B : ℤ)) (q := (h₀ Q : ℤ)) (m := (rk Q : ℤ)) (b := (rk B : ℤ)) (s := (squareEndpointSectionRank p f : ℤ))
    (by exact_mod_cast hg) (by exact_mod_cast (show rk A < rk F by omega)) (Int.natCast_nonneg _)
    (by exact_mod_cast ((Nat.add_comm ..).trans ambR)) (by exact_mod_cast ((Nat.add_comm ..).trans subR))
    (by exact_mod_cast (show h₀ Q = h₀ B + squareEndpointSectionRank p f by omega))
    rr lower (by exact_mod_cast upper) (by exact_mod_cast endpoint)
  have zero : rk N = 0 := by exact_mod_cast z
  have corank : rk A + 1 = rk F := by exact_mod_cast one
  change rk N + rk Q = rk F at ambR
  change rk N + rk B = rk A at subR
  rw [zero,zero_add] at ambR subR
  have isZero := schemeSquareEndpoint_isZero_of_rank_zero k' charts
    (Module.Finite.of_injective _ (schemeModuleStalkMap_injective k' η)) zero
  obtain ⟨da,df⟩ := schemeSquareEndpoint_quotient_degrees_of_isZero p i k' isZero
  change deg B = deg A at da
  change deg Q = deg F at df
  change h₀ B = g*rk B → deg B = (2*(g:ℤ)-2)*rk B at sharp
  have degB : deg B = (2*(g:ℤ)-2)*rk B := sharp (by exact_mod_cast equal)
  rw [df,ambR] at degQ
  rw [da,subR] at degB
  exact ⟨corank,by exact_mod_cast endpointEq,degQ,degB⟩

set_option maxHeartbeats 900000 in
/-- A proper quotient of the canonical dual has degree strictly above the
weak bound under degree-zero parabolic stability. This excludes endpoint
equality for the prescribed nonzero map to a line. -/
theorem schemeEndpoint_canonical_strict (g : ℕ) (hg : 2 ≤ g)
    (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    {L : X.Modules} (f : F ⟶ L) (line : schemeLineCharts L) (ne : f ≠ 0)
    {ι : Type u} [Fintype ι] (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((schemeTrivialBundle X ι).over U ≅ F.over U))
    (finiteF : schemeFiniteCurveCohomology p F)
    (finiteSat : ∀ W : Space, schemeFiniteCurveCohomology p (sat W))
    (rank : 2 ≤ rk F)
    (quot : ∀ W : Space, let Q := cokernel (incl W)
      (2*(g : ℤ)-2)*rk Q ≤ deg Q ∧ (0 < rk Q → rk Q < rk F → (2*(g : ℤ)-2)*rk Q < deg Q))
    (cut : ∀ V : Space, ∃ (W : Space) (wv : W ≤ V), Subsingleton (H₁ (sat W)) ∧
      h₀ (cokernel (inc wv)) ≤ g*rk (cokernel (inc wv)) ∧
      (h₀ (cokernel (inc wv)) = g*rk (cokernel (inc wv)) →
        deg (cokernel (inc wv)) = (2*(g : ℤ)-2)*rk (cokernel (inc wv)))) :
    g < rk F + squareEndpointSectionRank p f := by
  let V := schemeEndpointKernelSpan f
  let A := sat V
  let j : A ⟶ F := incl V
  have : Mono j := inferInstanceAs (Mono (schemeGenericSubspaceClosure F V).ι)
  have rF : Module.Finite X.functionField (F.presheaf.stalk η) := inferInstance
  apply lt_of_not_ge
  intro endpoint
  obtain ⟨corank,_,degQ,degB⟩ := schemeEndpoint_canonical_equality F p g hg genus f line ne
    charts finiteF finiteSat (fun W => (quot W).1) cut endpoint
  change rk A + 1 = rk F at corank
  change deg A = _ at degB
  let S := ShortComplex.cokernelSequence j
  have ex : S.ShortExact := monoExact j
  have r : rk A + rk (cokernel j) = rk F :=
    schemeGenericBundleRank_shortExact S ex rF
  have d : deg F = deg A + deg (cokernel j) :=
    schemeCurveBundleDegree_shortExact p S ex (finiteSat V) finiteF rF
  have strict := (quot V).2 (by change 0 < rk (cokernel j); omega) (by change rk (cokernel j) < rk F; omega)
  change (2*(g:ℤ)-2)*rk (cokernel j) < deg (cokernel j) at strict
  rw [degQ,degB,← r,Nat.cast_add,mul_add] at d
  exact strict.ne (Int.add_left_cancel d)

end Normalizer
