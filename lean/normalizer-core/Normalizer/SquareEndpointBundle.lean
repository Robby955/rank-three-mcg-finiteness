import Normalizer.SquareEndpointHN
import Normalizer.SquareEndpointSectionImage

/-! Equality for the actual saturated evaluation image of a sheaf pairing.
The Clifford and slope bounds on the HN quotients are the geometric
inputs of Landesman--Litt, *Geometric local systems on very general curves
and isomonodromy*, §6.3. The ordinary stability implication is used only
after the weight excess has been shown to vanish. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    {F L : X.Modules} (f : F ⟶ L)
private abbrev evalImage : X.Modules := (schemeEndpointEvaluationImage f).toSheafOfModules
local notation "A" => evalImage f
private abbrev evalInclusion : evalImage f ⟶ F := (schemeEndpointEvaluationImage f).ι
local notation "j" => evalInclusion f
local notation "rk" => schemeGenericBundleRank (X := X)
local notation "deg" => schemeCurveBundleDegree p
local notation "h₀" => squareEndpointH0 p
local notation "K" => X.functionField
local notation "η" => genericPoint X

omit [IsIntegral X] in
private theorem h0_eq (M : X.Modules) : schemeCurveCohomologyDimension p M 0 = h₀ M := by
  let _ := schemeModuleCohomologyModule p M 0
  let _ := schemeGlobalSectionsModuleOfMorphism p M
  exact (schemeModuleCohomologyEquiv₀ p M).finrank_eq

/-- For a sheaf map to a line, the endpoint forces the saturated evaluation
subsheaf to have corank one and the same slope as the ambient sheaf. The
high HN subsheaf actually vanishes. Ranks, degrees, sections, cokernels and
the map on sections are computed on the same scheme. -/
theorem schemeSquareEndpoint_pairing_equality
    (g : ℕ) (hg : 2 ≤ g) (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (line : schemeLineCharts L) (ne : f ≠ 0) {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ F.over U))
    (rF : Module.Finite K (F.presheaf.stalk η)) (finiteF : schemeFiniteCurveCohomology p F)
    (finiteA : schemeFiniteCurveCohomology p A) {N : X.Modules} (i : N ⟶ A) [Mono i]
    (finiteN : schemeFiniteCurveCohomology p N)
    (van : Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj N) 1))
    (lower : (2*(g : ℤ)-2)*rk (cokernel (i ≫ j)) ≤ deg (cokernel (i ≫ j)))
    (upper : deg (cokernel i) ≤ (2*(g : ℤ)-2)*rk (cokernel i))
    (clifford : 2*(h₀ (cokernel i) : ℤ) ≤ deg (cokernel i) + 2*rk (cokernel i))
    (weights : (2*(g : ℤ)-2)*rk F ≤ deg F)
    (endpoint : rk F + squareEndpointSectionRank p f ≤ g) :
    IsZero N ∧ rk A + 1 = rk F ∧ rk F + squareEndpointSectionRank p f = g ∧
      deg F = (2*(g : ℤ)-2)*rk F ∧ deg A = (2*(g : ℤ)-2)*rk A := by
  let _ := schemeGlobalSectionsModuleOfMorphism p F
  let _ := schemeModuleCohomologyModule p F 0
  let _ := finiteF.1
  have finsec : Module.Finite k Γ(F,⊤) := Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p F)
  have : Mono j := inferInstanceAs (Mono (schemeEndpointEvaluationImage f).ι)
  have rA : Module.Finite K ((evalImage f).presheaf.stalk η) :=
    Module.Finite.of_injective _ (schemeModuleStalkMap_injective j η)
  have rN : Module.Finite K (N.presheaf.stalk η) :=
    Module.Finite.of_injective _ (schemeModuleStalkMap_injective (i ≫ j) η)
  have deficit : h₀ A + squareEndpointSectionRank p f = h₀ F :=
    schemeEndpointEvaluationImage_deficit f p line finsec
  have co : rk A + 1 ≤ rk F := (schemeEndpointEvaluationImage_corank f line ne).2
  obtain ⟨pres,rAq,rFq⟩ := schemeSquareEndpoint_truncation p i (i ≫ j) van finiteA finiteF rA rF
  simp only [h0_eq] at pres
  let c := ShortComplex.cokernelSequence (i ≫ j)
  have ex : c.ShortExact :=
    { exact := ShortComplex.exact_cokernel (i ≫ j)
      mono_f := inferInstanceAs (Mono (i ≫ j))
      epi_g := inferInstanceAs (Epi (cokernel.π (i ≫ j))) }
  have qFinite := schemeFiniteCurveCohomology_quotient_of_shortExact p c ex finiteN finiteF
  have rr := squareEndpoint_degree_le_sections p (cokernel (i ≫ j)) g genus qFinite
  obtain ⟨zero,one,eqn⟩ := squareEndpoint_forced_ranks
    (d := (rk F : ℤ)) (a := (rk A : ℤ)) (h := (rk N : ℤ))
    (s := (squareEndpointSectionRank p f : ℤ)) (by exact_mod_cast hg)
    (by exact_mod_cast (show rk A < rk F by omega)) (Int.natCast_nonneg _)
    (by exact_mod_cast ((Nat.add_comm ..).trans rFq)) (by exact_mod_cast ((Nat.add_comm ..).trans rAq))
    (by exact_mod_cast (show h₀ (cokernel (i ≫ j)) = h₀ (cokernel i) + squareEndpointSectionRank p f by omega))
    rr lower clifford upper (by exact_mod_cast endpoint)
  have z := schemeSquareEndpoint_isZero_of_rank_zero (i ≫ j) charts rN (by exact_mod_cast zero)
  obtain ⟨aDeg,_⟩ := schemeSquareEndpoint_quotient_degrees_of_isZero p i (i ≫ j) z
  have h0iso {M T : X.Modules} (e : M ≅ T) : h₀ M = h₀ T := by
    let _ := schemeGlobalSectionsModuleOfMorphism p M
    let _ := schemeGlobalSectionsModuleOfMorphism p T
    exact (schemeGlobalSectionsIso p e).finrank_eq
  have dims : h₀ (cokernel i) = h₀ A := by
    rw [z.eq_zero_of_src i]
    exact h0iso cokernelZeroIsoTarget
  have bRank : rk (cokernel i) = rk A := by omega
  rw [aDeg,bRank,dims] at clifford
  rw [aDeg,bRank] at upper
  obtain ⟨df,da⟩ := squareEndpoint_forced_degrees one eqn
    (by exact_mod_cast deficit.symm)
    (squareEndpoint_degree_le_sections p F g genus finiteF) weights clifford upper
  exact ⟨z,by exact_mod_cast one,by exact_mod_cast eqn,df,da⟩

/-- Stability with zero parabolic weights rules out equality. The degree
identity uses the actual degree of F and a finite list of normalized
weights with their multiplicities. Only saturated generic-subspace
closures of proper positive rank enter the stability hypothesis. -/
theorem schemeSquareEndpoint_strict_pairing
    (g : ℕ) (hg : 2 ≤ g) (genus : schemeModuleCohomologyEuler p (SheafOfModules.unit X.ringCatSheaf) = 1 - (g : ℤ))
    (line : schemeLineCharts L) (ne : f ≠ 0) {ι : Type u} [Fintype ι]
    (charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((schemeTrivialBundle X ι).over U ≅ F.over U))
    (rF : Module.Finite K (F.presheaf.stalk η)) (finiteF : schemeFiniteCurveCohomology p F)
    {N : X.Modules} (i : N ⟶ A) [Mono i]
    (high : SchemeSquareEndpointFlag (fun G => schemeFiniteCurveCohomology p G ∧
      Subsingleton (Sheaf.H ((schemeModulesToAbelianSheaves X).obj G) 1)) N)
    (low : SchemeSquareEndpointFlag (SchemeSquareEndpointLowBounds p g) (cokernel i))
    (lower : (2*(g : ℤ)-2)*rk (cokernel (i ≫ j)) ≤ deg (cokernel (i ≫ j)))
    (rank : 2 ≤ rk F)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (mult : κ → ℕ)
    (nonneg : ∀ t, 0 ≤ w t) (pos : ∀ t, 0 < mult t)
    (formula : ((deg F - (2*(g : ℤ)-2)*rk F : ℤ) : ℝ) = ∑ t, (mult t : ℝ)*w t)
    (stable : (∀ t, w t = 0) → ∀ (V : Submodule K (F.presheaf.stalk η)),
      let T := (schemeGenericSubspaceClosure F V).toSheafOfModules
      0 < rk T → rk T < rk F → deg T * (rk F : ℤ) < deg F * (rk T : ℤ)) :
    g < rk F + squareEndpointSectionRank p f := by
  have realpos : 0 ≤ ((deg F - (2*(g : ℤ)-2)*rk F : ℤ) : ℝ) := by
    rw [formula]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (nonneg t)
  have weights : (2*(g : ℤ)-2)*rk F ≤ deg F := sub_nonneg.mp (by exact_mod_cast realpos)
  have finiteN := high.finiteCohomology p fun _ graded => graded.1
  have van := high.vanishing 1 fun _ graded => graded.2
  have bounds := low.lowBounds p g fun _ graded => graded
  have ex : (ShortComplex.cokernelSequence i).ShortExact :=
    { exact := ShortComplex.exact_cokernel i
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  have finiteA := schemeSquareEndpoint_finiteCohomology_extension p _ ex finiteN bounds.finiteCohomology
  by_contra! endpoint
  obtain ⟨_,one,_,df,da⟩ := schemeSquareEndpoint_pairing_equality
    p f g hg genus line ne charts rF finiteF finiteA i finiteN van lower bounds.upper bounds.clifford weights endpoint
  have total : ∑ t, (mult t : ℝ)*w t = 0 := by rw [← formula, df, sub_self, Int.cast_zero]
  have lt := stable (squareEndpoint_weights_zero w mult nonneg pos total) (schemeEndpointKernelSpan f)
  change 0 < rk A → rk A < rk F → deg A * (rk F : ℤ) < deg F * (rk A : ℤ) at lt
  have impossible := lt (by omega) (by omega)
  rw [df, da] at impossible
  nlinarith only [impossible]

end Normalizer
