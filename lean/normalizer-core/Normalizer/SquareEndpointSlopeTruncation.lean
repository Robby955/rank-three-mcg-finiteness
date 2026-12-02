import Normalizer.SquareEndpointSlopeFiltration

/-! Cut the decreasing slope filtration at an ordinary slope. The high
factor flag is a flag of an actual saturated subsheaf. The low flag ends
at its categorical quotient in the original sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : X.Modules)
local notation "Space" => Submodule X.functionField (E.presheaf.stalk (genericPoint X))
local notation "inc" => schemeEndpointSaturationInclusion E

private theorem inc_comp {O U V : Space} (a : O ≤ U) (b : U ≤ V) :
    inc a ≫ inc b = inc (a.trans b) := by ext T x; rfl

private theorem inc_self (V : Space) : inc (le_refl V) = 𝟙 _ := by ext T x; rfl

/-- For three nested saturated sheaves, the three interval quotients form
a short exact sequence. These are categorical quotients on the curve. -/
theorem schemeEndpoint_three_quotients {O U V : Space} (a : O ≤ U) (b : U ≤ V) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ S.X₁ = cokernel (inc a) ∧
      S.X₂ = cokernel (inc (a.trans b)) ∧ S.X₃ = cokernel (inc b) := by
  let i := inc a
  let j := inc b
  let ij := inc (a.trans b)
  have fac : i ≫ j = ij := inc_comp E a b
  let f := cokernel.desc i (j ≫ cokernel.π ij) (by rw [← Category.assoc, fac, cokernel.condition])
  let g := cokernel.desc ij (cokernel.π j) (by rw [← fac, Category.assoc, cokernel.condition, comp_zero])
  have fπ : cokernel.π i ≫ f = j ≫ cokernel.π ij := cokernel.π_desc ..
  have gπ : cokernel.π ij ≫ g = cokernel.π j := cokernel.π_desc ..
  have zero : f ≫ g = 0 := by
    apply (cancel_epi (cokernel.π i)).mp
    rw [comp_zero, ← Category.assoc, fπ, Category.assoc, gπ, cokernel.condition]
  let S := ShortComplex.mk f g zero
  have : Epi g := epi_of_epi_fac gπ
  have push : IsPushout j (cokernel.π i) (cokernel.π ij) f := by
    refine ⟨⟨fπ.symm⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => cokernel.desc ij s.inl ?_) ?_ ?_ ?_⟩⟩
    · rw [← fac, Category.assoc, s.condition, ← Category.assoc, cokernel.condition, zero_comp]
    · intro s; exact cokernel.π_desc ..
    · intro s
      apply (cancel_epi (cokernel.π i)).mp
      rw [← Category.assoc, fπ, Category.assoc, cokernel.π_desc, s.condition]
    · intro s m hm _
      exact (cancel_epi (cokernel.π ij)).mp (hm.trans (cokernel.π_desc ..).symm)
  have : Mono j := inferInstanceAs (Mono (inc b))
  have : Mono f := Abelian.mono_inr_of_isColimit j (cokernel.π i) push.isColimit
  have cok : IsColimit (CokernelCofork.ofπ g zero) := by
    refine CokernelCofork.IsColimit.ofπ' _ _ fun {Q} h hh => ?_
    have hj : j ≫ cokernel.π ij ≫ h = 0 := by
      rw [← Category.assoc, ← fπ, Category.assoc, hh, comp_zero]
    refine ⟨cokernel.desc j _ hj, ?_⟩
    apply (cancel_epi (cokernel.π ij)).mp
    rw [← Category.assoc, gπ, cokernel.π_desc]
  exact ⟨S, { exact := S.exact_of_g_is_cokernel cok, mono_f := inferInstanceAs (Mono f), epi_g := inferInstanceAs (Epi g) },rfl,rfl,rfl⟩

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
local notation "μ" => schemeEndpointIntervalSlope p E
local notation "sat" W => SheafOfModules.Submodule.toSheafOfModules (schemeGenericSubspaceClosure E W)

/-- A slope factor in an interval is the actual cokernel of its two nested
saturations, with the slope inequality tested against every intervening
generic subspace. -/
def SchemeEndpointSlopeFactor (accept : ℚ → Prop) (M : X.Modules) : Prop :=
  ∃ (U W : Space) (h : U < W), M = cokernel (inc h.le) ∧ accept (μ U W) ∧
    ∀ T, U < T → T ≤ W → μ U T ≤ μ U W

private theorem lowFlag {U V : Space} {b : WithTop ℚ} (flag : SchemeEndpointSlopeFiltration p E U V b)
    (c : ℚ) (hb : b ≤ c) (O : Space) (ou : O ≤ U) (uv : U ≤ V)
    (previous : SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (· ≤ c)) (cokernel (inc ou))) :
    SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (· ≤ c)) (cokernel (inc (ou.trans uv))) := by
  induction flag with
  | nil => exact previous
  | @step U V W b uw wv sem dec tail ih =>
    have lo : μ U W ≤ c := WithTop.coe_le_coe.mp (dec.le.trans hb)
    obtain ⟨S,ex,h₁,h₂,h₃⟩ := schemeEndpoint_three_quotients E ou uw.le
    have graded : SchemeEndpointSlopeFactor E p (· ≤ c) S.X₃ := ⟨U,W,uw,h₃,lo,sem⟩
    have extended := SchemeSquareEndpointFlag.step S ex (h₁ ▸ previous) graded
    exact ih (WithTop.coe_le_coe.mpr lo) (ou.trans uw.le) wv (h₂ ▸ extended)

private theorem splitFlag {U V : Space} {b : WithTop ℚ} (flag : SchemeEndpointSlopeFiltration p E U V b)
    (c : ℚ) (uv : U ≤ V)
    (previous : SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (c < ·)) (sat U)) :
    ∃ (W : Space) (wv : W ≤ V),
      SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (c < ·)) (sat W) ∧
      SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (· ≤ c)) (cokernel (inc wv)) := by
  induction flag with
  | nil U b =>
    refine ⟨U,le_rfl,previous,.nil ?_⟩
    rw [inc_self]
    exact isZero_cokernel_of_epi _
  | @step U V W b uw wv sem dec tail ih =>
    by_cases hi : c < μ U W
    · let i := inc uw.le
      let S := ShortComplex.cokernelSequence i
      have ex : S.ShortExact :=
        { exact := ShortComplex.exact_cokernel i
          mono_f := inferInstanceAs (Mono (inc uw.le))
          epi_g := inferInstanceAs (Epi (cokernel.π i)) }
      exact ih wv (.step S ex previous ⟨U,W,uw,rfl,hi,sem⟩)
    · have lo := le_of_not_gt hi
      have zero : IsZero (cokernel (inc (le_refl U))) := by rw [inc_self]; exact isZero_cokernel_of_epi _
      obtain ⟨S,ex,h₁,h₂,h₃⟩ := schemeEndpoint_three_quotients E (le_refl U) uw.le
      have gr : SchemeEndpointSlopeFactor E p (· ≤ c) S.X₃ := ⟨U,W,uw,h₃,lo,sem⟩
      have first := SchemeSquareEndpointFlag.step S ex (.nil (h₁ ▸ zero)) gr
      exact ⟨U, uv, previous, lowFlag E p tail c (WithTop.coe_le_coe.mpr lo) U uw.le wv (h₂ ▸ first)⟩

/-- Cutting a saturated slope filtration from zero to V constructs the
two flags used by the section estimate, with the cutoff in the high part
strict even when a graded slope equals c. -/
theorem schemeEndpoint_cut_slopeFiltration (V : Space) (c : ℚ)
    (flag : SchemeEndpointSlopeFiltration p E ⊥ V ⊤)
    (zero : IsZero (sat (⊥ : Space))) :
    ∃ (W : Space) (wv : W ≤ V),
      SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (c < ·)) (sat W) ∧
      SchemeSquareEndpointFlag (SchemeEndpointSlopeFactor E p (· ≤ c)) (cokernel (inc wv)) :=
  splitFlag E p flag c bot_le (.nil zero)

end Normalizer
