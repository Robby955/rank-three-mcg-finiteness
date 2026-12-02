import Normalizer.LocallyFreeAssembly
import Normalizer.LocalFrameStalk
import Normalizer.ExteriorLineTrivialization
import Normalizer.LineDegreeAdditivity

/-! Stalkwise rank one gives genuine local line charts for finitely presented sheaves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u

/-- A finitely presented module sheaf whose stalk at each point is isomorphic
to its local ring admits rank-one local trivializations on actual scheme opens. -/
theorem schemeLineCharts_of_stalkLineEquiv {B : Scheme.{u}} (P : B.Modules) [P.IsFinitePresentation]
    (equiv : ∀ b : B, Nonempty ((B.presheaf.stalk b) ≃ₗ[B.presheaf.stalk b] (P.presheaf.stalk b))) :
    schemeLineCharts P := by
  classical
  intro b
  obtain ⟨e⟩ := equiv b
  have : Module.Free (B.presheaf.stalk b) (P.presheaf.stalk b) := Module.Free.of_equiv e
  obtain ⟨S, f, hf, hb, I, hI, ⟨frame⟩⟩ := sheafStalk_exists_finiteFree_neighborhood P b
  let := hf
  let := hI
  let := Fintype.ofFinite I
  let U := f.opensRange
  let localFrame : (schemeTrivialBundle B I).over U ≅ P.over U :=
    schemeTrivialBundleOverIsoFree U ≪≫ (openImmersionOverFreeIso P f I frame).symm
  let basis := schemeLocalFrameStalkBasis (Fintype.equivFin I) localFrame b hb
  have hcard : Fintype.card I = 1 := by
    have h := Module.finrank_eq_card_basis basis
    rw [Fintype.card_fin, ← e.finrank_eq, Module.finrank_self] at h
    exact h.symm
  let := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  let O := SheafOfModules.unit B.ringCatSheaf
  let trivial : schemeTrivialBundle B I ≅ O :=
    biproduct.isoProduct (fun _ : I => O) ≪≫ productUniqueIso (fun _ : I => O)
  exact ⟨U, hb, ⟨(SheafOfModules.overFunctor B.ringCatSheaf U).mapIso trivial.symm ≪≫ localFrame⟩⟩

end Normalizer
