import Normalizer.MarkedDivisorSections
import Normalizer.ProperTrivialEvaluation
import Normalizer.LineDegreeAdditivity
import Normalizer.LineGenericInjection

/-! Inclusions between effective divisor line bundles and their spaces of sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- An inclusion of defining ideals induces the restriction of ideal modules. -/
def schemeDivisorIdealInclusion {D A : X.IdealSheafData} (h : D ≤ A) :
    schemeEffectiveDivisorIdeal D ⟶ schemeEffectiveDivisorIdeal A := by
  refine kernel.lift _ (kernel.ι (closedSubschemeStructureMap D)) ?_
  ext V s
  change A.subschemeι.app V ((kernel.ι (closedSubschemeStructureMap D)).val.app (op V) s) = 0
  let z := (kernel.ι (closedSubschemeStructureMap D)).val.app (op V) s
  have hz : D.subschemeι.app V z = 0 :=
    congrArg (fun q : schemeEffectiveDivisorIdeal D ⟶ closedSubschemeStructureSheaf D => q.app V s)
      (kernel.condition (closedSubschemeStructureMap D))
  let f := Scheme.IdealSheafData.inclusion h
  have factor : ∀ q : A.subscheme ⟶ X, q = f ≫ D.subschemeι → q.app V z = 0 := by
    rintro _ rfl
    simp only [Scheme.Hom.comp_app, CommRingCat.comp_apply, hz, map_zero]
  exact factor A.subschemeι (Scheme.IdealSheafData.inclusion_subschemeι h).symm

/-- A nonzero value on one global section makes a morphism between lines
on an integral scheme injective on global sections. -/
theorem lineSheaf_sections_injective_of_nonzero_value [IsIntegral X]
    {F G : X.Modules} (hF : schemeLineCharts F) (hG : schemeLineCharts G)
    (q : F ⟶ G) (s : Γ(F, ⊤)) (hs : q.app ⊤ s ≠ 0) : Function.Injective (q.app ⊤) := by
  let η := genericPoint X
  obtain ⟨U, hU, ⟨e⟩⟩ := hF η
  let a := (schemeLocalStalkEquiv e.symm η hU).trans (schemeUnitStalkEquiv η)
  let g := schemeModuleStalkMap q η
  have factor (v : F.presheaf.stalk η) : g v = a v • g (a.symm 1) := by
    rw [← map_smul]
    congr 1
    apply a.injective
    simp
  have nonzero : g (a.symm 1) ≠ 0 := by
    intro ha
    apply (lineSheaf_genericGerm_ne_zero_iff G hG (q.app ⊤ s)).2 hs
    rw [← schemeModuleStalkMap_germ]
    change g _ = 0
    rw [factor, ha, smul_zero]
  apply (injective_iff_map_eq_zero (q.val.app (op ⊤)).hom).mpr
  intro y hy
  change q.app ⊤ y = 0 at hy
  apply lineSheaf_eq_zero_of_genericGerm_eq_zero F hF
  have h : g (F.presheaf.germ ⊤ η trivial y) = 0 := by
    rw [show g = schemeModuleStalkMap q η from rfl, schemeModuleStalkMap_germ, hy, map_zero]
  rw [factor, smul_eq_zero] at h
  exact a.map_eq_zero_iff.mp (h.resolve_right nonzero)
/-- For nested effective divisors on an integral scheme, a unique section
up to scalar for the larger divisor gives the same conclusion for the smaller. -/
theorem schemeEffectiveDivisor_finrank_one_of_le [IsIntegral X] (p : X ⟶ Spec (.of k))
    {D A : X.IdealSheafData} (h : D ≤ A)
    (hD : schemeLineCharts (schemeEffectiveDivisorLine D))
    (hA : schemeLineCharts (schemeEffectiveDivisorLine A))
    (x : X) (frame : schemeDivisorIdealHasFrameAt D x)
    (one : letI := schemeGlobalSectionsModuleOfMorphism p (schemeEffectiveDivisorLine D)
           Module.finrank k Γ(schemeEffectiveDivisorLine D, ⊤) = 1) :
    let := schemeGlobalSectionsModuleOfMorphism p (schemeEffectiveDivisorLine A)
    Module.finrank k Γ(schemeEffectiveDivisorLine A, ⊤) = 1 := by
  let F := schemeEffectiveDivisorLine A
  let G := schemeEffectiveDivisorLine D
  let := schemeGlobalSectionsModuleOfMorphism p F
  let := schemeGlobalSectionsModuleOfMorphism p G
  let i := schemeDivisorIdealInclusion h
  let q : F ⟶ G := schemeDualMap i
  let s := schemeEffectiveDivisorSection A
  have maps : q.app ⊤ s = schemeEffectiveDivisorSection D := by
    change (schemeDualMap i).val.app (op ⊤) (schemeDualSectionOfHom _) = _
    rw [schemeDualMap_sectionOfHom]
    simp only [i, schemeDivisorIdealInclusion, kernel.lift_ι, schemeEffectiveDivisorSection]
  have hs : q.app ⊤ s ≠ 0 := maps ▸ schemeEffectiveDivisorSection_ne_zero_of_frame D x frame
  let g := schemeGlobalSectionsMap p q
  have hi : Function.Injective g := lineSheaf_sections_injective_of_nonzero_value hA hD q s hs
  have : Module.Finite k Γ(G, ⊤) := Module.finite_of_finrank_eq_succ one
  have : Module.Finite k Γ(F, ⊤) := Module.Finite.of_injective g hi
  have : Nontrivial Γ(F, ⊤) := ⟨⟨s, 0, fun h => hs (by rw [h, map_zero])⟩⟩
  have lo := Module.finrank_pos (R := k) (M := Γ(F, ⊤))
  have up := LinearMap.finrank_le_finrank_of_injective hi
  exact Nat.le_antisymm (up.trans one.le) lo
end Normalizer
