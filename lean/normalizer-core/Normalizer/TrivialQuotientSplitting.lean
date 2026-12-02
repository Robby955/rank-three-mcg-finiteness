import Normalizer.CurveEulerModification
import Normalizer.ProjectedSectionKernel
import Normalizer.GlobalSectionFrame

/-! Lifting the frame of a trivial quotient gives an actual splitting of an
extension of module sheaves. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  HasBinaryBiproducts.of_hasBinaryProducts

universe u
variable {X : Scheme.{u}} {ι : Type u} [Fintype ι]
  (S : ShortComplex X.Modules) (hS : S.ShortExact) (e : schemeTrivialBundle X ι ≅ S.X₃)

/-- A surjection on global sections lifts the standard frame of the quotient.
The resulting right inverse splits the original short exact sequence. -/
def schemeTrivialQuotientSplitting_of_sections_surjective
    (hs : Function.Surjective (S.g.val.app (op ⊤))) : S.Splitting := by
  classical
  choose s lift using (fun i : ι => hs (e.hom.val.app (op ⊤) (schemeTrivialSection X ι ⊤ i)))
  let v := schemeSectionFrameMap S.X₂ ι s
  have hv (i : ι) : v.val.app (op ⊤) (schemeTrivialSection X ι ⊤ i) = s i :=
    (schemeSectionFrameMap_standard S.X₂ ι s ⊤ i).trans
      (ConcreteCategory.congr_hom (S.X₂.presheaf.map_id (op ⊤)) (s i))
  have hvq : v ≫ S.g = e.hom := by
    apply schemeTrivialBundle_hom_ext_global
    intro t
    change S.g.val.app (op ⊤) (v.val.app (op ⊤) t) = e.hom.val.app (op ⊤) t
    rw [← schemeTrivialSection_expansion X ι ⊤ t]
    simp only [map_sum, map_smul, hv, lift]
  apply ShortComplex.Splitting.ofExactOfSection S hS.exact (e.inv ≫ v) _ hS.mono_f
  rw [Category.assoc, hvq, e.inv_hom_id]

variable {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X]
  (p : X ⟶ Spec (.of k)) [IsProper p]

/-- On a proper integral scheme, an extension with trivial quotient splits
when its section dimension is the kernel's dimension plus the quotient rank. -/
def properScheme_trivialQuotientSplitting_of_section_count
    (hc : letI := schemeGlobalSectionsModuleOfMorphism p S.X₁
      letI := schemeGlobalSectionsModuleOfMorphism p S.X₂
      Module.finrank k Γ(S.X₂, ⊤) = Module.finrank k Γ(S.X₁, ⊤) + Fintype.card ι) :
    S.Splitting := by
  classical
  letI := schemeGlobalSectionsModuleOfMorphism p S.X₁
  letI := schemeGlobalSectionsModuleOfMorphism p S.X₂
  letI := schemeGlobalSectionsModuleOfMorphism p S.X₃
  letI := schemeModuleCohomologyModule p S.X₁ 0
  letI := schemeModuleCohomologyModule p S.X₂ 0
  letI := schemeModuleCohomologyModule p S.X₃ 0
  let coords := properTrivializedH0Coordinates p ι e
  have hsur : Function.Surjective (schemeModuleCohomologyMap p S.g 0) := by
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
        have := coords.injective.subsingleton
        exact fun y => ⟨0, Subsingleton.elim _ y⟩
    | inr hne =>
        have hpos : 0 < Fintype.card ι := Fintype.card_pos
        have hb : Module.Finite k Γ(S.X₂, ⊤) := Module.finite_of_finrank_pos (by omega)
        apply schemeH0_surjective_of_finrank_add p S hS
          (Module.Finite.equiv (schemeModuleCohomologyEquiv₀ p S.X₂).symm) (Module.Finite.equiv coords.symm)
        rw [(schemeModuleCohomologyEquiv₀ p S.X₂).finrank_eq,
          (schemeModuleCohomologyEquiv₀ p S.X₁).finrank_eq, coords.finrank_eq, Module.finrank_pi]
        exact hc
  apply schemeTrivialQuotientSplitting_of_sections_surjective S hS e
  intro y
  obtain ⟨x, hx⟩ := hsur ((schemeModuleCohomologyEquiv₀ p S.X₃).symm y)
  exact ⟨schemeModuleCohomologyEquiv₀ p S.X₂ x, (schemeModuleCohomologyEquiv₀_natural p S.g x).symm.trans
    ((congrArg (schemeModuleCohomologyEquiv₀ p S.X₃) hx).trans (LinearEquiv.apply_symm_apply _ y))⟩

/-- The lifted quotient frame gives the bundle decomposition by the original
kernel and the chosen trivial bundle, in particular for a rank-six quotient. -/
def properScheme_trivialQuotientBiprodIso_of_section_count
    (hc : letI := schemeGlobalSectionsModuleOfMorphism p S.X₁
      letI := schemeGlobalSectionsModuleOfMorphism p S.X₂
      Module.finrank k Γ(S.X₂, ⊤) = Module.finrank k Γ(S.X₁, ⊤) + Fintype.card ι) :
    S.X₂ ≅ S.X₁ ⊞ schemeTrivialBundle X ι :=
  (properScheme_trivialQuotientSplitting_of_section_count S hS e p hc).isoBinaryBiproduct ≪≫
    biprod.mapIso (Iso.refl _) e.symm

end Normalizer
