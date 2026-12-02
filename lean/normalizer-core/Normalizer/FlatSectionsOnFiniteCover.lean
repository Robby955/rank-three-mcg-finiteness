import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! Flat base change of sections by descent on a finite cover. -/
noncomputable section
namespace Normalizer
open CategoryTheory Opposite TopologicalSpace
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {X : TopCat.{u}} {ι : Type u}
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (V : ι → Opens X) (W : Opens X) (hV : ∀ i, V i ≤ W)

/-- Restriction from a covered open to the family of its covering opens. -/
def sheafCoverSectionRestriction : F.obj.obj (op W) →ₗ[R] (∀ i, F.obj.obj (op (V i))) :=
  LinearMap.pi fun i => (F.obj.map (homOfLE (hV i)).op).hom

/-- Difference of the two restrictions to every pairwise intersection. -/
def sheafCoverSectionDifference : (∀ i, F.obj.obj (op (V i))) →ₗ[R]
    (∀ a : ι × ι, F.obj.obj (op (V a.1 ⊓ V a.2))) :=
  LinearMap.pi fun a => (F.obj.map (homOfLE inf_le_left).op).hom ∘ₗ LinearMap.proj a.1 -
    (F.obj.map (homOfLE inf_le_right).op).hom ∘ₗ LinearMap.proj a.2

/-- Sections are determined by all restrictions to a cover. -/
theorem sheafCoverSectionRestriction_injective (h : ⨆ i, V i = W) : Function.Injective (sheafCoverSectionRestriction F V W hV) := by
  intro a b hab
  apply F.eq_of_locally_eq' V W (fun i => homOfLE (hV i)) (by rw [h])
  exact congrFun hab

/-- Compatible tuples of local sections are exactly the restrictions of sections on the union. -/
theorem sheafCoverSectionRestriction_exact (h : ⨆ i, V i = W) : Function.Exact (sheafCoverSectionRestriction F V W hV) (sheafCoverSectionDifference F V) := by
  intro s
  constructor
  · intro hs
    have hc : TopCat.Presheaf.IsCompatible F.obj V s := by
      intro i j
      exact sub_eq_zero.mp (congrFun hs (i,j))
    obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' V W (fun i => homOfLE (hV i)) (by rw [h]) s hc
    exact ⟨a,funext ha⟩
  · rintro ⟨a,rfl⟩
    ext ij
    apply sub_eq_zero.mpr
    change F.obj.map _ (F.obj.map _ a) = F.obj.map _ (F.obj.map _ a)
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← F.obj.map_comp,← F.obj.map_comp]
    rfl

variable [Algebra R S] (G : TopCat.Sheaf (ModuleCat.{u} S) X)
local notation "res" => ModuleCat.restrictScalars (algebraMap R S)

/-- A natural transformation into restriction of scalars is base change at an open
when the tensor-product lift of its component is bijective. -/
def sectionsIsBaseChange (f : F.obj ⟶ G.obj ⋙ res) (W : Opens X) : Prop :=
  letI := Module.compHom (G.obj.obj (op W)) (algebraMap R S)
  letI : IsScalarTower R S (G.obj.obj (op W)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  IsBaseChange S (show F.obj.obj (op W) →ₗ[R] G.obj.obj (op W) from (f.app (op W)).hom)

include hV in
/-- Over a flat algebra, base change on a finite cover and on its pairwise intersections
implies base change on the covered open. -/
theorem sectionsIsBaseChange_of_finite_cover [Finite ι] [Module.Flat R S]
    (f : F.obj ⟶ G.obj ⋙ res) (h : ⨆ i, V i = W)
    (vertex : ∀ i, sectionsIsBaseChange F G f (V i))
    (edge : ∀ i j, sectionsIsBaseChange F G f (V i ⊓ V j)) :
    sectionsIsBaseChange F G f W := by
  let mR (A : Opens X) : Module R (G.obj.obj (op A)) := Module.compHom _ (algebraMap R S)
  let (A : Opens X) : Module R (G.obj.obj (op A)) := mR A
  let (A : Opens X) : IsScalarTower R S (G.obj.obj (op A)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let α (A : Opens X) : F.obj.obj (op A) →ₗ[R] G.obj.obj (op A) := (f.app (op A)).hom
  let v := LinearMap.pi fun i => α (V i) ∘ₗ LinearMap.proj i
  let e := LinearMap.pi fun a : ι × ι => α (V a.1 ⊓ V a.2) ∘ₗ LinearMap.proj a
  have nat (A Z : Opens X) (l : Z ≤ A) (s : F.obj.obj (op A)) :
      α Z (F.obj.map (homOfLE l).op s) = G.obj.map (homOfLE l).op (α A s) :=
    ConcreteCategory.congr_hom (f.naturality (homOfLE l).op) s
  change IsBaseChange S (α W)
  apply IsBaseChange.of_left_exact S (α W) v e (f := sheafCoverSectionRestriction F V W hV) (g := sheafCoverSectionDifference F V)
    (f' := sheafCoverSectionRestriction G V W hV) (g' := sheafCoverSectionDifference G V)
  · apply LinearMap.ext
    intro z
    exact funext (fun j => nat W (V j) (hV j) z)
  · apply LinearMap.ext
    intro z
    ext a
    change α _ (_ - _) = _ - _
    rw [map_sub]
    exact congrArg₂ (· - ·) (nat _ _ inf_le_left _) (nat _ _ inf_le_right _)
  · exact IsBaseChange.pi (fun i => α (V i)) vertex
  · exact IsBaseChange.pi (fun a : ι × ι => α (V a.1 ⊓ V a.2)) (fun a => edge a.1 a.2)
  · exact sheafCoverSectionRestriction_exact F V W hV h
  · exact sheafCoverSectionRestriction_injective F V W hV h
  · exact sheafCoverSectionRestriction_exact G V W hV h
  · exact sheafCoverSectionRestriction_injective G V W hV h

end Normalizer
