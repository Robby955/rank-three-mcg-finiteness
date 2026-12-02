import Normalizer.CorankOneFrame
import Normalizer.SectionHomMono
import Normalizer.ExteriorStalkComparison
import Normalizer.GlobalSectionFrame
import Normalizer.SheafCokernelComparison

/-! The quotient morphism associated to a corank-one family of global sections. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u

variable {X : Scheme.{u}} (G : X.Modules) {n : ℕ} (s : Fin n → Γ(G, ⊤))

local instance sectionModule (F : X.Modules) (V : X.Opensᵒᵖ) :
    Module (X.presheaf.obj V) (F.presheaf.obj V) := (F.val.obj V).isModule

/-- Send a local section to its exterior product with the restrictions of the given family. -/
def schemeSectionWedgeMap : G ⟶ schemeExteriorSheaf G (n+1) where
  val := {
    app := fun V => ModuleCat.ofHom (corankOneWedge (R := Γ(X, V.unop))
        (fun i => G.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op (s i))) ≫
      (schemeExteriorProjection G (n+1)).app V
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      ext m
      change G.presheaf.obj U at m
      change schemeExteriorPure G (n+1) V.unop (Fin.cons (G.presheaf.map f m) _) =
        (schemeExteriorSheaf G (n+1)).presheaf.map f (schemeExteriorPure G (n+1) U.unop _)
      refine Eq.trans ?_ (schemeExteriorPure_restrict G (n+1) f.unop _).symm
      congr 1
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact (G.val.map_comp_apply (homOfLE le_top).op f (s j)) }

theorem schemeSectionWedgeMap_stalk (x : X) (v : G.presheaf.stalk x) :
    schemeExteriorStalkComparison G (n+1) x (schemeModuleStalkMap (schemeSectionWedgeMap G s) x v) =
      corankOneWedge (R := X.presheaf.stalk x) (fun i => G.presheaf.germ ⊤ x trivial (s i)) v := by
  obtain ⟨U, hx, t, rfl⟩ := G.presheaf.exists_germ_eq v
  rw [schemeModuleStalkMap_germ]
  change schemeExteriorStalkComparison G (n+1) x
    ((schemeExteriorSheaf G (n+1)).presheaf.germ U x hx (schemeExteriorPure G (n+1) U _)) = _
  rw [schemeExteriorStalkComparison_germ_pure]
  change exteriorPower.ιMulti _ _ _ = exteriorPower.ιMulti _ _ _
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact G.presheaf.germ_res_apply (homOfLE le_top) x hx (s j)

variable {J : Type u} [Fintype J] (j : J ≃ Fin n)
local notation "ev" => schemeSectionFrameMap G J (fun a => s (j a))

/-- The image of the prescribed evaluation on each stalk is precisely the span of its germs. -/
theorem schemeSectionFrameMap_stalk_range (x : X) :
    (schemeModuleStalkMap ev x).range =
      Submodule.span (X.presheaf.stalk x) (Set.range fun i => G.presheaf.germ ⊤ x trivial (s i)) := by
  classical
  let v := fun a : J => G.presheaf.germ ⊤ x trivial (s (j a))
  have h : (schemeModuleStalkMap ev x).comp (schemeTrivialStalkEquiv X J x).toLinearMap =
      Fintype.linearCombination (X.presheaf.stalk x) v := by
    apply LinearMap.ext
    intro a
    exact schemeSectionFrameMap_stalk G J _ x a
  have hr := congrArg LinearMap.range h
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Fintype.range_linearCombination] at hr
  rw [hr]
  congr 1
  exact j.surjective.range_comp (fun i => G.presheaf.germ ⊤ x trivial (s i))

/-- Wedging with the family annihilates its evaluation morphism. -/
theorem schemeSectionFrameMap_comp_wedge : ev ≫ schemeSectionWedgeMap G s = 0 := by
  apply biproduct.hom_ext'
  intro a
  change biproduct.ι _ a ≫ biproduct.desc _ ≫ _ = _
  simp only [biproduct.ι_desc_assoc, comp_zero]
  ext V t
  change (schemeSectionWedgeMap G s).val.app (op V) ((schemeSectionHom G (s (j a))).val.app (op V) t) = 0
  rw [schemeSectionHom_apply]
  rw [map_smul]
  change _ • (schemeExteriorProjection G (n+1)).app (op V)
    (corankOneWedge (R := Γ(X, V)) _ _) = 0
  rw [corankOneWedge_self _ (j a), map_zero, smul_zero]

end Normalizer
