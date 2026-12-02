import Normalizer.LineSectionMatrixFactorization
import Normalizer.SectionLocalEquation
import Normalizer.StalkBracket

/-! The vanishing order of a generating dual section controls all values
of the quotient bracket at a marked point. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Opposite Limits
universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
local notation "rc" => (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)

private theorem tensorPure_smul_right (A B : X.Modules) (V : X.Opens)
    (r : X.ringCatSheaf.obj.obj (op V)) (a : A.val.obj (op V)) (b : B.val.obj (op V)) :
    moduleTensorPure A B rc (op V) a (r • b) = r • moduleTensorPure A B rc (op V) a b := by
  unfold moduleTensorPure
  rw [← map_smul]
  apply congrArg ((moduleTensorProjection A B rc).app (op V))
  let := moduleSectionCommRing (R := X.ringCatSheaf) rc (op V)
  exact TensorProduct.tmul_smul r a b

section Frame
variable (M P Q : X.Modules) {ι κ : Type u} [Fintype ι] [Fintype κ]
  (iP : schemeTrivialBundle X ι ≅ P) (iQ : schemeTrivialBundle X κ ≅ Q)
  (D : P ⟶ moduleHomSheaf M Q (fun V a b => @mul_comm (X.presheaf.obj V) _ a b)) (s : Γ(schemeDualSheaf M, ⊤)) (hs : s ≠ 0)
  (hd : letI := schemeGlobalSectionsModuleOfMorphism p (schemeDualSheaf M)
    Module.finrank k Γ(schemeDualSheaf M, ⊤) = 1)
  {U : X.Opens} (e : (SheafOfModules.unit X.ringCatSheaf).over U ≅ (schemeDualSheaf M).over U)

include hs hd iP iQ in
/-- On each subopen of a dual-line chart, the chosen section's local equation
divides the entire internal-Hom value of a map between trivialized bundles. -/
theorem schemeTrivializedHom_localEquation_dvd (V : X.Opens) (h : V ≤ U) (a : Γ(P, V)) :
    ∃ b : Γ(moduleHomSheaf M Q rc, V),
      D.val.app (op V) a = sectionLocalEquation (schemeDualSheaf M) s e V h • b := by
  classical
  let C := schemeTrivializedHomCoefficientMatrix p M rc s hs hd iP iQ D
  let v := (schemeTrivializedConstantMatrix p iP iQ C).val.app (op V) a
  let frame := e.hom.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))
  refine ⟨(lineSheafTensorEval M Q rc).val.app (op V)
    (moduleTensorPure Q (schemeDualSheaf M) rc (op V) v frame), ?_⟩
  have fac := schemeTrivializedHom_factorization p M rc s hs hd iP iQ D
  have hv : D.val.app (op V) a =
      (moduleHomSectionMultiplier M rc (schemeDualSectionPairing M s) Q).val.app (op V) v :=
    congrArg (fun f : P ⟶ moduleHomSheaf M Q rc => f.val.app (op V) a) fac
  have hframe : (schemeDualSheaf M).val.map (homOfLE le_top).op s =
      sectionLocalEquation (schemeDualSheaf M) s e V h • frame :=
    (sectionLocalEquation_smul_frame (schemeDualSheaf M) s e V h).symm
  refine (hv.trans (schemeDualSectionPairing_tensor M s Q V v).symm).trans ?_
  refine (congrArg (fun z : Γ(schemeDualSheaf M, V) => (lineSheafTensorEval M Q rc).val.app (op V)
    (moduleTensorPure Q (schemeDualSheaf M) rc (op V) v z)) hframe).trans ?_
  rw [tensorPure_smul_right, map_smul]

include hs hd iP iQ in
/-- A divisor of the germ of the generating section's local equation divides
every value of the actual internal-Hom map on the stalk. -/
theorem schemeTrivializedHom_stalk_divisible (x : X) (hx : x ∈ U) (d : X.presheaf.stalk x)
    (hv : d ∣ X.presheaf.germ U x hx (sectionLocalEquation (schemeDualSheaf M) s e U le_rfl))
    (a : P.presheaf.stalk x) :
    ∃ b : (Scheme.Modules.presheaf (moduleHomSheaf M Q rc)).stalk x, schemeModuleStalkMap D x a = d • b := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨V, h, hxV, v, rfl⟩ := P.presheaf.exists_le_germ_eq a hx
  obtain ⟨b, hb⟩ := schemeTrivializedHom_localEquation_dvd p M P Q iP iQ D s hs hd e V h v
  refine ⟨c • (Scheme.Modules.presheaf (moduleHomSheaf M Q rc)).germ V x hxV b, ?_⟩
  rw [schemeModuleStalkMap_germ]
  change (Scheme.Modules.presheaf (moduleHomSheaf M Q rc)).germ V x hxV (D.val.app (op V) v) = _
  rw [hb, schemeModule_germ_smul, ← sectionLocalEquation_restrict (schemeDualSheaf M) s e h le_rfl,
    TopCat.Presheaf.germ_res_apply, hc, mul_smul]

end Frame

section Bracket
variable (E : X.Modules) (I : E.Submodule)
  (br : ∀ V : X.Opens, Γ(E, V) →ₗ[Γ(X, V)] Γ(E, V) →ₗ[Γ(X, V)] Γ(E, V))
  (res : ∀ (U V : X.Opens) (h : U ≤ V) (a b : Γ(E, V)),
    E.presheaf.map (homOfLE h).op (br V a b) =
      br U (E.presheaf.map (homOfLE h).op a) (E.presheaf.map (homOfLE h).op b))
  (skew : ∀ V (a b : Γ(E, V)), br V a b = -br V b a)
  (ab : ∀ V (a b : Γ(E, V)), a ∈ I.obj (op V) → b ∈ I.obj (op V) → br V a b = 0)
  {ι : Type u} [Fintype ι] (triv : schemeTrivialBundle X ι ≅ ambientQuotientSheaf E I)
local notation "G" => ambientQuotientSheaf E I
local notation "M" => I.toSheafOfModules
local notation "L" => schemeDualSheaf I.toSheafOfModules

include skew ab triv res in
/-- For every ambient stalk vector and every vector in the line stalk, the
projected bracket is divisible by each divisor of the dual section's local
equation. In particular a third-order zero gives third-order divisibility. -/
theorem ambientLineBracket_stalk_divisible_of_dualSection
    (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (hd : letI := schemeGlobalSectionsModuleOfMorphism p L; Module.finrank k Γ(L, ⊤) = 1)
    {U : X.Opens} (frame : (SheafOfModules.unit X.ringCatSheaf).over U ≅ (L).over U)
    (x : X) (hx : x ∈ U) (d : X.presheaf.stalk x)
    (hv : d ∣ X.presheaf.germ U x hx (sectionLocalEquation L s frame U le_rfl))
    (m : (Scheme.Modules.presheaf M).stalk x) (u : E.presheaf.stalk x) :
    ∃ w : (Scheme.Modules.presheaf G).stalk x, schemeModuleStalkMap (ambientQuotientProjection E I) x
      (schemeModuleStalkBilinear E br res x (schemeModuleStalkMap I.ι x m) u) = d • w := by
  classical
  let π := ambientQuotientProjection E I
  let action := fun (V : X.Opensᵒᵖ) (z : E.val.obj V) => br V.unop z
  have hres {V W : X.Opensᵒᵖ} (f : V ⟶ W) (a b : E.val.obj V) :
      E.val.map f (action V a b) = action W (E.val.map f a) (E.val.map f b) :=
    res _ _ (leOfHom f.unop) a b
  let β := ambientQuotientBracketMap E I action hres (fun V a b => skew V.unop b a) rc
    (fun V a b ha hb => ab V.unop b a hb ha)
  obtain ⟨c, hc⟩ := hv
  obtain ⟨W, hW, hxW, m', rfl⟩ := (Scheme.Modules.presheaf M).exists_le_germ_eq m hx
  obtain ⟨V, hV, hxV, u', rfl⟩ := E.presheaf.exists_le_germ_eq u hxW
  let mV := (Scheme.Modules.presheaf M).map (homOfLE hV).op m'
  have hm : (Scheme.Modules.presheaf M).germ V x hxV mV = (Scheme.Modules.presheaf M).germ W x hxW m' :=
    (Scheme.Modules.presheaf M).germ_res_apply (homOfLE hV) x hxV m'
  rw [← hm, schemeModuleStalkMap_germ, schemeModuleStalkBilinear_germ, schemeModuleStalkMap_germ]
  obtain ⟨v, hval⟩ := schemeTrivializedHom_localEquation_dvd p M G G triv triv β s hs hd frame
    V (hV.trans hW) (π.val.app (op V) u')
  let z := moduleHomEval M G rc V V le_rfl v mV
  refine ⟨c • (Scheme.Modules.presheaf G).germ V x hxV z, ?_⟩
  have he := ambientQuotientBracketMap_apply E I action hres (fun V a b => skew V.unop b a) rc
    (fun V a b ha hb => ab V.unop b a hb ha) V V le_rfl u' mV
  change moduleHomEval M G rc V V le_rfl (β.val.app (op V) (π.val.app (op V) u')) mV =
    π.val.app (op V) (br V mV.val (E.val.map (𝟙 (op V)) u')) at he
  rw [hval, moduleHomEval_smul] at he
  have hlocal : π.val.app (op V) (br V mV.val u') =
      sectionLocalEquation L s frame V (hV.trans hW) • z := by simpa using he.symm
  change (Scheme.Modules.presheaf G).germ V x hxV (π.val.app (op V) (br V mV.val u')) = _
  rw [hlocal, schemeModule_germ_smul, ← sectionLocalEquation_restrict L s frame (hV.trans hW) le_rfl,
    TopCat.Presheaf.germ_res_apply, hc, mul_smul]

end Bracket
end Normalizer
