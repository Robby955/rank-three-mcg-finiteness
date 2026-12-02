import Normalizer.SheafExtensionCohomology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! Actual inverse-image extensions in scheme-module sheaves.
The middle sheaves and comparison maps are constructed by pullbacks. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Normalizer
open CategoryTheory AlgebraicGeometry Limits Opposite
universe u
variable {X : Scheme.{u}}

/-- The inverse image of W under the quotient map of the specified extension. -/
def schemePullbackExtension (S : ShortComplex X.Modules) {W : X.Modules}
    (j : W ⟶ S.X₃) : ShortComplex X.Modules :=
  ShortComplex.mk (pullback.lift S.f 0 (by simp [S.zero]))
    (pullback.snd S.g j) (by simp)

/-- The actual inverse-image extension maps canonically to the original one. -/
def schemePullbackExtensionToAmbient (S : ShortComplex X.Modules) {W : X.Modules}
    (j : W ⟶ S.X₃) : schemePullbackExtension S j ⟶ S where
  τ₁ := 𝟙 _
  τ₂ := pullback.fst S.g j
  τ₃ := j
  comm₁₂ := by simp [schemePullbackExtension]
  comm₂₃ := pullback.condition

private def schemePullbackExtension_kernel (S : ShortComplex X.Modules)
    (hS : S.ShortExact) {W : X.Modules} (j : W ⟶ S.X₃) :
    IsLimit (KernelFork.ofι (schemePullbackExtension S j).f
      (schemePullbackExtension S j).zero) := by
  let := hS.mono_f
  have : Mono (schemePullbackExtension S j).f :=
    mono_of_mono_fac (pullback.lift_fst S.f (0 : S.X₁ ⟶ W) (by simp [S.zero]))
  refine KernelFork.IsLimit.ofι' _ _ fun {T} a ha => ?_
  have haz : (a ≫ pullback.fst S.g j) ≫ S.g = 0 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (a ≫ (schemePullbackExtension S j).g) ≫ j = 0
    rw [ha, zero_comp]
  refine ⟨hS.exact.lift (a ≫ pullback.fst S.g j) haz, ?_⟩
  apply pullback.hom_ext
  · simp [schemePullbackExtension, Category.assoc]
  · simpa [schemePullbackExtension] using ha.symm

/-- Pulling back a short exact sequence constructs a short exact sequence;
no exactness of the inverse image is supplied as an extra hypothesis. -/
theorem schemePullbackExtension_shortExact (S : ShortComplex X.Modules)
    (hS : S.ShortExact) {W : X.Modules} (j : W ⟶ S.X₃) :
    (schemePullbackExtension S j).ShortExact := by
  let := hS.mono_f
  let := hS.epi_g
  exact {
    exact := (schemePullbackExtension S j).exact_of_f_is_kernel
      (schemePullbackExtension_kernel S hS j)
    mono_f := mono_of_mono_fac
      (pullback.lift_fst S.f (0 : S.X₁ ⟶ W) (by simp [S.zero]))
    epi_g := inferInstanceAs (Epi (pullback.snd S.g j)) }

/-- Nested inverse images have a canonical comparison, preserving the
specified kernel and the actual inclusion W₀ to W. -/
def schemePullbackExtensionComparison (S : ShortComplex X.Modules)
    {W₀ W : X.Modules} (j : W ⟶ S.X₃) (j₀ : W₀ ⟶ W) :
    schemePullbackExtension S (j₀ ≫ j) ⟶ schemePullbackExtension S j where
  τ₁ := 𝟙 _
  τ₂ := pullback.lift (pullback.fst S.g (j₀ ≫ j))
    (pullback.snd S.g (j₀ ≫ j) ≫ j₀) (by simp [Category.assoc, pullback.condition])
  τ₃ := j₀
  comm₁₂ := by
    apply pullback.hom_ext <;> simp [schemePullbackExtension, Category.assoc]
  comm₂₃ := by simp [schemePullbackExtension]

/-- The inverse-image comparison preserves the ambient embedding. -/
theorem schemePullbackExtensionComparison_ambient (S : ShortComplex X.Modules)
    {W₀ W : X.Modules} (j : W ⟶ S.X₃) (j₀ : W₀ ⟶ W) :
    (schemePullbackExtensionComparison S j j₀).τ₂ ≫ pullback.fst S.g j =
      pullback.fst S.g (j₀ ≫ j) := by
  simp [schemePullbackExtensionComparison]

/-- For nested subsheaves, the constructed comparison is itself monic. -/
theorem schemePullbackExtensionComparison_mono (S : ShortComplex X.Modules)
    {W₀ W : X.Modules} (j : W ⟶ S.X₃) (j₀ : W₀ ⟶ W) [Mono j] [Mono j₀] :
    Mono (schemePullbackExtensionComparison S j j₀).τ₂ := by
  exact mono_of_mono_fac (schemePullbackExtensionComparison_ambient S j j₀)

/-- The comparison preserves the actual quotient projection. -/
theorem schemePullbackExtensionComparison_projection (S : ShortComplex X.Modules)
    {W₀ W : X.Modules} (j : W ⟶ S.X₃) (j₀ : W₀ ⟶ W) :
    (schemePullbackExtensionComparison S j j₀).τ₂ ≫ pullback.snd S.g j =
      pullback.snd S.g (j₀ ≫ j) ≫ j₀ := by
  simp [schemePullbackExtensionComparison]

/-- An inverse image of a monic quotient subsheaf embeds into the ambient sheaf. -/
theorem schemePullbackExtensionToAmbient_mono (S : ShortComplex X.Modules)
    {W : X.Modules} (j : W ⟶ S.X₃) [Mono j] :
    Mono (schemePullbackExtensionToAmbient S j).τ₂ :=
  inferInstanceAs (Mono (pullback.fst S.g j))

/-- A monomorphism of actual module sheaves is injective on actual global sections. -/
theorem schemeModuleSections_injective_of_mono {E F : X.Modules}
    (f : E ⟶ F) [Mono f] : Function.Injective (f.app ⊤) := by
  have : Mono f.val := inferInstanceAs
    (Mono ((SheafOfModules.forget X.ringCatSheaf).map f))
  exact PresheafOfModules.injective_of_mono f.val (op ⊤)

/-- Ambient section vanishing transfers to the constructed inverse image,
using its actual monomorphism, not an assumed cohomology injection. -/
theorem schemePullbackExtension_sections_subsingleton (S : ShortComplex X.Modules)
    {W : X.Modules} (j : W ⟶ S.X₃) [Mono j]
    [Subsingleton Γ(S.X₂, ⊤)] :
    Subsingleton Γ((schemePullbackExtension S j).X₂, ⊤) := by
  let := schemePullbackExtensionToAmbient_mono S j
  exact (schemeModuleSections_injective_of_mono
    (schemePullbackExtensionToAmbient S j).τ₂).subsingleton

section PreservedPullback

variable (S : ShortComplex X.Modules) {W₀ W : X.Modules}
    (j : W ⟶ S.X₃) (j₀ : W₀ ⟶ W)
    (F : X.Modules ⥤ X.Modules)
    [PreservesLimit (cospan S.g j) F]
    (b : S.X₂ ⟶ F.obj S.X₂) (β : S.X₃ ⟶ F.obj S.X₃)
    (hquotient : S.g ≫ β = b ≫ F.map S.g)
    (B₀ : W₀ ⟶ F.obj W) (hfactor : (j₀ ≫ j) ≫ β = B₀ ≫ F.map j)

include hquotient hfactor

omit [PreservesLimit (cospan S.g j) F] in
private theorem schemePullbackExtensionLift_condition :
    (pullback.fst S.g (j₀ ≫ j) ≫ b) ≫ F.map S.g =
      (pullback.snd S.g (j₀ ≫ j) ≫ B₀) ≫ F.map j := by
  rw [Category.assoc, ← hquotient, ← Category.assoc, pullback.condition,
    Category.assoc, hfactor, ← Category.assoc]

/-- Construct the middle map from an ambient map and its factored quotient
component using the preserved, actual inverse-image pullback square. -/
def schemePullbackExtensionLift :
    (schemePullbackExtension S (j₀ ≫ j)).X₂ ⟶
      F.obj (schemePullbackExtension S j).X₂ :=
  pullback.lift (pullback.fst S.g (j₀ ≫ j) ≫ b)
    (pullback.snd S.g (j₀ ≫ j) ≫ B₀)
    (schemePullbackExtensionLift_condition S j j₀ F b β hquotient B₀ hfactor) ≫
      (PreservesPullback.iso F S.g j).inv

/-- The constructed lift has the specified ambient component. -/
theorem schemePullbackExtensionLift_ambient :
    schemePullbackExtensionLift S j j₀ F b β hquotient B₀ hfactor ≫
        F.map (pullback.fst S.g j) = pullback.fst S.g (j₀ ≫ j) ≫ b := by
  simp [schemePullbackExtensionLift, Category.assoc]

/-- The constructed lift has the specified quotient component. -/
theorem schemePullbackExtensionLift_projection :
    schemePullbackExtensionLift S j j₀ F b β hquotient B₀ hfactor ≫
        F.map (pullback.snd S.g j) = pullback.snd S.g (j₀ ≫ j) ≫ B₀ := by
  simp [schemePullbackExtensionLift, Category.assoc]

/-- An ambient map killing the original kernel kills the actual kernel
of the inverse-image extension after the constructed lift. -/
theorem schemePullbackExtensionLift_zero_left (hleft : S.f ≫ b = 0) :
    (schemePullbackExtension S (j₀ ≫ j)).f ≫
      schemePullbackExtensionLift S j j₀ F b β hquotient B₀ hfactor = 0 := by
  apply (cancel_mono (PreservesPullback.iso F S.g j).hom).mp
  simp only [schemePullbackExtensionLift, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, zero_comp]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
    simpa [schemePullbackExtension] using hleft
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
    simp [schemePullbackExtension]

/-- The genuine extension diagram induced by the ambient map. Its left
component is proved zero, and its middle component is the pullback lift. -/
def schemePullbackExtensionLiftHom [F.PreservesZeroMorphisms] (hleft : S.f ≫ b = 0) :
    schemePullbackExtension S (j₀ ≫ j) ⟶ (schemePullbackExtension S j).map F where
  τ₁ := 0
  τ₂ := schemePullbackExtensionLift S j j₀ F b β hquotient B₀ hfactor
  τ₃ := B₀
  comm₁₂ := by
    simpa using (schemePullbackExtensionLift_zero_left
      S j j₀ F b β hquotient B₀ hfactor hleft).symm
  comm₂₃ := schemePullbackExtensionLift_projection S j j₀ F b β hquotient B₀ hfactor

end PreservedPullback

end Normalizer
