import ActualMorseInputs
import LocalShiftShape

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.MorseHeightTranslation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualNativeCriticalValueShift

section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

/-- Constant height translation preserves the actual critical Hessian,
including on a manifold with boundary. -/
theorem nondegenerate_add_const_iff {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (d : ℝ) (x : M) :
    IsNondegenerateCriticalPointAt I (fun y => f y+d) x ↔
      IsNondegenerateCriticalPointAt I f x := by
  change (IsCriticalPointAt I (fun y => f y+d) x ∧
    (QuadraticMap.associated (R:=ℝ) (hessianAt I (fun y => f y+d) x)).SeparatingLeft) ↔
    (IsCriticalPointAt I f x ∧
    (QuadraticMap.associated (R:=ℝ) (hessianAt I f x)).SeparatingLeft)
  rw [critical_add_const_iff hf, hessian_add_const]

end General

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ}

/-- Rebuild the complete ORIGINAL native Morse data after height translation.
The top product neighborhood is genuinely restricted to the cap base; no
assertion that the original neighborhood already lies there is used. -/
def originalMorseDataAddConst (D : OriginalMorseData U g f₀ f₁) (d : ℝ) :
    OriginalMorseData U (fun x => g x+d) (fun x => f₀ x+d) (fun x => f₁ x+d) where
  smooth := D.smooth.add contMDiff_const
  proper := (Homeomorph.addRight d).isProperMap.comp D.proper
  sublevels := by
    intro a
    have h : {x : CappedCylinder (U:Set P) | g x+d ≤ a} = {x | g x ≤ a-d} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor <;> intro hx <;> linarith
    rw [h]
    exact D.sublevels (a-d)
  morse := fun x hc => (nondegenerate_add_const_iff D.smooth d x).mpr
    (D.morse x ((critical_add_const_iff D.smooth d x).mp hc))
  finite := fun K hK => (D.finite K hK).subset
    (fun x hx => ⟨hx.1,(critical_add_const_iff D.smooth d x).mp hx.2⟩)
  bottom_smooth := D.bottom_smooth.add contMDiff_const
  bottom_proper := (Homeomorph.addRight d).isProperMap.comp D.bottom_proper
  bottom_morse := fun x hc => (nondegenerate_add_const_iff D.bottom_smooth d x).mpr
    (D.bottom_morse x ((critical_add_const_iff D.bottom_smooth d x).mp hc))
  top_smooth := D.top_smooth.add contMDiff_const
  top_proper := (Homeomorph.addRight d).isProperMap.comp D.top_proper
  top_morse := fun x hc => (nondegenerate_add_const_iff D.top_smooth d x).mpr
    (D.top_morse x ((critical_add_const_iff D.top_smooth d x).mp hc))
  neighborhood := D.neighborhood
  neighborhood_open := D.neighborhood_open
  boundary_in := D.boundary_in
  noncritical := fun x hx hc => D.noncritical x hx
    ((critical_add_const_iff D.smooth d x).mp hc)
  bottom_neighborhood := D.bottom_neighborhood
  top_neighborhood := D.top_neighborhood ∩ {z | z.val.1 ∈ U}
  bottom_open := D.bottom_open
  top_open := D.top_open.inter
    (U.isOpen.preimage (continuous_fst.comp continuous_subtype_val))
  bottom_in := D.bottom_in
  top_in := by
    rintro _ ⟨x,rfl⟩
    exact ⟨D.top_in ⟨x,rfl⟩,x.property⟩
  bottom_form := by
    intro z hz
    change g z+d = (f₀ z.val.1+d)+(z.val.2:ℝ)
    rw [D.bottom_form hz]
    ring
  top_form := by
    intro z hz
    have hbase : z.val.1∈U := hz.2
    have h := D.top_form hz.1
    change g z+d = if hp : z.val.1∈U then
      (f₁ ⟨z.val.1,hp⟩+d)+(1-(z.val.2:ℝ)) else 0
    have h' : g z = f₁ ⟨z.val.1,hbase⟩+(1-(z.val.2:ℝ)) := by
      simpa only [dite_eq_left hbase] using h
    rw [dite_eq_left hbase]
    rw [h']
    ring

theorem originalMorseDataAddConst_neighborhoods (D : OriginalMorseData U g f₀ f₁) (d : ℝ) :
    let D' := originalMorseDataAddConst D d
    D'.neighborhood=D.neighborhood ∧
    D'.bottom_neighborhood=D.bottom_neighborhood ∧
    D'.top_neighborhood=D.top_neighborhood ∩ {z | z.val.1∈U} := ⟨rfl,rfl,rfl⟩

theorem originalMorseDataAddConst_critical_iff (D : OriginalMorseData U g f₀ f₁)
    (d : ℝ) (x : CappedCylinder (U:Set P)) :
    IsCriticalPointAt nativeModel (fun y => g y+d) x ↔ IsCriticalPointAt nativeModel g x :=
  critical_add_const_iff D.smooth d x

theorem originalMorseDataAddConst_index (_D : OriginalMorseData U g f₀ f₁)
    (d : ℝ) (x : CappedCylinder (U:Set P)) :
    morseIndex nativeModel (fun y => g y+d) x = morseIndex nativeModel g x :=
  index_add_const g d x

theorem originalMorseDataAddConst_critical_values_injective
    (D : OriginalMorseData U g f₀ f₁) (d : ℝ)
    (h : InjOn g {x | IsCriticalPointAt nativeModel g x}) :
    InjOn (fun x => g x+d) {x | IsCriticalPointAt nativeModel (fun y => g y+d) x} := by
  intro x hx y hy hxy
  apply h ((critical_add_const_iff D.smooth d x).mp hx)
    ((critical_add_const_iff D.smooth d y).mp hy)
  exact add_right_cancel hxy

theorem originalMorseDataAddConst_bottom (D : OriginalMorseData U g f₀ f₁)
    (d : ℝ) (x : P) : g (bottom (U:Set P) x)+d = f₀ x+d := by
  have h := D.bottom_form (D.bottom_in ⟨x,rfl⟩)
  simpa [bottom] using congrArg (fun r : ℝ => r+d) h

theorem originalMorseDataAddConst_top (D : OriginalMorseData U g f₀ f₁)
    (d : ℝ) (x : U) : g (top (U:Set P) x)+d = f₁ x+d := by
  have h := D.top_form (D.top_in ⟨x,rfl⟩)
  simpa [top,x.property] using congrArg (fun r : ℝ => r+d) h

section RealFacts
variable {X : Type*} (f : X → ℝ) (d : ℝ)

/-- The actual translated sublevel is an old sublevel with shifted height. -/
theorem sublevel_add_const (a : ℝ) :
    {x | f x+d ≤ a} = {x | f x ≤ a-d} := by
  ext x
  simp only [mem_ofPred_eq]
  constructor <;> intro hx <;> linarith

theorem level_add_const (a : ℝ) :
    {x | f x+d = a} = {x | f x = a-d} := by
  ext x
  simp only [mem_ofPred_eq]
  constructor <;> intro hx <;> linarith

/-- A genuine uniform lower bound suffices to normalize the new height.
This does not assert that the unnormalized perturbation already exceeds -3. -/
theorem normalized_height_bounded_below (l : ℝ) (hl : ∀x, l < f x) :
    ∀x, -3 < f x+(-2-l) := by
  intro x
  have h := hl x
  linarith

end RealFacts

end Poincare4D.MorseHeightTranslation
