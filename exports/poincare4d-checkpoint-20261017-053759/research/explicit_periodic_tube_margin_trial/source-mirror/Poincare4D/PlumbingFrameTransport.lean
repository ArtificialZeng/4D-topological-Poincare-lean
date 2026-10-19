import Poincare4D.PlumbingOrientationTransitions
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Transport of actual ordered derivative frames through the proved physical
interior coordinate changes. This is local sign invariance for these charts,
not invariance under changing the immersed disks or their boundary data. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.PlumbingFrameTransport
open KinkyPlumbing GlobalPlumbingInteriorAtlas PlumbingOrientationTransitions
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- The ordered two-source derivative frame of actual coordinate maps. -/
def derivativeFrame (f g : Plane → Ambient) (x y : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ f x).coprod (fderiv ℝ g y)

/-- The sign of a real determinant, with zero retained for a degenerate frame. -/
def frameSign (F : Ambient →L[ℝ] Ambient) : ℤ :=
  if 0 < F.toLinearMap.det then 1 else if F.toLinearMap.det < 0 then -1 else 0

theorem hasFDerivAt_transition_comp (negative : Bool) (i j : ChartIndex)
    (f : Plane → Ambient) (F : Plane →L[ℝ] Ambient) (x : Plane)
    (hf : HasFDerivAt f F x) :
    HasFDerivAt (transition negative i j ∘ f)
      ((transitionLinear negative i j).toContinuousLinearMap.comp F) x :=
  (hasFDerivAt_transition negative i j (f x)).comp x hf

theorem derivativeFrame_transition_comp (negative : Bool) (i j : ChartIndex)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y) :
    derivativeFrame (transition negative i j ∘ f) (transition negative i j ∘ g) x y =
      (transitionLinear negative i j).toContinuousLinearMap.comp (derivativeFrame f g x y) := by
  simp only [derivativeFrame, (hasFDerivAt_transition_comp negative i j f F x hf).fderiv,
    (hasFDerivAt_transition_comp negative i j g G y hg).fderiv, hf.fderiv, hg.fderiv]
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_add]

theorem det_derivativeFrame_transition_comp (negative : Bool) (i j : ChartIndex)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y) :
    (derivativeFrame (transition negative i j ∘ f) (transition negative i j ∘ g) x y).toLinearMap.det =
      (derivativeFrame f g x y).toLinearMap.det := by
  rw [derivativeFrame_transition_comp negative i j f g F G x y hf hg]
  change LinearMap.det ((transitionLinear negative i j).toLinearMap.comp
    (derivativeFrame f g x y).toLinearMap) = _
  rw [LinearMap.det_comp, det_transitionLinear, one_mul]

theorem frameSign_transition_comp (negative : Bool) (i j : ChartIndex)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y) :
    frameSign (derivativeFrame (transition negative i j ∘ f) (transition negative i j ∘ g) x y) =
      frameSign (derivativeFrame f g x y) := by
  simp only [frameSign, det_derivativeFrame_transition_comp negative i j f g F G x y hf hg]

/-- At an actual chart overlap, both maps still meet at the prescribed second
chart coordinate, with the same determinant and its sign. -/
theorem actual_overlap_frames (negative : Bool) (i j : ChartIndex)
    (p : sourceSet i) (q : sourceSet j)
    (h : chartMap negative i p = chartMap negative j q)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y)
    (hfx : f x = (p : Ambient)) (hgy : g y = (p : Ambient)) :
    (transition negative i j ∘ f) x = (q : Ambient) ∧
    (transition negative i j ∘ g) y = (q : Ambient) ∧
    (derivativeFrame (transition negative i j ∘ f) (transition negative i j ∘ g) x y).toLinearMap.det =
      (derivativeFrame f g x y).toLinearMap.det ∧
    frameSign (derivativeFrame (transition negative i j ∘ f) (transition negative i j ∘ g) x y) =
      frameSign (derivativeFrame f g x y) := by
  have he := chartMap_overlap_transition negative i j p q h
  refine ⟨?_, ?_, det_derivativeFrame_transition_comp negative i j f g F G x y hf hg,
    frameSign_transition_comp negative i j f g F G x y hf hg⟩
  · simpa only [Function.comp_apply, hfx] using he.symm
  · simpa only [Function.comp_apply, hgy] using he.symm

end Poincare4D.PlumbingFrameTransport
