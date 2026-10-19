import Poincare4D.FinitePhysicalInteriorCover
import Poincare4D.PlumbingFrameTransport

/-! Actual ordered derivative frames retain their determinant and its sign
under every proved finite physical coordinate overlap. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteOrientationTransitions
open GlobalSelfPlumbing Function
open PlumbingFrameTransport (derivativeFrame frameSign)
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

theorem hasFDerivAt_transition_comp (sign : Fin n → Bool) (i j : ChartIndex n)
    (f : Plane → Ambient) (F : Plane →L[ℝ] Ambient) (x : Plane)
    (hf : HasFDerivAt f F x) :
    HasFDerivAt (transition sign i j ∘ f)
      ((transitionLinear sign i j).toContinuousLinearMap.comp F) x :=
  (hasFDerivAt_transition sign i j (f x)).comp x hf

theorem derivativeFrame_transition_comp (sign : Fin n → Bool) (i j : ChartIndex n)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y) :
    derivativeFrame (transition sign i j ∘ f) (transition sign i j ∘ g) x y =
      (transitionLinear sign i j).toContinuousLinearMap.comp (derivativeFrame f g x y) := by
  simp only [derivativeFrame, (hasFDerivAt_transition_comp sign i j f F x hf).fderiv,
    (hasFDerivAt_transition_comp sign i j g G y hg).fderiv, hf.fderiv, hg.fderiv]
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_add]

theorem det_derivativeFrame_transition_comp (sign : Fin n → Bool) (i j : ChartIndex n)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y) :
    (derivativeFrame (transition sign i j ∘ f) (transition sign i j ∘ g) x y).toLinearMap.det =
      (derivativeFrame f g x y).toLinearMap.det := by
  rw [derivativeFrame_transition_comp sign i j f g F G x y hf hg]
  change LinearMap.det ((transitionLinear sign i j).toLinearMap.comp
    (derivativeFrame f g x y).toLinearMap) = _
  rw [LinearMap.det_comp, det_transitionLinear, one_mul]

theorem frameSign_transition_comp (sign : Fin n → Bool) (i j : ChartIndex n)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y) :
    frameSign (derivativeFrame (transition sign i j ∘ f) (transition sign i j ∘ g) x y) =
      frameSign (derivativeFrame f g x y) := by
  simp only [frameSign, det_derivativeFrame_transition_comp sign i j f g F G x y hf hg]

/-- Both actual maps meet at the second chart coordinate, while their
ordered derivative determinant and sign retain their original values. -/
theorem actual_overlap_frames (sign : Fin n → Bool) (i j : ChartIndex n)
    (p : sourceSet i) (q : sourceSet j)
    (h : chartMap sign i p = chartMap sign j q)
    (f g : Plane → Ambient) (F G : Plane →L[ℝ] Ambient) (x y : Plane)
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G y)
    (hfx : f x = (p : Ambient)) (hgy : g y = (p : Ambient)) :
    (transition sign i j ∘ f) x = (q : Ambient) ∧
      (transition sign i j ∘ g) y = (q : Ambient) ∧
      (derivativeFrame (transition sign i j ∘ f) (transition sign i j ∘ g) x y).toLinearMap.det =
        (derivativeFrame f g x y).toLinearMap.det ∧
      frameSign (derivativeFrame (transition sign i j ∘ f) (transition sign i j ∘ g) x y) =
        frameSign (derivativeFrame f g x y) := by
  have he := chartMap_overlap_transition sign i j p q h
  refine ⟨?_, ?_, det_derivativeFrame_transition_comp sign i j f g F G x y hf hg,
    frameSign_transition_comp sign i j f g F G x y hf hg⟩
  · simpa only [Function.comp_apply, hfx] using he.symm
  · simpa only [Function.comp_apply, hgy] using he.symm

end Poincare4D.FiniteOrientationTransitions
