import OriginalFiniteCenters
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms

/-- Exact expanded analytic consumer. It is deliberately separate from the OPEN finite
reflected-room target; it introduces no successful map or orientation input. -/
theorem raw_actual_strip_consumer :
    (∀ z ∈ sourceStrip, stripInv (stripF z) = z) ∧
    (∀ w ∈ targetStrip, stripF (stripInv w) = w) ∧
    ContDiffOn ℝ ∞ stripF sourceStrip ∧ ContDiffOn ℝ ∞ stripInv targetStrip ∧
    (stripPartialDiffeomorph.source = sourceStrip) ∧
    (stripPartialDiffeomorph.target = targetStrip) ∧
    (∀ z ∈ sourceStrip, HasFDerivAt stripF (stripDerivative z) z) ∧
    (∀ z ∈ sourceStrip, (fderiv ℝ stripF z).det = -8 / Real.sqrt (lensQ z.re)) ∧
    (∀ R : ℝ, 0 < R → ∀ z ∈ sourceStrip,
      (fderiv ℝ (fun w => R • stripF w) z).det = -8 * R ^ 2 / Real.sqrt (lensQ z.re)) ∧
    (∀ p R (hR : 0 < R), p ∈ sourceStrip →
      (fderiv ℝ (euclideanStripChart p R (ne_of_gt hR)) 0).det < 0) ∧
    (∀ c r, euclideanCoordinates '' Metric.closedBall c r =
      Metric.closedBall (euclideanCoordinates c) r) := by
  exact ⟨fun _ => strip_left_inverse, fun _ => strip_right_inverse,
    stripF_smooth, stripInv_smooth, rfl, rfl, fun _ => hasFDerivAt_stripF,
    fun _ => strip_fderiv_det, fun R _ _ => scaled_strip_fderiv_det R,
    fun p R hR hp => euclidean_chart_det_negative p R hR hp,
    euclideanCoordinates_closedBall⟩
end Poincare4D.ActualOriginalLensRoundRooms
