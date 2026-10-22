import IntegerFrequencyBoundaryMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch

/-- Literal expansion of BOTH frozen raw targets; no successful coordinate,
rank, kernel, right inverse, homotopy or boundary assertion is an input. -/
theorem integer_frequency_expanded_raw_consumer :
  (∀ m : ℤ,
  (∀ q ∈ ClosedBoundaryTwistPatch.rectangle,
    0 < lengthV m q ∧ 0 < lengthV m q + dCoeff m q ∧
    (multiReading m q).ker = (fderiv ℝ (multiPatch m) q).range ∧
    (multiReading m q).comp (multiRightInverse m q) = ContinuousLinearMap.id ℝ ℂ ∧
    ∃ E : MultiQ m q ≃L[ℝ] ℂ,
      ∀ w : Four, E (Submodule.Quotient.mk w) = multiReading m q w) ∧
  ContinuousOn (multiReading m) ClosedBoundaryTwistPatch.rectangle ∧
  ContinuousOn (multiRightInverse m) ClosedBoundaryTwistPatch.rectangle) ∧
  (∀ m : ℤ,
  (∀ u : ℝ, 0 < bottomDenominator m u ∧
    multiReading m (u,0) ClosedBoundaryTwistPatch.e1 = bottomReading m u ∧
    bottomReading m u ≠ 0) ∧
  (∀ v ∈ Icc (0 : ℝ) 2,
    multiReading m (0,v) ClosedBoundaryTwistPatch.e1 = -Complex.I ∧
    multiReading m (1,v) ClosedBoundaryTwistPatch.e1 = -Complex.I) ∧
  (∀ u ∈ Icc (0 : ℝ) 1,
    multiReading m (u,2) ClosedBoundaryTwistPatch.e1 = -Complex.I) ∧
  (∀ q ∈ frontier ClosedBoundaryTwistPatch.rectangle,
    multiReading m q ClosedBoundaryTwistPatch.e1 ≠ 0)) := integerFrequencyFullQuotientTarget_holds

end Poincare4D.ActualIntegerFrequencyQuotient
