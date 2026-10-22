import IntegerFrequencyFinal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem exact_raw_target_consumer : integerFrequencyPatchTarget := integerFrequencyPatchTarget_holds

theorem expanded_literal_raw_consumer :
(  (multiPatch 0 = ClosedBoundaryTwistPatch.straightBaseline) ∧
  (multiPatch 1 = ClosedBoundaryTwistPatch.completePatch) ∧
  ∀ m : ℤ,
    ContDiff ℝ ∞ (multiPatch m) ∧
    (∀ q, Injective (fderiv ℝ (multiPatch m) q)) ∧
    InjOn (multiPatch m) {q | 0 ≤ q.2} ∧
    EqOn (multiPatch m) ClosedBoundaryTwistPatch.straightBaseline
      {q | q.1 < 1/4 ∨ 3/4 < q.1 ∨ 1 < q.2} ∧
    (∀ q, 0 ≤ q.2 → multiPatch m q ≠ ClosedBoundaryTwistPatch.straightBaseline q →
      q ∈ ClosedBoundaryTwistPatch.supportContainer) ∧
    (∀ u, multiPatch m (u,0) = ![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ (multiPatch m) (u,0) (a,0) = ![a,0,0,0]) ∧
    (∀ u, fderiv ℝ (multiPatch m) (u,0) (0,1) =
      ![0,Real.sin (angle_m m u),Real.cos (angle_m m u),-Real.sin (angle_m m u)/2]) ∧
    IsEmbedding (fun q : ClosedBoundaryTwistPatch.rectangle => multiPatch m q)) ∧
(  ∀ m : ℤ,
    (∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 2 →
      (multiPatch m (u,v) ∈ sheet ↔
        v = 0 ∨ (v = 1/2 ∧ Real.sin (angle_m m u) = 1))) ∧
    (addedSource m).Finite ∧
    (addedSource m =
      {q | q ∈ ClosedBoundaryTwistPatch.rectangle ∧
        q.2 = 1/2 ∧ Real.sin (angle_m m q.1) = 1}) ∧
    (∀ q ∈ addedSource m,
      m ≠ 0 ∧ 1/4 < q.1 ∧ q.1 < 3/4 ∧ 0 < deriv flatTime q.1 ∧
      multiPatch m q = ![q.1,1/2,0,0] ∧
      (∀ a b, fderiv ℝ (multiSheetReading m) q (a,b) =
        (-Real.pi*(m:ℝ)*deriv flatTime q.1*a,
          Real.pi*(m:ℝ)*deriv flatTime q.1*a/2+b/2)) ∧
      Bijective (fderiv ℝ (multiSheetReading m) q))) := by
  exact integerFrequencyPatchTarget_holds
#print axioms exact_raw_target_consumer
#print axioms expanded_literal_raw_consumer
end Poincare4D.ActualIntegerFrequencyTwistPatch
