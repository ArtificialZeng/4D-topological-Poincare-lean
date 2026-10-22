import IntegerNativeTarget
import InverseContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerNativeQuotientTransition
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




/-- The actual integer model uses the frozen explicit right inverse, including m=0. -/
theorem model_right_inverse (m : ℤ) (q : ActualBoundaryTwistStrip.Plane) (hv : 0≤q.2) (z : ℂ) :
    multiReading m q (multiRightInverse m q z)=z :=
  DFunLike.congr_fun (ActualIntegerFrequencyQuotient.multi_right_inverse m q hv) z

theorem model_kernel (m : ℤ) (q : ActualBoundaryTwistStrip.Plane) (hv : 0≤q.2) :
    (multiReading m q).ker=(fderiv ℝ (multiPatch m) q).range :=
  ActualIntegerFrequencyQuotient.multiReading_kernel m q hv

theorem modelLift_continuous (m : ℤ) :
    Continuous (fun q : rectangle=>multiRightInverse m q.val) :=
  (ActualIntegerFrequencyQuotient.multiRightInverse_continuous m).comp_continuous
    continuous_subtype_val (fun q=>q.property)

end Poincare4D.ActualIntegerNativeQuotientTransition
