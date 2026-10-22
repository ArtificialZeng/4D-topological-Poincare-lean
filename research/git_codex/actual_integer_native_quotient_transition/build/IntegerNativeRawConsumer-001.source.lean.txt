import IntegerNativeMain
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




/-- Literal expanded frozen original telescope, with arbitrary e and only true
PatchDisk geometry as input; no successful quotient/comparison/inverse premise. -/
theorem integer_native_expanded_raw_consumer :
∀ (room : NativeRoom A E W F N B) (τ ε : ℝ) (m : ℤ)
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (_hr : ∀ z∈complexLens, Injective (mfderiv IPlane JFour d z))
    (_hi : ∀ z∈complexLens, JFour.IsInteriorPoint (d z))
    (G : PatchDisk room τ ε m d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (_he : e.baseSet=univ) (_hlin : e.IsLinear ℝ), ∃ L : rectangle→(ℂ ≃L[ℝ]ℂ),
      Continuous (fun p : rectangle × ℂ =>L p.1 p.2) ∧
      Continuous (fun p : rectangle × ℂ =>(L p.1).symm p.2) ∧
      (∀ q w, nativeValue G e q w=L q (multiReading m q.val w)) ∧
      (∀ q, orientationSign (L q)=1 ∨ orientationSign (L q)= -1) := integerNativeQuotientTransitionTarget_holds
end Poincare4D.ActualIntegerNativeQuotientTransition
