import IntegerNativeContinuity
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




/-- The produced transition is genuinely GL(2,R), with nonzero determinant. -/
theorem actualTransition_det_ne_zero {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) :
    LinearMap.det (actualTransition G e he hlin q : ℂ→ₗ[ℝ]ℂ)≠0 :=
  ActualFramingCoordinateNaturality.real_det_ne_zero (actualTransition G e he hlin q)

/-- Exact frozen target, all integer frequencies and ANY supplied actual total
real-linear normal trivialization. Inverse continuity is derived, not input. -/
theorem integerNativeQuotientTransitionTarget_holds :
    integerNativeQuotientTransitionTarget (B:=B) := by
  intro room τ ε m d hd hr hi G e he hlin
  refine ⟨actualTransition G e he hlin,actualTransition_continuous G e he hlin,
    ActualNativeQuotientTransition.inverse_family_continuous _
      (actualTransition_continuous G e he hlin),actualTransition_value G e he hlin,?_⟩
  intro q
  unfold orientationSign
  split_ifs <;> simp
end Poincare4D.ActualIntegerNativeQuotientTransition
