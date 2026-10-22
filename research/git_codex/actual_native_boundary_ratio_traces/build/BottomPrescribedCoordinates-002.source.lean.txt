import WholeLoopCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeBoundaryRatioTraces
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
open ActualOldBaselineNormalReading ActualNativeQuotientTransition
open ActualTwistWholeBoundaryIndex ActualLoopRatioWinding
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




open ActualNativeRatioTraceSpec

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
  {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))

theorem bottom_base (u : unitInterval) :
    frontierBase (lowerFrontier ⟨time τ ε ((u:ℝ),0),G.bottom_time u⟩)=
      baselineBase G (bottomRectanglePoint u) := by
  apply Subtype.ext
  simp [frontierBase,lowerFrontier,lensDiam,WholeWhitneyCollar.diam,
    baselineBase,sourcePoint,oldSource,lowerRibbonSource,bottomRectanglePoint]

theorem prescribed_bottom_vector (u : unitInterval) :
    theta.lift (lowerFrontier ⟨time τ ε ((u:ℝ),0),G.bottom_time u⟩)=
      (theta.sign/ε) • baselinePush G (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 := by
  rw [G.bottom_lift u]
  change tangentSpaceCast JFour _ _ (theta.sign •
      mfderiv sourceModel JFour room.chart _ ClosedBoundaryTwistPatch.e1)=
    (theta.sign/ε) • tangentSpaceCast JFour _ _
      (mfderiv sourceModel JFour room.chart _ (ε • ClosedBoundaryTwistPatch.e1))
  simp only [map_smul,smul_smul,div_mul_cancel₀ theta.sign G.fitting.1.ne']
  rfl

include G in
theorem bottom_scalar_nonzero : theta.sign/ε≠0 := by
  apply div_ne_zero _ G.fitting.1.ne'
  rcases theta.sign_unit with h|h <;> rw [h] <;> norm_num

end Poincare4D.ActualNativeBoundaryRatioTraces
