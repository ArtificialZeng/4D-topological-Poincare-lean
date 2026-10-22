import BottomPrescribedCoordinates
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

include D' in
theorem old_loop_bottom_value (u : unitInterval) (z : Circle)
    (hz : circleFrontier e he z=lowerFrontier ⟨time τ ε ((u:ℝ),0),G.bottom_time u⟩) :
    (D.integer.loop z).val=(theta.sign/ε) • baselineValue G e he D (bottomRectanglePoint u) := by
  rw [(whole_loop_values G e he D D' z).1,hz,prescribed_bottom_vector G u,bottom_base G u]
  change (D.integer.diskCoordinates ⟨baselineBase G (bottomRectanglePoint u),
    (theta.sign/ε) • (Submodule.Quotient.mk (baselinePush G (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1) :
      DiskNormalQuotient B.beta (baselineBase G (bottomRectanglePoint u)))⟩).2=_
  exact quotient_coordinates_smul B.beta ActualWholeWhitneyBoundarySection.complexLens
    D.integer.diskCoordinates D.integer.disk_baseSet D.integer.disk_linear _ _ _

include D in
theorem new_loop_bottom_value (u : unitInterval) (z : Circle)
    (hz : circleFrontier e he z=lowerFrontier ⟨time τ ε ((u:ℝ),0),G.bottom_time u⟩) :
    (D'.loop z).val=(theta.sign/ε) • nativeReading G D' (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 := by
  rw [(whole_loop_values G e he D D' z).2]
  unfold transportedPrescribedLift
  rw [hz,prescribed_bottom_vector G u,bottom_base G u,map_smul]
  change (D'.diskCoordinates ⟨baselineBase G (bottomRectanglePoint u),
    (theta.sign/ε) • (Submodule.Quotient.mk
      (tangentSpaceCast JFour (B.beta (sourcePoint τ ε ((u:ℝ),0)))
        (B'.beta (sourcePoint τ ε ((u:ℝ),0)))
        (baselinePush G (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1)) :
      DiskNormalQuotient B'.beta (baselineBase G (bottomRectanglePoint u)))⟩).2=_
  rw [quotient_coordinates_smul B'.beta ActualWholeWhitneyBoundarySection.complexLens
    D'.diskCoordinates D'.disk_baseSet D'.disk_linear]
  unfold nativeReading
  simp only [bottomRectanglePoint]
  rw [ActualNativeTwistFitting.patch_bottom sg (u:ℝ)]
  rfl

theorem whole_ratio_bottom (u : unitInterval) (z : Circle)
    (hz : circleFrontier e he z=lowerFrontier ⟨time τ ε ((u:ℝ),0),G.bottom_time u⟩) :
    loopQuotient D'.loop D.integer.loop z=nativeBottomRatio G e he D D' u := by
  apply Subtype.ext
  change (D'.loop z).val/(D.integer.loop z).val=_
  rw [new_loop_bottom_value G e he D D' u z hz,old_loop_bottom_value G e he D D' u z hz]
  rw [nativeBottomRatio_value]
  simp only [Algebra.smul_def]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (bottom_scalar_nonzero G))
end Poincare4D.ActualNativeBoundaryRatioTraces
