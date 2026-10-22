import NativeRatioTraceFinal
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

/-- Actual ambient-source open gluing germ, including every side vertex. -/
theorem gluing_side_germ (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) (hs : q.val.1=0 ∨ q.val.1=1 ∨ q.val.2=2) :
    B'.beta =ᶠ[𝓝 (sourcePoint τ ε q.val)] B.beta := by
  apply G.outside_germ _ (G.source_mem _ q.property)
  rw [sourcePoint_patchInterior_iff G.fitting.1]
  rcases hs with h|h|h <;> rw [h] <;> norm_num

/-- Genuine derivative agreement with its actual old-to-new base transport. -/
theorem gluing_side_derivative (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : rectangle) (hs : q.val.1=0 ∨ q.val.1=1 ∨ q.val.2=2) :
    mfderiv IPlane JFour B'.beta (sourcePoint τ ε q.val)=
      (tangentSpaceCast JFour (B.beta (sourcePoint τ ε q.val))
        (B'.beta (sourcePoint τ ε q.val)) :
        TangentSpace JFour (B.beta (sourcePoint τ ε q.val)) →L[ℝ]
        TangentSpace JFour (B'.beta (sourcePoint τ ε q.val))) ∘L
          mfderiv IPlane JFour B.beta (sourcePoint τ ε q.val) :=
  (gluing_side_germ G q hs).mfderiv_eq
end Poincare4D.ActualNativeBoundaryRatioTraces
