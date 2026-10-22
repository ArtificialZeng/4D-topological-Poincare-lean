import IntegerNativeMain
import IntegerWholeBoundaryConsumer
import RectangleTransitionHomotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerNativeBoundaryIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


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




open ActualIntegerNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction
open ActualIntegerWholeBoundaryIndex ActualNativePatchBoundaryIndex

/-- Fixed old boundary base, shared across all integer frequencies. -/
def originalCorner : ClosedBoundaryTwistPatch.rectangle := ⟨(0,0),by norm_num [ClosedBoundaryTwistPatch.rectangle]⟩

/-- Actual native quotient and arbitrary given total normal coordinates.
The input G contains literal geometric identities only, no index success. -/
def integerNativeBoundaryIndexTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (τ ε : ℝ) (m : ℤ)
    (d : ℂ→X) (G : PatchDisk room τ ε m d)
    (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he:e.baseSet=univ) (hlin:e.IsLinear ℝ),
    0<τ → τ<1 →
    ∃ b:Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
      (∀ z,(b z).val=RectangleRadialExcision.boundaryPoint τ z) ∧
      ∃ c:C(Circle,Punctured),
        (∀ z,(c z).val=nativeValue G e (boundaryBase b z) ClosedBoundaryTwistPatch.e1) ∧
        integerWinding c= -(orientationSign (actualTransition G e he hlin originalCorner))*m
end Poincare4D.ActualIntegerNativeBoundaryIndex
