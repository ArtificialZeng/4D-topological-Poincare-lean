import IntegerTraceTarget
import IntegerPrescribedGeometry
import IntegerNativeBoundaryCore
import RectangleZeroCore
import BottomRatioExcision

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerOriginalEuler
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



open ActualIntegerGlobalInsertionSpec ActualIntegerFrequencyTwistPatch
open ActualIntegerFrequencyQuotient

open ActualIntegerNativeRatioTraces ActualIntegerNativeQuotientTransition ActualIntegerNativeBoundaryIndex
/-- Actual geometric adapter, not an assumed quotient or Euler certificate. -/
theorem actualPatch {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
    {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}
    (G : Input B' theta room τ ε η m U V D0 Vg) :
    ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m B'.beta :=
  ActualIntegerPrescribedSection.integerPatchDisk room G.fitting G.insertion G.same_map

/-- Original prescribed NEW-minus-OLD integer after the actual arbitrary integer
insertion. All inputs are explicit actual geometry/section identification and
relative coordinate matching; no winding change is assumed. -/
def integerOriginalEulerTarget : Prop :=
  ∀ (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε η : ℝ) (m : ℤ) (U : Set X)
    (V D0 Vg : Set ActualBoundaryTwistStrip.Plane)
    (G : Input B' theta room τ ε η m U V D0 Vg), 0<τ → τ<1 →
    ∀ (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (sigma : ActualBoundarySection B'.beta ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e)),
    (∀ z:Circle,sigma.value z=Submodule.Quotient.mk
      (transportedPrescribedLift B B' theta (circleFrontier e he z))) →
    ∀ D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) sigma,
    CoordinateAgreement G e he D D' →
    integerWinding D'.loop=integerWinding D.integer.loop+
      orientationSign (ActualIntegerNativeQuotientTransition.actualTransition (actualPatch G)
        D'.diskCoordinates D'.disk_baseSet D'.disk_linear originalCorner)*m
#print axioms integerOriginalEulerTarget
end Poincare4D.ActualIntegerOriginalEuler
