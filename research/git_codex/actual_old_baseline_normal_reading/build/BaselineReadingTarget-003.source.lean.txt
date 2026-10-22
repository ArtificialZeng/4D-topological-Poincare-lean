import NativeContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOldBaselineNormalReading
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


def baselineBase {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V) (q : rectangle) :
    ActualWholeWhitneyBoundarySection.complexLens :=
  ⟨sourcePoint τ ε q.val,G.source_mem q.val q.property⟩

def baselinePush {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V) (q : rectangle) :
    ActualBoundaryTwistStrip.Four→L[ℝ] TangentSpace JFour (B.beta (sourcePoint τ ε q.val)) :=
  (tangentSpaceCast JFour (nativeBaseline room τ ε q.val)
    (B.beta (sourcePoint τ ε q.val))).toContinuousLinearMap.comp
      ((mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline q.val))).comp
        (ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four))

def baselineValue {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta) (q : rectangle) : ℂ :=
  (D.integer.diskCoordinates ⟨baselineBase G q, Submodule.Quotient.mk (baselinePush G q ClosedBoundaryTwistPatch.e1)⟩).2

/-- The SAME original old disk, actual original coordinates, and full literal rectangle.
No nonzero, continuity, derivative identification or coordinate-success input is added. -/
def oldBaselineNormalReadingTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta),
    ∃ A0 : C(rectangle,Punctured), ∀ q, (A0 q).val=baselineValue G e he D q

end Poincare4D.ActualOldBaselineNormalReading
