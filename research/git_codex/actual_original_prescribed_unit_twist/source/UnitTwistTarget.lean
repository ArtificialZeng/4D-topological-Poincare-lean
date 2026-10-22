import PrescribedEulerMain
import TwoSignConsumer
import GeometryNeighborhoodTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalPrescribedUnitTwist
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




open ActualNativeRatioTraceSpec ActualOldBaselineZeroWinding ActualNativePatchBoundaryIndex
open ActualPrescribedRelativeEulerAssembly ActualNativeBoundaryRatioTraces
/-- SAME actual old source and both actual modifications: a real chosen sign
changes the prescribed integer by either requested unit. No integer equality or
chosen orientation is accepted as an input. Original G production is separately assembled. -/
def actualUnitChoiceTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (Bn : Bool→InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (Dn : ∀ sg,ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
      (insertedSigma (G sg) e he)),
    (∀ sg,RelativeCoordinateAgreement (G sg) e he D (Dn sg)) →
    ∀ k : ℤ,k=1 ∨ k= -1 →
      ∃ sg : Bool,integerWinding (Dn sg).loop=integerWinding D.integer.loop+k

#print axioms actualUnitChoiceTarget
end Poincare4D.ActualOriginalPrescribedUnitTwist
