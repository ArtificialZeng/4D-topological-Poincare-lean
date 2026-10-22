import RawRatioTraceConsumers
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

/-- Actual scalar excision with BOTH original native quotient coordinates expanded. -/
theorem actual_native_ratio_scalar_literal
    (B' : InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (sg : Bool)
    (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (hmatch : RelativeCoordinateAgreement G e he D D')
    (b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle)
    (hb : ∀ z,(b z).val=RectangleRadialExcision.boundaryPoint τ z) :
    ∃ rho : C(frontier RectangleRadialExcision.rectangle,Punctured),
      (∀ q,(rho q).val=
        (D'.diskCoordinates ⟨⟨sourcePoint τ ε (frontierRectanglePoint q).val,G.source_mem (frontierRectanglePoint q).val (frontierRectanglePoint q).property⟩,
          Submodule.Quotient.mk (tangentSpaceCast JFour
            (room.chart (affine τ ε (patch sg (frontierRectanglePoint q).val))) (B'.beta (sourcePoint τ ε (frontierRectanglePoint q).val))
            (mfderiv sourceModel JFour room.chart (affine τ ε (patch sg (frontierRectanglePoint q).val))
              (ε • ClosedBoundaryTwistPatch.e1)))⟩).2 /
        (D.integer.diskCoordinates ⟨⟨sourcePoint τ ε (frontierRectanglePoint q).val,G.source_mem (frontierRectanglePoint q).val (frontierRectanglePoint q).property⟩,
          Submodule.Quotient.mk (tangentSpaceCast JFour
            (room.chart (affine τ ε (straightBaseline (frontierRectanglePoint q).val))) (B.beta (sourcePoint τ ε (frontierRectanglePoint q).val))
            (mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline (frontierRectanglePoint q).val))
              (ε • ClosedBoundaryTwistPatch.e1)))⟩).2) ∧
      integerWinding (loopQuotient D'.loop D.integer.loop)=
        -integerWinding (rho.comp ⟨b,b.continuous⟩) := by
  exact actual_native_ratio_scalar_excision B' theta room τ ε sg U V G e he D D' hmatch b hb
end Poincare4D.ActualNativeBoundaryRatioTraces
