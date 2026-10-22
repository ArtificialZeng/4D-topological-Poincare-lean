import IntegerEulerTarget
import IntegerTraceReading
import BaselineZeroTarget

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
open ActualOldBaselineZeroWinding ActualOriginalBoundaryRatioExcision

/-- Actual assembly, with the one separately-owned trace producer explicit. -/
theorem integerOriginalEuler_of_traces
    (htrace : integerNativeRatioTraceTarget (B:=B)) : integerOriginalEulerTarget (B:=B) := by
  intro B' theta room τ ε η m U V D0 Vg G h0 h1 e he D sigma hsigma D' hmatch
  let P := actualPatch G
  obtain ⟨b,hb,c,hc,hwind⟩ := integerNativeBoundaryIndexTarget_holds
    room τ ε m B'.beta P D'.diskCoordinates D'.disk_baseSet D'.disk_linear h0 h1
  obtain ⟨ell,rho,ha,hbtime,hell,hrho,hleft,hright,hbottom,hsides,hupper,hlower⟩ :=
    htrace B' theta room τ ε η m U V D0 Vg G e he D sigma hsigma D' hmatch
  have hexc := bottomRatioExcisionTarget_holds τ ε h0 h1 G.fitting.1 ha hbtime b hb
    ell rho (loopQuotient D'.loop D.integer.loop) hleft hright hbottom hsides hupper hlower
  let old : C(RectangleRadialExcision.rectangle,Punctured) :=
    (oldReadingCM G e he D).comp complexToPlane
  have hquot : rho.comp ⟨b,b.continuous⟩=loopQuotient c (old.comp (rectangleBoundary b)) := by
    ext z
    change (rho (b z)).val=(c z).val/((old.comp (rectangleBoundary b)) z).val
    rw [hrho,hc]
    rfl
  have hz : integerWinding (old.comp (rectangleBoundary b))=0 := winding_extension_zero old _
  rw [hquot,loopRatioWindingTarget_holds.2.1 c (old.comp (rectangleBoundary b)),hz,sub_zero] at hexc
  have hdifference := loopRatioWindingTarget_holds.2.1 D'.loop D.integer.loop
  change integerWinding D'.loop=integerWinding D.integer.loop+
    orientationSign (ActualIntegerNativeQuotientTransition.actualTransition P
      D'.diskCoordinates D'.disk_baseSet D'.disk_linear originalCorner)*m
  rw [hwind,neg_mul,neg_neg,hdifference] at hexc
  omega
#print axioms integerOriginalEuler_of_traces
end Poincare4D.ActualIntegerOriginalEuler
