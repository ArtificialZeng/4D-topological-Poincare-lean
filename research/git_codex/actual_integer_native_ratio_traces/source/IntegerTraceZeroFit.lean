import IntegerTraceTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerNativeRatioTraces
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

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε η : ℝ} {m : ℤ} {U : Set X}
  {V D0 Vg : Set ActualBoundaryTwistStrip.Plane}

theorem zeroFitting (G : Input B' theta room τ ε η m U V D0 Vg) :
    multiFittingLaws room U τ ε 0 V := by
  refine ⟨G.fitting.1,G.fitting.2.1,G.fitting.2.2.1,G.fitting.2.2.2.1,?_,G.fitting.2.2.2.2.2⟩
  intro q hq
  have h := G.fitting.2.2.2.2.1 q hq
  simpa only [integerFrequencyGeometryTarget_holds.1,multiNative,nativeBaseline] using
    (show affine τ ε (straightBaseline q)∈room.chart.source ∧
      affine τ ε (straightBaseline q)∈room.chart.source ∧ nativeBaseline room τ ε q∈U ∧
      nativeBaseline room τ ε q∈U from ⟨h.1,h.1,h.2.2.1,h.2.2.1⟩)

theorem zeroInsertion (G : Input B' theta room τ ε η m U V D0 Vg) :
    multiInsertionLaws room U τ ε η 0 V D0 (multiPlateau η D0) := by
  apply ActualIntegerGlobalInsertion.actual_multi_insertion_laws room 0 (zeroFitting G)
    G.insertion.1 G.insertion.2.1 G.insertion.2.2.1 G.insertion.2.2.2.1 G.insertion.2.2.2.2.1
  intro q hq
  have h := G.fitting.2.2.2.2.1 q (G.insertion.2.2.2.2.1 hq)
  simpa only [multiCut,integerFrequencyGeometryTarget_holds.1,sub_self,smul_zero,add_zero]
    using (show affine τ ε (straightBaseline q)∈room.chart.source ∧
      room.chart (affine τ ε (straightBaseline q))∈U from ⟨h.1,h.2.2.1⟩)

theorem zeroReplacement (G : Input B' theta room τ ε η m U V D0 Vg) :
    B.beta=multiReplacement room τ ε η D0 0 :=
  (ActualIntegerGlobalInsertion.multi_replacement_zero room G.fitting.1
    G.fitting.2.2.2.1 G.insertion.2.2.2.2.1).symm

#print axioms zeroInsertion

end Poincare4D.ActualIntegerNativeRatioTraces
