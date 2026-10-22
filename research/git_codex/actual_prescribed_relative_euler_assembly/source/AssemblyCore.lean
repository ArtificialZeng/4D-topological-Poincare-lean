import AssemblyTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedRelativeEulerAssembly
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
/-- Assembly on the actual original source. The two native geometric producers
remain explicit until their independently implemented theorems are supplied. -/
theorem originalEulerAssemblyTarget_holds :
    originalEulerAssemblyTarget (W:=W) (F:=F) (N:=N) := by
  intro hpatch htrace B B' theta room τ ε sg U V G e he D D' hmatch
  obtain ⟨P⟩ := hpatch B B' theta room τ ε sg U V G
  obtain ⟨L,hLdef,hL,hLinv,hvalue,b,hb,hm,c,hc,hwind⟩ :=
    nativeBoundaryLaws_holds room τ ε sg B'.beta P
      D'.diskCoordinates D'.disk_baseSet D'.disk_linear
      G.tau_left G.tau_right G.tau_flat G.tau_derivative
  obtain ⟨rho,hrho,hexcision⟩ := trace_supplies_original_scalar_excision htrace
    ActualOriginalBoundaryRatioExcision.bottomRatioExcisionTarget_holds
    B' theta room τ ε sg U V G e he D D' hmatch b hb
  have hquot : rho.comp ⟨b,b.continuous⟩ =
      loopQuotient c ((oldComplexBaseline G e he D).comp (rectangleBoundary b)) := by
    ext z
    change (rho (b z)).val = (c z).val / _
    rw [hrho,hc]
    rfl
  have hzero := (nativeBaselineZeroTarget_holds B B' theta room τ ε sg U V G e he D b).2 c
  have hdifference := loopRatioWindingTarget_holds.2.1 D'.loop D.integer.loop
  rw [hquot,hzero] at hexcision
  refine ⟨L,hL,?_,(patchCenter τ G.tau_left G.tau_right).property,?_⟩
  · intro q w
    exact hvalue q w
  · change integerWinding D'.loop=integerWinding D.integer.loop-
      orientationSign (L (patchCenter τ G.tau_left G.tau_right))*modelIndex sg
    omega

#print axioms originalEulerAssemblyTarget_holds
end Poincare4D.ActualPrescribedRelativeEulerAssembly
