import UnitTwistTarget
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
theorem relative_euler_actual_transition
    {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
    {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
    {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (Dn : ActualIntegerFramingData B'.beta B'.smooth
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
      (insertedSigma G e he))
    (hm : RelativeCoordinateAgreement G e he D Dn)
    (P : PatchDisk room τ ε sg B'.beta) :
    integerWinding Dn.loop=integerWinding D.integer.loop-
      orientationSign (actualTransition P Dn.diskCoordinates Dn.disk_baseSet Dn.disk_linear
        (patchCenter τ G.tau_left G.tau_right))*modelIndex sg := by
  obtain ⟨L,hL,hvalue,hq,hwind⟩ := prescribedRelativeEulerTarget_holds
    B B' theta room τ ε sg U V G e he D Dn hm
  have heq : L=actualTransition P Dn.diskCoordinates Dn.disk_baseSet Dn.disk_linear := by
    funext q
    ext z
    obtain ⟨w,rfl⟩ := model_surjective sg q.val q.property.2.1 z
    exact (hvalue q w).symm.trans (actualTransition_value P Dn.diskCoordinates
      Dn.disk_baseSet Dn.disk_linear q w)
  simpa only [heq,patchCenter] using hwind

theorem actualUnitChoiceTarget_holds : actualUnitChoiceTarget (W:=W) (F:=F) (N:=N) := by
  intro B Bn theta room τ ε U V G e he D Dn hm k hk
  let P := fun sg=>geometryPatchDisk (G sg)
  let q := patchCenter τ (G false).tau_left (G false).tau_right
  obtain ⟨sg,hs⟩ := ActualTwoSignTransitionOrientation.original_two_sign_euler_direction_choice
    X r s O T Q S a b A γL γR E W F N B Bn theta room τ ε U V G e he D Dn hm P q k hk
  refine ⟨sg,?_⟩
  have hw := relative_euler_actual_transition (G sg) e he D (Dn sg) (hm sg) (P sg)
  change -(orientationSign (actualTransition (P sg) (Dn sg).diskCoordinates
    (Dn sg).disk_baseSet (Dn sg).disk_linear
    (patchCenter τ (G sg).tau_left (G sg).tau_right))*modelIndex sg)=k at hs
  omega

#print axioms relative_euler_actual_transition
#print axioms actualUnitChoiceTarget_holds
end Poincare4D.ActualOriginalPrescribedUnitTwist
