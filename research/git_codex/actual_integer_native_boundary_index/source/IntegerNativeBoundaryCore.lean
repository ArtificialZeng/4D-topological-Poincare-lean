import IntegerNativeBoundaryTarget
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

theorem integerNativeBoundaryIndexTarget_holds : integerNativeBoundaryIndexTarget (B:=B) := by
  intro room τ ε m d G e he hlin h0 h1
  obtain ⟨b,hb,hmodels⟩ := integerWholeBoundaryIndexTarget_holds τ h0 h1
  obtain ⟨cm,hm,hw⟩ := hmodels m
  let L := actualTransition G e he hlin
  have hc : Continuous (fun p : ClosedBoundaryTwistPatch.rectangle × ℂ => L p.1 p.2) :=
    actualTransition_continuous G e he hlin
  let c := varyingLinearLoop L hc (boundaryBase b) cm
  refine ⟨b,hb,c,?_,?_⟩
  · intro z
    change L (boundaryBase b z) (cm z).val=nativeValue G e (boundaryBase b z) ClosedBoundaryTwistPatch.e1
    rw [hm z]
    exact (actualTransition_value G e he hlin (boundaryBase b z) ClosedBoundaryTwistPatch.e1).symm
  · have hv := varyingLinearLoop_winding L hc originalCorner (boundaryBase b) cm
    rw [hw] at hv
    change integerWinding (varyingLinearLoop L hc (boundaryBase b) cm)=_
    rw [hv]
    ring
#print axioms integerNativeBoundaryIndexTarget_holds
end Poincare4D.ActualIntegerNativeBoundaryIndex
