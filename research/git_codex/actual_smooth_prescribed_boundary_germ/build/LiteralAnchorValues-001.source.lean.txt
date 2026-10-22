import OriginalCornerFields
import AnchorSupportGerms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}

def physicalEdge (side : Bool) (t : unitInterval) : Frontier :=
  if side then upperFrontier t else lowerFrontier t

/-- SAME G and theta: both incident corner branches restrict ONE original
smooth two-variable corner field, with the actual ambient base transport. -/
theorem prescribed_zero_anchor (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (side : Bool) (t : unitInterval) (ht : (t:ℝ)≤endpointRoom E/8) :
    ∃ q : CornerRoom E,(q:ℝ)=(t:ℝ) ∧
      transportedPrescribedLift B B' theta (physicalEdge side t)=
        tangentSpaceCast JFour (E.edges.F.C₀.map (cornerAxis side q))
          (B'.beta (frontierBase (physicalEdge side t)))
          (originalZeroField E (cornerAxis side q)) := by
  obtain ⟨q,hq,hcurve⟩ := edgeCurve_zero_corner E theta.sign side t
    (by linarith [endpointRoom_pos E])
  refine ⟨q,hq,?_⟩
  unfold transportedPrescribedLift
  rw [G.literal_old]
  unfold actualFrontierLift
  cases side
  · rw [show physicalEdge false t=lowerFrontier t from rfl,frontierNativeCurve_lower,hcurve]
    rfl
  · rw [show physicalEdge true t=upperFrontier t from rfl,frontierNativeCurve_upper,hcurve]
    rfl

theorem prescribed_one_anchor (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (side : Bool) (t : unitInterval) (ht : 1-endpointRoom E/8≤(t:ℝ)) :
    ∃ q : CornerRoom E,(q:ℝ)=1-(t:ℝ) ∧
      transportedPrescribedLift B B' theta (physicalEdge side t)=
        tangentSpaceCast JFour (E.edges.F.C₁.map (cornerAxis side q))
          (B'.beta (frontierBase (physicalEdge side t)))
          (originalOneField E (cornerAxis side q)) := by
  obtain ⟨q,hq,hcurve⟩ := edgeCurve_one_corner E theta.sign side t
    (by linarith [endpointRoom_pos E])
  refine ⟨q,hq,?_⟩
  unfold transportedPrescribedLift
  rw [G.literal_old]
  unfold actualFrontierLift
  cases side
  · rw [show physicalEdge false t=lowerFrontier t from rfl,frontierNativeCurve_lower,hcurve]
    rfl
  · rw [show physicalEdge true t=upperFrontier t from rfl,frontierNativeCurve_upper,hcurve]
    rfl

theorem prescribed_middle_anchor (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (side : Bool) (t : unitInterval) (h0 : endpointRoom E≤(t:ℝ)) (h1 : (t:ℝ)≤1-endpointRoom E) :
    transportedPrescribedLift B B' theta (physicalEdge side t)=
      tangentSpaceCast JFour (edgeBase E side t)
        (B'.beta (frontierBase (physicalEdge side t))) (middleNative E theta.sign side t) := by
  unfold transportedPrescribedLift
  rw [G.literal_old]
  unfold actualFrontierLift
  cases side
  · rw [show physicalEdge false t=lowerFrontier t from rfl,frontierNativeCurve_lower,
      edgeCurve_middle E theta.sign false t h0 h1]
    rfl
  · rw [show physicalEdge true t=upperFrontier t from rfl,frontierNativeCurve_upper,
      edgeCurve_middle E theta.sign true t h0 h1]
    rfl
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
