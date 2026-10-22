import MovingCornerCoefficients
import LiteralAnchorValues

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

open ActualSmoothNormalTrivialization

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}

theorem zero_anchor_source_inverse (side : Bool) (t : unitInterval) (ht : (t:ℝ)≤endpointRoom E/8)
    (q : CornerRoom E) (hq : (q:ℝ)=(t:ℝ)) :
    (physicalEdge side t).val∈zeroPatch E.edges.F.width ∧
      sourceCornerHomeoZero.symm (physicalEdge side t).val=cornerAxis side q := by
  have hs : cornerAxis side q∈openSquare (E.edges.F.width/16) := by
    have hp := endpointRoom_lt_eighth E
    cases side <;> constructor <;> constructor <;>
      dsimp [cornerAxis] <;>
      linarith [q.property.1,hq,E.edges.F.width_pos]
  have hδ : E.edges.F.width/16≤(1/8:ℝ) := by linarith [E.edges.F.width_small]
  have hpoly : cornerSourceZero (cornerAxis side q)=(physicalEdge side t).val := by
    cases side <;> apply Prod.ext <;>
      simp [cornerSourceZero,cornerAxis,physicalEdge,lowerFrontier,upperFrontier,
        lensDiam,lensUpper,WholeWhitneyCollar.diam,upper,hq]
  constructor
  · exact ⟨cornerAxis side q,hs,hpoly⟩
  · rw [←hpoly,←sourceCornerHomeoZero_eq hδ hs,sourceCornerHomeoZero.symm_apply_apply]

/-- ACTUAL smooth coefficient germ at every retained zero corner point,
for BOTH incident edges and SAME B'/G/theta/D' coordinates. -/
theorem zero_anchor_coefficient
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (side : Bool) (t : unitInterval) (ht : (t:ℝ)≤endpointRoom E/8) :
    ContMDiffAt IPlane IPlane ∞
      (originalCoefficient D'.coordinates (zeroSourceField E B'.beta))
      (frontierBase (physicalEdge side t)) ∧
    originalCoefficient D'.coordinates (zeroSourceField E B'.beta)
      (frontierBase (physicalEdge side t))=
        (D'.diskCoordinates ⟨frontierBase (physicalEdge side t),
          Submodule.Quotient.mk (transportedPrescribedLift B B' theta (physicalEdge side t))⟩).2 := by
  obtain ⟨q,hq,hv⟩ := prescribed_zero_anchor G side t ht
  obtain ⟨hp,hi⟩ := zero_anchor_source_inverse side t ht q hq
  constructor
  · apply zero_corner_coefficient_smoothAt G D' _ (frontierBase _).property
    · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using B.frontier_K (physicalEdge side t).property
    · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hp
  · rw [originalCoefficient_disk_value G D']
    have hi' : sourceCornerHomeoZero.symm (planeCoordinates (frontierBase (physicalEdge side t)).val)=
        cornerAxis side q := by
      simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hi
    have hvec : zeroSourceField E B'.beta (frontierBase (physicalEdge side t))=
        transportedPrescribedLift B B' theta (physicalEdge side t) := by
      unfold zeroSourceField
      rw [hi']
      exact hv.symm
    rw [hvec]

theorem one_anchor_source_inverse (side : Bool) (t : unitInterval) (ht : 1-endpointRoom E/8≤(t:ℝ))
    (q : CornerRoom E) (hq : (q:ℝ)=1-(t:ℝ)) :
    (physicalEdge side t).val∈onePatch E.edges.F.width ∧
      sourceCornerHomeoOne.symm (physicalEdge side t).val=cornerAxis side q := by
  have hs : cornerAxis side q∈openSquare (E.edges.F.width/16) := by
    have hp := endpointRoom_lt_eighth E
    cases side <;> constructor <;> constructor <;>
      dsimp [cornerAxis] <;>
      linarith [q.property.1,hq,E.edges.F.width_pos]
  have hδ : E.edges.F.width/16≤(1/8:ℝ) := by linarith [E.edges.F.width_small]
  have hpoly : cornerSourceOne (cornerAxis side q)=(physicalEdge side t).val := by
    cases side <;> apply Prod.ext <;>
      simp [cornerSourceOne,cornerAxis,physicalEdge,lowerFrontier,upperFrontier,
        lensDiam,lensUpper,WholeWhitneyCollar.diam,upper,hq]; ring
  constructor
  · exact ⟨cornerAxis side q,hs,hpoly⟩
  · rw [←hpoly,←sourceCornerHomeoOne_eq hδ hs,sourceCornerHomeoOne.symm_apply_apply]

/-- ACTUAL smooth coefficient germ at every retained one corner point,
for BOTH incident edges and SAME B'/G/theta/D' coordinates. -/
theorem one_anchor_coefficient
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (side : Bool) (t : unitInterval) (ht : 1-endpointRoom E/8≤(t:ℝ)) :
    ContMDiffAt IPlane IPlane ∞
      (originalCoefficient D'.coordinates (oneSourceField E B'.beta))
      (frontierBase (physicalEdge side t)) ∧
    originalCoefficient D'.coordinates (oneSourceField E B'.beta)
      (frontierBase (physicalEdge side t))=
        (D'.diskCoordinates ⟨frontierBase (physicalEdge side t),
          Submodule.Quotient.mk (transportedPrescribedLift B B' theta (physicalEdge side t))⟩).2 := by
  obtain ⟨q,hq,hv⟩ := prescribed_one_anchor G side t ht
  obtain ⟨hp,hi⟩ := one_anchor_source_inverse side t ht q hq
  constructor
  · apply one_corner_coefficient_smoothAt G D' _ (frontierBase _).property
    · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using B.frontier_K (physicalEdge side t).property
    · simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hp
  · rw [originalCoefficient_disk_value G D']
    have hi' : sourceCornerHomeoOne.symm (planeCoordinates (frontierBase (physicalEdge side t)).val)=
        cornerAxis side q := by
      simpa only [frontierBase,planeCoordinates.apply_symm_apply] using hi
    have hvec : oneSourceField E B'.beta (frontierBase (physicalEdge side t))=
        transportedPrescribedLift B B' theta (physicalEdge side t) := by
      unfold oneSourceField
      rw [hi']
      exact hv.symm
    rw [hvec]
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
