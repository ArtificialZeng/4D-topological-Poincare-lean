import R10FFrameR42
import R10FNegativeRootR43
import R10FProtectedEngulfingR43
import R10FProperFromBareR43

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R41 R42
open R10F (MeetingChoice)
open R10F.Corrected (FramedTower)

def protectedEngulfing {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    RelativeEngulfingLeaf P :=
  (relativeEngulfing_with_interior_balls P U).choose

theorem protectedEngulfing_balls {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    EngulfingBallsInInterior (protectedEngulfing U) :=
  (relativeEngulfing_with_interior_balls P U).choose_spec

theorem frontierControl_iff_initial_ball_boundary {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) (C : IterationControl I) :
    FrontierControlLeaf I ↔ InitialBallBoundaryLeaf I :=
  ⟨fun h => (host_boundary_iff_balls I).1 h.host_boundary,
    frontierControl_of_negative_and_initial_balls I C (negativeRootExposure I)⟩

theorem frontierControl_of_interior_engulfing {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (H : EngulfingBallsInInterior E)
    (I : IterationData P E Q hQ) (C : IterationControl I) : FrontierControlLeaf I :=
  (frontierControl_iff_initial_ball_boundary I C).2 (initialBallBoundary_of_interior_balls H I)

theorem frontierControl_of_protected_engulfing {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P)
    (J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ) :
    FrontierControlLeaf J.selected :=
  frontierControl_of_interior_engulfing (protectedEngulfing_balls U) J.selected J.selected_control

theorem gapAvoidsPositive_iff_bareGap_compact {T : LevelTree} {O : OrderedAssociation T}
    {D : PlacementContractR3.SBDefiningData T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (Dactual : R10F.DefinesActual D) :
    GapAvoidsPositiveLeaf M ↔ BareGapCompactLeaf M :=
  (proper_iff_avoids_positive M Dactual).symm.trans (proper_iff_bareGap_compact M Dactual)

/-- The protected chart route fixes the construction of the engulfing family.
It supplies the frontier proof on the actual corrected stage from the selected
finite iteration. -/
theorem row10Target_of_protected_engulfing_leaves {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q} (F : FramedTower N Q)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ)
    (Charts : RegularReadLeaf J.selected) :
    let Bdry := frontierControl_of_protected_engulfing U J
    let S₅₁ : R41.SourceChoice Q hQ := R41.sourceOfLeaves J Bdry (regularChart_of_regular_read J.selected Charts)
    ∀ (L : R41.MarkedLiftLeaf F S₅₁)
      (O : OrderedAssociation S₅₁.source.tree)
      (S : R41.MarkedSiblingFamily O)
      (B : R41.BranchChartFamily O S₅₁.source.defining)
      (Fork : R41.ForkExtensionFamily S B)
      (M : MeetingChoice O S₅₁.source.defining)
      (_Frontier : letI := M.metric;
        R41.BranchBinding (R41.geometry_of_siblings_and_forks Fork) M.meeting)
      (Bind : letI := M.metric;
        R41.FullCollarBinding M.meeting (R41.placementOf (R41.MarkedLiftLeaf.mark S₅₁ L) S₅₁.source
          (R41.MarkedLiftLeaf.lift S₅₁ L)))
      (Gaps : letI := M.metric; BareGapCompactLeaf M.meeting)
      (SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
      (B8 : letI := M.metric; SphereResidualOn M.meeting.B SphereSource.chart
        (targetOnPlacement S₅₁.source S₅₁.defining_actual (R41.MarkedLiftLeaf.mark S₅₁ L)
          (R41.MarkedLiftLeaf.lift S₅₁ L) M.meeting Bind (geometryOfProperSep M.meeting.B
            ((proper_iff_bareGap_compact M.meeting S₅₁.defining_actual).2 Gaps)
            (sep_of_meeting M.meeting)))),
      R41.row10Target F hQ := by
  intro Bdry S₅₁ L O S B Fork M Frontier Bind Gaps SphereSource B8
  letI := M.metric
  have hGaps := (gapAvoidsPositive_iff_bareGap_compact M.meeting S₅₁.defining_actual).2 Gaps
  exact R42.row10Target_of_named_leaves F P (protectedEngulfing U) J Bdry Charts
    L O S B Fork M Frontier Bind hGaps SphereSource B8

end Poincare4D.R10F.R43
