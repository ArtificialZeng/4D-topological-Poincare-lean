import R10FProperProofR44

/-!
R4.4 terminal assembly on the protected-engulfing route: closes Leaf #12
(`BareGapCompactLeaf M.meeting`) unconditionally via `bareGapCompact_of_meeting`,
reducing open own leaves from 14 to 13 (plus the external Row 8 leaf `B8`).
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R41 R42 R43
open R10F (MeetingChoice)
open R10F.Corrected (FramedTower)

/-- Updated protected-engulfing assembly with `BareGapCompactLeaf` eliminated
(13 own open leaves + 1 external Row 8 leaf `B8`). -/
theorem row10Target_of_protected_engulfing_leaves_R44 {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q} (F : FramedTower N Q)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ)
    (Charts : RegularReadLeaf J.selected) :
    let Bdry := frontierControl_of_protected_engulfing U J
    let S₅₁ : R41.SourceChoice Q hQ :=
      R41.sourceOfLeaves J Bdry (regularChart_of_regular_read J.selected Charts)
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
      (SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
      (B8 : letI := M.metric; SphereResidualOn M.meeting.B SphereSource.chart
        (targetOnPlacement S₅₁.source S₅₁.defining_actual (R41.MarkedLiftLeaf.mark S₅₁ L)
          (R41.MarkedLiftLeaf.lift S₅₁ L) M.meeting Bind (geometryOfProperSep M.meeting.B
            (proper_of_meeting M.meeting S₅₁.defining_actual)
            (sep_of_meeting M.meeting)))),
      R41.row10Target F hQ := by
  intro Bdry S₅₁ L O S B Fork M Frontier Bind SphereSource B8
  letI := M.metric
  exact R43.row10Target_of_protected_engulfing_leaves F P U J Charts
    L O S B Fork M Frontier Bind (bareGapCompact_of_meeting M.meeting S₅₁.defining_actual)
    SphereSource B8

end Poincare4D.R10F.R44
