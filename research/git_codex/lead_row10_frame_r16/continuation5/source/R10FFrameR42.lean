import R10FFrameCoreR42
import R10FBetaSepR42
import R10FGapBoundaryR42
import R10FResidualLeavesR42

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R41
open R10F (MeetingChoice)
open R10F.Corrected (FramedTower)

/-- The remaining leaves for the actual corrected-stage request. Every
subsequent selection uses the same compact source and prescribed cut. -/
theorem row10Target_of_named_leaves {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q} (F : FramedTower N Q)
    (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (J : FiniteBallIterationLeaf P E Q hQ)
    (Bdry : FrontierControlLeaf J.selected) (Charts : RegularReadLeaf J.selected) :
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
      (Gaps : letI := M.metric; GapAvoidsPositiveLeaf M.meeting)
      (SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
      (B8 : letI := M.metric; SphereResidualOn M.meeting.B SphereSource.chart
        (targetOnPlacement S₅₁.source S₅₁.defining_actual (R41.MarkedLiftLeaf.mark S₅₁ L)
          (R41.MarkedLiftLeaf.lift S₅₁ L) M.meeting Bind (geometryOfProperSep M.meeting.B
            ((proper_iff_avoids_positive M.meeting S₅₁.defining_actual).2 Gaps)
            (sep_of_meeting M.meeting)))),
      R41.row10Target F hQ := by
  intro S₅₁ L O S B Fork M Frontier Bind Gaps SphereSource B8
  letI := M.metric
  let A := R41.MarkedLiftLeaf.mark S₅₁ L
  let K := R41.MarkedLiftLeaf.lift S₅₁ L
  let g := geometryOfProperSep M.meeting.B
    ((proper_iff_avoids_positive M.meeting S₅₁.defining_actual).2 Gaps)
    (sep_of_meeting M.meeting)
  have hB8 := sphereControl_of_residue S₅₁.source S₅₁.defining_actual A K
    M.meeting Bind g SphereSource B8
  exact ⟨S₅₁,A,K,relativeStandard_of_sphere S₅₁ A K M.meeting Bind g SphereSource hB8⟩

end Poincare4D.R10F.R42
