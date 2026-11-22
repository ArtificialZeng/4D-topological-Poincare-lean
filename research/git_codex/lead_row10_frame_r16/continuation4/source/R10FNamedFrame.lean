import R10FNamedInputs
import R10FSourceFromPlacements
import R10FAssociationAssembly
import R10FThreadingR41

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R10F (MeetingChoice SphereChoice)
open R10F.Corrected (FramedTower)

/-- The remaining leaves for the actual corrected-stage request. Every
subsequent selection uses the same compact source and prescribed cut. -/
theorem row10Target_of_named_leaves {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q} (F : FramedTower N Q)
    (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (J : FiniteBallIterationLeaf P E Q hQ)
    (Bdry : FrontierControlLeaf J.selected) (Charts : RegularChartLeaf J.selected) :
    let S₅₁ : SourceChoice Q hQ := sourceOfLeaves J Bdry Charts
    ∀ (L : MarkedLiftLeaf F S₅₁)
      (O : OrderedAssociation S₅₁.source.tree)
      (S : MarkedSiblingFamily O)
      (B : BranchChartFamily O S₅₁.source.defining)
      (Fork : ForkExtensionFamily S B)
      (M : MeetingChoice O S₅₁.source.defining)
      (_Frontier : letI := M.metric;
        BranchBinding (geometry_of_siblings_and_forks Fork) M.meeting)
      (_Diagonal : letI := M.metric; M.meeting.upperDiagonalControlTarget)
      (_Bind : letI := M.metric;
        FullCollarBinding M.meeting (placementOf (MarkedLiftLeaf.mark S₅₁ L) S₅₁.source
          (MarkedLiftLeaf.lift S₅₁ L)))
      (_Sep : letI := M.metric; betaCollarSeparationTargetR4 M.meeting.B)
      (_Proper : letI := M.metric; IsProperMap M.meeting.B.q)
      (_Sphere : letI := M.metric; SphereChoice M.meeting.B),
      row10Target F hQ := by
  intro S₅₁ L O S B Fork M Frontier Diagonal Bind Sep Proper Sphere
  let A := MarkedLiftLeaf.mark S₅₁ L
  let K := MarkedLiftLeaf.lift S₅₁ L
  let G := associationChoice_of_siblings_and_forks S₅₁.source O S B Fork
  have W : Leaves F hQ := {
    source := S₅₁
    markedStage := A
    lift := K
    association := G
    design := M
    branchFrontier := Frontier
    upperDiagonal := Diagonal
    fullCollar := Bind
    betaSeparation := Sep
    betaProper := Proper
    sphere := Sphere }
  exact row10Target_of_leaves W

end Poincare4D.R10F.R41
