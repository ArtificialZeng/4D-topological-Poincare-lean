import R10FCollarLiftR45

/-!
# R4.5 Terminal Reduction (`Poincare4D.R10F.R45`)

Gate root `row10Target_of_named_leaves_R45`: reduces the frozen Row 10 target
`R41.row10Target F.base hQ` to the 8 cleaned R4.5 own open leaves (plus the
external Row 8 leaf `P : PlacementFamilyLeaf`), consuming
`R44.bareGapCompact_of_meeting` / `R44.proper_of_meeting` directly.

Ledger comparison vs R4.4:
- R4.4 own open leaves: 13
- Dead binders removed: 4 (`S`, `B`, `Fork`, `_Frontier`)
- Statements repaired: 2 (`J` via `RepairedBallControl`, `L`/`F` via `RepairedFramedTower` + order fix `CF` before `J`)
- Smoothness leaf relocated: 1 (`Charts` moved into `SmoothIterationDataR45`; regular-chart readout proved via `smooth_regular_of_smooth_iteration`)
- R4.5 own open leaves: 8 (`CF`, `U`, `J`, `O`, `M`, `Bind`, `SphereSource`, `B8`) + 1 external Row 8 (`P`).
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R41 R42 R43 R44
open R10F (MeetingChoice)

/-- The canonical placement built from `CF` and the repaired iteration `J`. -/
def placementOfRepairedIterationR45 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : RepairedFramedTower N Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) (CF : ClosedFrameLeafR45 F)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    R10F.Corrected.Placement F.base (sourceOfRepairedIterationR45 U J).source.defining.Retained :=
  let S₅₁ := sourceOfRepairedIterationR45 U J
  let L := markedLift_of_repaired_iteration_R45 U CF J
  placementOf (MarkedLiftLeaf.mark S₅₁ L) S₅₁.source (MarkedLiftLeaf.lift S₅₁ L)

/-- The canonical α-induced target sphere homeomorphism built from `U, CF, J, M, Bind`
using `R44.proper_of_meeting` and `R42.sep_of_meeting`. -/
def targetOnRepairedPlacementR45 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : RepairedFramedTower N Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) (CF : ClosedFrameLeafR45 F)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    {O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree}
    (M : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining)
    (Bind : letI := M.metric; R41.FullCollarBinding M.meeting (placementOfRepairedIterationR45 U CF J)) :
    letI := M.metric
    M.meeting.B.SphereQuotient ≃ₜ DiagramSphere :=
  letI := M.metric
  let S₅₁ := sourceOfRepairedIterationR45 U J
  let L := markedLift_of_repaired_iteration_R45 U CF J
  targetOnPlacement S₅₁.source S₅₁.defining_actual
    (MarkedLiftLeaf.mark S₅₁ L) (MarkedLiftLeaf.lift S₅₁ L) M.meeting Bind
    (geometryOfProperSep M.meeting.B
      (proper_of_meeting M.meeting S₅₁.defining_actual)
      (sep_of_meeting M.meeting))

/-- T2 GATE ROOT: Row 10 reduction from the 8 R4.5 own open leaves
(`CF, U, J, O, M, Bind, SphereSource, B8`) and the external Row 8 leaf `P`
to the exact frozen conclusion `R41.row10Target F.base hQ`. -/
theorem row10Target_of_named_leaves_R45 {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : NoTerminalVertices Q} (F : RepairedFramedTower N Q)
    (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    let S₅₁ : R41.SourceChoice Q hQ := sourceOfRepairedIterationR45 U J
    let p := placementOfRepairedIterationR45 U CF J
    ∀ (O : OrderedAssociation S₅₁.source.tree)
      (M : MeetingChoice O S₅₁.source.defining)
      (Bind : letI := M.metric; R41.FullCollarBinding M.meeting p)
      (SphereSource : letI := M.metric; SphereSourceLeaf M.meeting.B S₅₁.defining_actual)
      (B8 : letI := M.metric; SphereResidualOn M.meeting.B SphereSource.chart
        (targetOnRepairedPlacementR45 U CF J M Bind)),
      R41.row10Target F.base hQ := by
  intro S₅₁ p O M Bind SphereSource B8
  letI := M.metric
  let L := markedLift_of_repaired_iteration_R45 U CF J
  let A := MarkedLiftLeaf.mark S₅₁ L
  let K := MarkedLiftLeaf.lift S₅₁ L
  let g := geometryOfProperSep M.meeting.B
    (proper_of_meeting M.meeting S₅₁.defining_actual)
    (sep_of_meeting M.meeting)
  have hB8 := sphereControl_of_residue S₅₁.source S₅₁.defining_actual A K
    M.meeting Bind g SphereSource B8
  exact ⟨S₅₁, A, K, relativeStandard_of_sphere S₅₁ A K M.meeting Bind g SphereSource hB8⟩

end Poincare4D.R10F.R45
