/-! Lead-written statements of the findings of LEAD-R18-F-C (round 18, attack of the Row 10 frame R4.5), in the
lead's own words — the SAME statements as for LEAD-R18-F-N wherever both sessions made the finding. Each is proved by
the worker's officially built constant and nothing else. Same opens as the worker's modules. -/

namespace Poincare4D.R10X
set_option autoImplicit false

section LeadCheckCF
open Set Metric Topology Filter Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 (Stage ClosedCollar)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- the pinched tower is an inhabitant of the frame's own type of the binder `F` -/
noncomputable example (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := pinchedRepairedFramedTower Q
/-- verdict CF = FALSE: the leaf `CF`, read for every `F` of the frame's type, fails on every tree -/
example (Q : LevelTree) :
    ¬ ∀ F : RepairedFramedTower (Stage Q 5) Q, Nonempty (ClosedFrameLeafR45 F) :=
  fun h => (h (pinchedRepairedFramedTower Q)).elim (pinchedRepairedFramedTower_closedFrame_empty Q).false
/-- and the frozen conclusion of Row 10 fails on that tower -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (pinchedRepairedFramedTower Q).base hQ :=
  pinchedRepairedFramedTower_row10Target_false Q hQ
end LeadCheckCF

section LeadCheckJ
open Set Metric Topology Filter Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos bandRadius)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (Stage blockIn rootMark ClosedCollar RootTorus standardMark
  fullParameter blockBoundary openSeams physicalBoundary)
open FiniteCorrectedOuterMark (markingTwist markingTwist_norm)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- verdict Chain = FALSE: the frozen conclusion of Row 10 fails on the canonical framed tower of EVERY nonterminal tree -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (canonicalRepairedFramedTower Q).base hQ :=
  canonical_row10Target_false Q hQ
/-- EVERY closed frame of the canonical tower meets the physical boundary off the root mark -/
example (Q : LevelTree) (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q)) :
    ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5) :=
  canonical_closedFrame_extra_boundary_point Q CF
/-- verdict J = FALSE on the frame's own canonical tower: empty for EVERY closed frame, every `P`, every `U` -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q)
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) (canonicalRepairedFramedTower Q) hQ CF) :=
  canonical_repairedBallIteration_empty Q hQ CF P U
end LeadCheckJ

section LeadCheckBind
open Set Metric Topology Filter Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (SBDefiningData)
open JointAssociation (OrderedAssociation)
open ActualBetaDesignR4 (BetaPresentationR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- verdict Bind = FALSE: in the telescope of the frame, the leaf `Bind` read for every meeting choice `M` is false as
soon as one meeting choice exists (a meeting choice with a thinner collar has no binding) -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ¬ ∀ M' : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      Nonempty (letI := M'.metric;
        R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J)) := by
  intro h
  obtain ⟨M', hM'⟩ := exists_narrowed_meeting_on_repairedPlacement_empty U CF J O M
  exact (h M').elim hM'.false
end LeadCheckBind

section LeadCheckProbes
open Set Metric Topology Filter Function
open scoped OnePoint ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open JointAssociation (unary OrderedAssociation startDepth)
open PlacementContractR3 (SBDefiningData GeometricTower physicalBoundary lowerSpine)
open ActualBetaDesignR4 (BetaPresentationR4 betaSphereMapR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- conclusion check: the conclusion of the EARLIER corrected frame (four spines, the one the master frame reads)
implies the conclusion of R4.1–R4.5 (three spines) — the frame R4.5 concludes the WEAKER statement -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : Corrected.FramedTower N Q}
    {hQ : NoTerminalVertices Q} (h : Corrected.row10Target F hQ) : R41.row10Target F hQ :=
  row10Target_of_corrected_row10Target h
/-- SURVIVES evidence for `B8`: the residual does not depend on the chosen sphere chart of the source -/
example {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)
    (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere) (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s₁ t ↔ SphereResidualOn B s₂ t :=
  sphereResidualOn_iff_of_other_chart B s₁ s₂ t
end LeadCheckProbes

section LeadCheckRepairs
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree rootVertex rootVertex_unique)
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)
open PlacementContractR3 (Stage blockIn rootMark rootOpen ClosedCollar RootTorus standardMark
  collarRestriction fullParameter physicalBoundary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

/-- the PROPOSED repaired type of `F` is inhabited on every tree (a proposal: the lead decides) -/
noncomputable example (Q : LevelTree) : CollaredFramedTowerR2 (Stage Q 5) Q := taperedCollaredFramedTowerR2 Q
end LeadCheckRepairs

end Poincare4D.R10X

#print axioms Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty
#print axioms Poincare4D.R10X.canonical_repairedBallIteration_empty
#print axioms Poincare4D.R10X.canonical_row10Target_false
#print axioms Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty
#print axioms Poincare4D.R10X.row10Target_of_named_leaves_R2
