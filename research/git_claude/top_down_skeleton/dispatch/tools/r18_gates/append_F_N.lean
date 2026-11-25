/-! Lead-written statements of the findings of LEAD-R18-F-N (round 18, attack of the Row 10 frame R4.5), in the
lead's own words. Each is proved by the worker's officially built constant and nothing else, so the kernel confirms that
the constant says what the verdict says. Same opens as the worker's modules, so that names resolve as in them. -/

namespace Poincare4D.R10X
set_option autoImplicit false

section LeadCheckCF
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open R10F.R44 (RepairedFramedTower)
open R10F.R45 (ClosedFrameLeafR45)

/-- the pinched tower is an inhabitant of the frame's own type of the binder `F` -/
noncomputable example (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := pinchedRepairedFramedTower Q
/-- verdict CF = FALSE: the leaf `CF`, read for every `F` of the frame's type, fails on every tree -/
example (Q : LevelTree) :
    ¬ ∀ F : RepairedFramedTower (Stage Q 5) Q, Nonempty (ClosedFrameLeafR45 F) :=
  fun h => (h (pinchedRepairedFramedTower Q)).elim (cf_false_on_pinched Q).false
end LeadCheckCF

section LeadCheckCollar
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3
open JointAssociation (unary)
open R4NonVacuity (unary_nonterminal)
open R10F.Corrected (MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- verdict Chain = FALSE: the frozen conclusion of Row 10 fails on the canonical framed tower of EVERY nonterminal tree -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R10F.R41.row10Target (canonicalRepairedFramedTower Q).base hQ :=
  (canonical_closedFrame_breaks_J_and_target Q hQ).2.2.2
/-- its reason: no marked stage choice exists on the canonical framed tower -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    IsEmpty (MarkedStageChoice (canonicalRepairedFramedTower Q).base) :=
  (canonical_closedFrame_breaks_J_and_target Q hQ).2.2.1
/-- verdict J = EMPTY HERE: on the canonical `(F, CF)` — the witnesses of the frame's own non-vacuity and joint-chain
theorems — the leaf `J` is empty for every `P` and `U` -/
example (Q : LevelTree) (hQ : NoTerminalVertices Q) (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) (canonicalRepairedFramedTower Q) hQ
      (closedFrameOnCorrectedStage Q (outerRadius (rootKinks Q) / 2)
        (half_pos (outerRadius_pos _)) (half_lt_self (outerRadius_pos _)))) :=
  (canonical_closedFrame_breaks_J_and_target Q hQ).2.1 P U
/-- the general mechanism: a closed frame that meets the physical boundary off the root mark leaves no `J` -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} (hQ : NoTerminalVertices Q)
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (hhit : ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :=
  j_empty_of_boundary_hit hQ F CF hhit P U
end LeadCheckCollar

section LeadCheckO
open Set Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open JointAssociation (OrderedAssociation startDepth)
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- verdict O = TRIVIAL: an ordered association exists on every nonterminal tree, with no geometric input -/
example (T : LevelTree) (hT : NoTerminalVertices T) : Nonempty (OrderedAssociation T) :=
  o_trivial_every_nonterminal T hT
/-- hence the leaf `O` exactly as it stands in the telescope of `row10Target_of_named_leaves_R45` holds outright -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    Nonempty (OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree) :=
  o_trivial_every_nonterminal _ (sourceOfRepairedIterationR45 U J).source.defining.infinite
end LeadCheckO

section LeadCheckBind
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (SBDefiningData)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R10F.Corrected (FramedTower MarkedStageChoice)
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- verdict Bind = EMPTY HERE: in the telescope of the frame, the leaf `Bind` read for every meeting choice `M` is
false as soon as one meeting choice exists (a meeting choice with a thinner collar has no binding) -/
example {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : R10F.MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ¬ ∀ M' : R10F.MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      Nonempty (letI := M'.metric;
        R10F.R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J)) := by
  intro h
  obtain ⟨M', hM'⟩ := bind_empty_in_r45_telescope F CF P U J O M
  exact (h M').elim hM'.false
end LeadCheckBind

section LeadCheckRepairs
open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 PlacementContractR4
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- the PROPOSED repaired type of `F` is inhabited on every tree (a proposal: the lead decides) -/
noncomputable example (Q : LevelTree) : InteriorFramedTowerR46 (Stage Q 5) Q := taperedFramedTowerR46 Q
/-- the proposed interior-contact closed frame on it -/
noncomputable example (Q : LevelTree) : InteriorClosedFrameR46 (taperedFramedTowerR46 Q).toRepaired :=
  taperedInteriorClosedFrame Q
end LeadCheckRepairs

end Poincare4D.R10X

#print axioms Poincare4D.R10X.cf_false_on_pinched
#print axioms Poincare4D.R10X.canonical_closedFrame_breaks_J_and_target
#print axioms Poincare4D.R10X.o_trivial_every_nonterminal
#print axioms Poincare4D.R10X.bind_empty_in_r45_telescope
#print axioms Poincare4D.R10X.row10Target_of_repaired_leaves_R46
