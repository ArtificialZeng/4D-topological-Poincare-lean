import R10FFrameR45
import R10FJointR45
import R10FNonVacuityR45

#print Poincare4D.FiniteChildOuterCollar.collarOutside
#print Poincare4D.R10F.R43.stage_interior_normal_lt
#check @Poincare4D.FiniteChildOuterCollar.collar_zero
#check @Poincare4D.R10F.Corrected.Model.correctedAnnulus

section TestA
open Set Metric Topology Poincare4D
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open PlacementContractR3
open R10F.Corrected.Model

-- Check how correctedAnnulus maps a point with ‖z.2‖ = normalRadius and ‖z.1‖ < R
#check @Poincare4D.FiniteKinkPlumbing.outsideInclusion
#check @Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
#print Poincare4D.FiniteCorrectedOuterMark.markingTwist
#print Poincare4D.FiniteChildOuterCollar.collarOutside_apply
end TestA
