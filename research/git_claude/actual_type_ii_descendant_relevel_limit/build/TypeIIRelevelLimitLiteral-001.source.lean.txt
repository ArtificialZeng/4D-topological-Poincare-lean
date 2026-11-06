import TypeIIRelevelLimitBase
import TypeIIRelevelLimitFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: the complete literal contract (module Literal)

The full literal is the base consumer, with `StageInv` unfolded definitionally at depth `0` and at every depth `j`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric Filter Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The complete literal contract** (frozen `relevelLimitFullLiteralTarget`). -/
theorem relevelLimitFullLiteral_holds : relevelLimitFullLiteralTarget := by
  intro T D w e ε hε
  exact relevelLimitBase_holds T D w e ε hε

end Poincare4D.ActualTypeIIRelevelStep
