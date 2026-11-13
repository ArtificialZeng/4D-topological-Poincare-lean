import ControlledSBPlacementTargetR3
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower ThreadingContract

/-- Required only by consumers whose finite tower is the historical raw Stage. -/
structure RawStageComparison (Q : LevelTree) where
  e : Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5
  root_eq : ∀ a, e (rootMark Q 5 a) = Consumers.rootAttaching Q 5 a

def rawStageComparisonTarget : Prop := ∀ Q : LevelTree, Nonempty (RawStageComparison Q)

/-- Exact whole retained-pair/root comparison needed by raw candidate pair consumers. -/
structure RawCassonComparison {T : LevelTree} (D : SBDefiningData T) where
  e : CoreCassonTarget.CandidateCassonSpace T ≃ₜ D.Retained
  root_eq : ∀ a, (e (CoreCassonTarget.attachingMap T a)).val = D.openAttaching a

def rawCassonComparisonTarget {T : LevelTree} (D : SBDefiningData T) : Prop :=
  Nonempty (RawCassonComparison D)

/-- Caller equation on the same selected collar and raw tower bridge. -/
def FrameAgreement {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) (B : RawStageComparison Q) (C : AdmissibleCollar Q F.cut) : Prop :=
  ∀ x : OpenCollar Q F.cut,
    F.tower.e (B.e (C.closedFrame (collarRestriction Q C.closedCut F.cut C.closedCut_lt x))) = F.frame x
end Poincare4D.PlacementContractR3
