import C3NegPieceCoverTarget
/-! Diagnostic only (not a receipt): do the consumer's ambient instances resolve for the original `ieSet`? -/
open Poincare4D FiniteBranchingPlumbingTower ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open scoped Manifold ContDiff
example (T : LevelTree) (w : Vertex T 2) : T2Space (ieSet T (T.children 1 w).1) := inferInstance
example (T : LevelTree) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    IsManifold ManifoldRelativeImmersion.JFour ∞ (ieSet T (T.children 1 w).1) :=
  lIsManifold (ieFamily T (T.children 1 w).1)
