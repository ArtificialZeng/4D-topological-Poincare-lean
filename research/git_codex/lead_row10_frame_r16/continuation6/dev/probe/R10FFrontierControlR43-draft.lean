import R10FNegativeRootR43
import R10FProtectedEngulfingR43

noncomputable section
set_option autoImplicit false

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open R41 R42

def protectedEngulfing {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    RelativeEngulfingLeaf P :=
  (relativeEngulfing_with_interior_balls P U).choose

theorem protectedEngulfing_balls {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    EngulfingBallsInInterior (protectedEngulfing U) :=
  (relativeEngulfing_with_interior_balls P U).choose_spec

theorem frontierControl_iff_initial_ball_boundary {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) (C : IterationControl I) :
    FrontierControlLeaf I ↔ InitialBallBoundaryLeaf I :=
  ⟨fun h => (host_boundary_iff_balls I).1 h.host_boundary,
    frontierControl_of_negative_and_initial_balls I C (negativeRootExposure I)⟩

theorem frontierControl_of_interior_engulfing {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (H : EngulfingBallsInInterior E)
    (I : IterationData P E Q hQ) (C : IterationControl I) : FrontierControlLeaf I :=
  (frontierControl_iff_initial_ball_boundary I C).2 (initialBallBoundary_of_interior_balls H I)

theorem frontierControl_of_protected_engulfing {Q : LevelTree}
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P)
    (J : FiniteBallIterationLeaf P (protectedEngulfing U) Q hQ) :
    FrontierControlLeaf J.selected :=
  frontierControl_of_interior_engulfing (protectedEngulfing_balls U) J.selected J.selected_control

end Poincare4D.R10F.R43
