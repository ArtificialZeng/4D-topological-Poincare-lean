import CP3BasePositiveTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open ThreeStageSmoothAtlas

/-- Actual incoming junction/junction changes with positive full real determinant. -/
def incomingJunctionJunctionPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1) (j j' : Bool),
    positiveCompatOn (Incoming.jChart T v j) (Incoming.jChart T v j')

/-- All unchanged old junction charts of children of the SAME actual parent block. -/
def oldJunctionJunctionPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)
    (w w' : ChildOf T v) (j j' : Bool),
    positiveCompatOn (ThreeStageSmoothAtlas.jChart T w.1 j) (ThreeStageSmoothAtlas.jChart T w'.1 j')

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionJunctionPositiveCompatibilityTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionJunctionPositiveCompatibilityTarget
