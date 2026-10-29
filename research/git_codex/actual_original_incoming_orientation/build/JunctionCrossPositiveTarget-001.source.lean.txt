import CrossParentPhysicalTarget
import OldJunctionParentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open ThreeStageSmoothAtlas

/-- All actual incoming junction/crossing overlaps, including depth zero, with BOTH positive physical transitions. -/
def incomingJunctionCrossPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)
    (D : Incoming.HalfCollarData T v) (j : Bool),
    positiveCompatOn (Incoming.jChart T v j) (Incoming.crossChart D) ∧
    positiveCompatOn (Incoming.crossChart D) (Incoming.jChart T v j)

/-- The SAME exact property for the unchanged old junction/crossing family appearing in saFamily. -/
def oldJunctionCrossPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 2)
    (D : HalfCollarData T v) (j : Bool),
    positiveCompatOn (ThreeStageSmoothAtlas.jChart T v j) (ThreeStageSmoothAtlas.crossChart D) ∧
    positiveCompatOn (ThreeStageSmoothAtlas.crossChart D) (ThreeStageSmoothAtlas.jChart T v j)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionCrossPositiveCompatibilityTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionCrossPositiveCompatibilityTarget
