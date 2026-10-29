import CP3BasePositiveTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation

/-- Positive physical transitions for the SAME complete actual original incoming family.
No successful transition/orientation/cover hypothesis is added. -/
def incomingPositivePhysicalChangesTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1),
    ActualLocalFamilyNativeOrientation.PositivePhysicalChanges (ThreeStageSmoothAtlas.Incoming.fMap T v)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget
