import OriginalWholeImageSDRReadyTarget
import DifferentialGeometry.Topology.Manifold.Orientation

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (JFour)

/-- Orientation of the literal original incoming-layer atlas. No orientability,
FullLevel comparison, or successful orientation premise is accepted. -/
def originalIncomingOrientationTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    Nonempty (DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget
