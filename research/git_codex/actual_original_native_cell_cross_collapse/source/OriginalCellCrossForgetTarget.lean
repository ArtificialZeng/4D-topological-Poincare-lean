import OriginalCellCrossTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCellCollapse
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalCellCrossForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1),OriginalCellCrossReady T hT w g →
      ActualNativeNormalLinearization.OriginalNativeLinearizationReady T hT w g

def originalCellCrossPairForgetTarget : Prop :=
  originalCellCrossPairTarget → ActualNativeNormalLinearization.originalNativeLinearizationPairTarget

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.originalCellCrossForgetTarget
#print axioms Poincare4D.ActualNativeCellCollapse.originalCellCrossPairForgetTarget
