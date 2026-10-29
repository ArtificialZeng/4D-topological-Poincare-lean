import OriginalKFootReadyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootProductIsotopy
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalKFootForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1),OriginalKFootReady T hT w g →
      ActualNativeCellCollapse.OriginalCellCrossReady T hT w g

def originalKFootPairForgetTarget : Prop :=
  originalKFootPairTarget → ActualNativeCellCollapse.originalCellCrossPairTarget

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.originalKFootForgetTarget
#print axioms Poincare4D.ActualFootProductIsotopy.originalKFootPairForgetTarget
