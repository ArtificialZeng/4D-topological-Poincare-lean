import OriginalSupportedCrossReadyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedCrossCompatibility
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalSupportedCrossForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalSupportedCrossReady T hT w g →
      ActualOriginalSupportedOverlap.OriginalSupportedOverlapReady T hT w g

def originalSupportedCrossPairForgetTarget : Prop :=
  originalSupportedCrossPairTarget → ActualOriginalSupportedOverlap.originalSupportedOverlapPairTarget

end Poincare4D.ActualOriginalSupportedCrossCompatibility
#print axioms Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossForgetTarget
#print axioms Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairForgetTarget
