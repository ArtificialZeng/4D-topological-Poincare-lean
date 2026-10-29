import OriginalSupportedOverlapReadyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedOverlap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalSupportedOverlapForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalSupportedOverlapReady T hT w g →
      ActualOriginalFiniteSupportedKIsotopy.OriginalSupportedKReady T hT w g

def originalSupportedOverlapPairForgetTarget : Prop :=
  originalSupportedOverlapPairTarget → ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairTarget

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapForgetTarget
#print axioms Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairForgetTarget
