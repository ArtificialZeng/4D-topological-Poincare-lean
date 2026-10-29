import OriginalSupportedKReadyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSupportedKIsotopy
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalSupportedKForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalSupportedKReady T hT w g →
      ActualFootProductIsotopy.OriginalKFootReady T hT w g

def originalSupportedKPairForgetTarget : Prop :=
  originalSupportedKPairTarget → ActualFootProductIsotopy.originalKFootPairTarget

end Poincare4D.ActualOriginalFiniteSupportedKIsotopy
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKForgetTarget
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairForgetTarget
