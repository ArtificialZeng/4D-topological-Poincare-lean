import OriginalSameCapRealizedReadyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCompatibleRealization
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalSameCapRealizedForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalSameCapRealizedReady T hT w g →
      ActualOriginalSupportedWholeImageSDR.OriginalSupportedWholeImageReady T hT w g

def originalSameCapRealizedPairForgetTarget : Prop :=
  originalSameCapRealizedPairTarget → ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairTarget

end Poincare4D.ActualOriginalSameCapCompatibleRealization
#print axioms Poincare4D.ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedForgetTarget
#print axioms Poincare4D.ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedPairForgetTarget
