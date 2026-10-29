import OriginalWholeImageSDRReadyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedWholeImageSDR
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalSupportedWholeImageForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalSupportedWholeImageReady T hT w g →
      ActualOriginalSupportedCrossCompatibility.OriginalSupportedCrossReady T hT w g

def originalSupportedWholeImagePairForgetTarget : Prop :=
  originalSupportedWholeImagePairTarget → ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairTarget

end Poincare4D.ActualOriginalSupportedWholeImageSDR
#print axioms Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImageForgetTarget
#print axioms Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairForgetTarget
