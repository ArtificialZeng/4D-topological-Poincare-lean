import OriginalSameCapCanonicalTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCanonicalRealization
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

def originalSameCapCanonicalForgetTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1), OriginalSameCapCanonicalReady T hT w g →
      ActualOriginalSameCapCompatibleRealization.OriginalSameCapRealizedReady T hT w g

def originalSameCapCanonicalPairForgetTarget : Prop :=
  originalSameCapCanonicalPairTarget → ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedPairTarget

end Poincare4D.ActualOriginalSameCapCanonicalRealization
#print axioms Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalForgetTarget
#print axioms Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairForgetTarget
