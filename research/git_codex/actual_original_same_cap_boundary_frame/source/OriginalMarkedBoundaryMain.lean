import OriginalMarkedBoundaryReadyCore
import OriginalSameCapCanonicalMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original T/hT/w; SAME complete F/g witness and whole original ledger. -/
theorem originalSameCapMarkedBoundaryPairTarget_holds : originalSameCapMarkedBoundaryPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSameCapMarkedBoundaryFromReadyTarget_holds T hT w g hReady⟩

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairTarget_holds
