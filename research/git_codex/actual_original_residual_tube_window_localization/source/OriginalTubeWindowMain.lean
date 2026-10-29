import OriginalTubeWindowCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual WHOLE-tube overlap localization and smaller inner common collars. -/
theorem originalTubeWindowPairTarget_holds : originalTubeWindowPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalOpenWindows.originalOpenWindowPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalTubeWindowFromReadyTarget_holds T hT w g hReady⟩

theorem originalTubeWindowPair_exact : originalTubeWindowPairTarget :=
  originalTubeWindowPairTarget_holds

end Poincare4D.ActualOriginalTubeWindows
#print axioms Poincare4D.ActualOriginalTubeWindows.originalTubeWindowPairTarget_holds
