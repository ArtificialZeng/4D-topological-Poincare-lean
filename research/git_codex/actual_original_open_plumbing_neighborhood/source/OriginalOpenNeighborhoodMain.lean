import OriginalOpenNeighborhoodCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual AMBIENT OPEN neighborhood covering WHOLE original two-disk image. -/
theorem originalOpenNeighborhoodPairTarget_holds : originalOpenNeighborhoodPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalTubeWindows.originalTubeWindowPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalOpenNeighborhoodFromReadyTarget_holds T hT w g hReady⟩

theorem originalOpenNeighborhoodPair_exact : originalOpenNeighborhoodPairTarget :=
  originalOpenNeighborhoodPairTarget_holds

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodPairTarget_holds
