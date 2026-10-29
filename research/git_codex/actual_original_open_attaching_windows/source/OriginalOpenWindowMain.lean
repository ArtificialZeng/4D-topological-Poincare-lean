import OriginalOpenWindowCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual open-window recognition. -/
theorem originalOpenWindowPairTarget_holds : originalOpenWindowPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalFiniteCollars.originalFiniteCollarPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalOpenWindowFromReadyTarget_holds T hT w g hReady⟩

theorem originalOpenWindowPair_exact : originalOpenWindowPairTarget :=
  originalOpenWindowPairTarget_holds

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.originalOpenWindowPairTarget_holds
