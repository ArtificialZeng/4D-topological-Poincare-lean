import OriginalAttachingCollarCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness
and same cap/ledger, plus new jointly separated normal-crossing chart data. -/
theorem originalAttachingCollarPairTarget_holds : originalAttachingCollarPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalFootCell.originalFootCellPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalAttachingCollarFromReadyTarget_holds T hT w g hReady⟩

theorem originalAttachingCollarPair_exact : originalAttachingCollarPairTarget :=
  originalAttachingCollarPairTarget_holds

end Poincare4D.ActualOriginalAttachingCollar
#print axioms Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarPairTarget_holds
