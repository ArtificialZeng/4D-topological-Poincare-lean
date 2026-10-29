import OriginalFootNormalCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness
and same cap/ledger, plus new jointly separated normal-crossing chart data. -/
theorem originalFootNormalPairTarget_holds : originalFootNormalPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalAnnularNormalTransition.originalAnnularNormalPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalFootNormalFromReadyTarget_holds T hT w g hReady⟩

theorem originalFootNormalPair_exact : originalFootNormalPairTarget :=
  originalFootNormalPairTarget_holds

end Poincare4D.ActualOriginalPlumbingNormalLoop
#print axioms Poincare4D.ActualOriginalPlumbingNormalLoop.originalFootNormalPairTarget_holds
