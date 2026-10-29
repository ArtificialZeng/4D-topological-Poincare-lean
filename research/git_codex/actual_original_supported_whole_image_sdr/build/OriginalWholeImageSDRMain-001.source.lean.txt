import OriginalWholeImageSDRReadyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedWholeImageSDR
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual cell collapses and thin source-preserving collar formulas. -/
theorem originalSupportedWholeImagePairTarget_holds : originalSupportedWholeImagePairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSupportedWholeImageFromReadyTarget_holds T hT w g hReady⟩

theorem originalSupportedWholeImagePair_exact : originalSupportedWholeImagePairTarget :=
  originalSupportedWholeImagePairTarget_holds

end Poincare4D.ActualOriginalSupportedWholeImageSDR
#print axioms Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairTarget_holds
