import OriginalSupportedKReadyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSupportedKIsotopy
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual cell collapses and thin source-preserving collar formulas. -/
theorem originalSupportedKPairTarget_holds : originalSupportedKPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualFootProductIsotopy.originalKFootPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSupportedKFromReadyTarget_holds T hT w g hReady⟩

theorem originalSupportedKPair_exact : originalSupportedKPairTarget :=
  originalSupportedKPairTarget_holds

end Poincare4D.ActualOriginalFiniteSupportedKIsotopy
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairTarget_holds
