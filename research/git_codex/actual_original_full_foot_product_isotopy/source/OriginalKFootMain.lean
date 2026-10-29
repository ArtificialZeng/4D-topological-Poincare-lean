import OriginalKFootReadyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootProductIsotopy
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual cell collapses and thin source-preserving collar formulas. -/
theorem originalKFootPairTarget_holds : originalKFootPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualNativeCellCollapse.originalCellCrossPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalKFootFromReadyTarget_holds T hT w g hReady⟩

theorem originalKFootPair_exact : originalKFootPairTarget :=
  originalKFootPairTarget_holds

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.originalKFootPairTarget_holds
