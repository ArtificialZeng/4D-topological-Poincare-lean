import OriginalCellCrossCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual cell collapses and thin source-preserving collar formulas. -/
theorem originalCellCrossPairTarget_holds : originalCellCrossPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualNativeNormalLinearization.originalNativeLinearizationPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCellCrossFromReadyTarget_holds T hT w g hReady⟩

theorem originalCellCrossPair_exact : originalCellCrossPairTarget :=
  originalCellCrossPairTarget_holds

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.originalCellCrossPairTarget_holds
