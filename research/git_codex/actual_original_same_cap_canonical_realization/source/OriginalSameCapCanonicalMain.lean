import OriginalSameCapCanonicalReadyCore
import OriginalSameCapRealizedMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCanonicalRealization
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual cell collapses and thin source-preserving collar formulas. -/
theorem originalSameCapCanonicalPairTarget_holds : originalSameCapCanonicalPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalSameCapCompatibleRealization.originalSameCapRealizedPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSameCapCanonicalFromReadyTarget_holds T hT w g hReady⟩

theorem originalSameCapCanonicalPair_exact : originalSameCapCanonicalPairTarget :=
  originalSameCapCanonicalPairTarget_holds

end Poincare4D.ActualOriginalSameCapCanonicalRealization
#print axioms Poincare4D.ActualOriginalSameCapCanonicalRealization.originalSameCapCanonicalPairTarget_holds
