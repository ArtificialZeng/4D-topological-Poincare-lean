import OriginalNativeLinearizationCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual finite ORIGINAL source image/marked CLOSED realization in SAME patch quotient. -/
theorem originalNativeLinearizationPairTarget_holds : originalNativeLinearizationPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualCanonicalPatchRebuild.originalCanonicalPatchPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalNativeLinearizationFromReadyTarget_holds T hT w g hReady⟩

theorem originalNativeLinearizationPair_exact : originalNativeLinearizationPairTarget :=
  originalNativeLinearizationPairTarget_holds

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationPairTarget_holds
