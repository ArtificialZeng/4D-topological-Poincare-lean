import OriginalCanonicalPatchCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalPatchRebuild
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual finite ORIGINAL source image/marked CLOSED realization in SAME patch quotient. -/
theorem originalCanonicalPatchPairTarget_holds : originalCanonicalPatchPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualCanonicalResidualTubes.originalCanonicalResidualPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCanonicalPatchFromReadyTarget_holds T hT w g hReady⟩

theorem originalCanonicalPatchPair_exact : originalCanonicalPatchPairTarget :=
  originalCanonicalPatchPairTarget_holds

end Poincare4D.ActualCanonicalPatchRebuild
#print axioms Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchPairTarget_holds
