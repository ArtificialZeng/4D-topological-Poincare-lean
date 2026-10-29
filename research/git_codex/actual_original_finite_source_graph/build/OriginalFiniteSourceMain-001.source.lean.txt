import OriginalFiniteSourceCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness,
cap/ledger/finite collars and cuts, plus actual finite ORIGINAL source image/marked CLOSED realization in SAME patch quotient. -/
theorem originalFiniteSourcePairTarget_holds : originalFiniteSourcePairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalPatchGluing.originalMarkedGluingPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalFiniteSourceFromReadyTarget_holds T hT w g hReady⟩

theorem originalFiniteSourcePair_exact : originalFiniteSourcePairTarget :=
  originalFiniteSourcePairTarget_holds

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.originalFiniteSourcePairTarget_holds
