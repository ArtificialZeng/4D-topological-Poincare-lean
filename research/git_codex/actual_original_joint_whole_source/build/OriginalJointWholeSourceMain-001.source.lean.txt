import OriginalJointWholeSourceCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalJointWholeSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME complete original homotopy/native witness
and same cap/ledger, plus new jointly separated normal-crossing chart data. -/
theorem originalWholeSourceCapPairTarget_holds : originalWholeSourceCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalJointPlumbing.originalJointPlumbingCapPairTarget_holds T hT w
  have hShape := hFull
  rcases hShape with ⟨_hF,_hGlue,_hRange,hg,_hRank,_hInt,_hCont,_hRest⟩
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalWholeSourceCapFromReadyTarget_holds T hT w g hg hReady⟩

theorem originalWholeSourceCapPair_exact : originalWholeSourceCapPairTarget :=
  originalWholeSourceCapPairTarget_holds

end Poincare4D.ActualOriginalJointWholeSource
#print axioms Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapPairTarget_holds
