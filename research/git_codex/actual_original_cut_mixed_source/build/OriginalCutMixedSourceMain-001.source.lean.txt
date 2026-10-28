import OriginalCutMixedSourceCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalCutMixedSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs. SAME full F/g/cap/Q/r/self-atlas ledger, plus
actual cut-source mixed family with interior feet and whole-S/C recognition. -/
theorem originalCutMixedCapPairTarget_holds : originalCutMixedCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapPairTarget_holds T hT w
  have hShape := hFull
  rcases hShape with ⟨_hF,_hGlue,_hRange,hg,_hRank,_hInt,_hCont,_hRest⟩
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCutMixedCapFromReadyTarget_holds T hT w g hg hReady⟩

theorem originalCutMixedCapPair_exact : originalCutMixedCapPairTarget :=
  originalCutMixedCapPairTarget_holds

end Poincare4D.ActualOriginalCutMixedSource
#print axioms Poincare4D.ActualOriginalCutMixedSource.originalCutMixedCapPairTarget_holds
