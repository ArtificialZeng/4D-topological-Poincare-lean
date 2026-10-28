import OriginalRadiusCutCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingCleanRadius
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- Original-only source cut, retaining SAME complete F/g/cap/family witnesses.
No original source definition is changed and no good radius is an input. -/
theorem originalRadiusCutCapPairTarget_holds : originalRadiusCutCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalRadiusCutCapFromReadyTarget_holds T hT w g hpairs hReady⟩

theorem originalRadiusCutCapPair_exact : originalRadiusCutCapPairTarget :=
  originalRadiusCutCapPairTarget_holds

end Poincare4D.ActualOriginalOpposingCleanRadius
#print axioms Poincare4D.ActualOriginalOpposingCleanRadius.originalRadiusCutCapPairTarget_holds
