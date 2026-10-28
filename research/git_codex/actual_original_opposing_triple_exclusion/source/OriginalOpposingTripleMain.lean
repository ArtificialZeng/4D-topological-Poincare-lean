import OriginalOpposingTripleCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- Actual original-only producer. The previous original theorem supplies the
initial native g0; no successful triple-free disk or protected control is input.
Keep SAME original F while explicitly refining g and its ENTIRE full witness. -/
theorem originalOpposingTripleTarget_holds : originalOpposingTripleTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g0,hOld,hOldTrans,_hOldPairs,_hOldInv,_hOldImages⟩ :=
    ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget_holds T hT w
  obtain ⟨g,hFull,ht,hNo,hpairs,hinv,himages⟩ :=
    originalOpposingTripleFromWitnessTarget_holds T hT w F g0 hOld hOldTrans
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages⟩

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleTarget_holds
