import OriginalOpposingTripleCapMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- Preserve the SAME selected F/g/full original witness/native+finite fields. -/
theorem originalOpposingTriple_forget (h : originalOpposingTripleTarget) :
    ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,_hNo,hpairs,hinv,himages⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hpairs,hinv,himages⟩

/-- Every old cap/finite-family field remains on this SAME new g. -/
theorem originalOpposingTripleCapPair_forget (h : originalOpposingTripleCapPairTarget) :
    ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,_hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hpairs,hinv,himages,hReady⟩

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTriple_forget
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPair_forget
