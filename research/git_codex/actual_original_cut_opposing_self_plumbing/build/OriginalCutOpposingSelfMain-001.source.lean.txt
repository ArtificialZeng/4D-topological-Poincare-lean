import OriginalCutOpposingSelfCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- Original-only T/hT/w; keep the ENTIRE selected original F/g witness and
all existing cap/cut fields. The opposing atlas is prepared on THAT SAME g/r,
with actual original obstacle disjointness supplied, not a successful atlas input. -/
theorem originalCutOpposingSelfCapPairTarget_holds : originalCutOpposingSelfCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalOpposingCleanRadius.originalRadiusCutCapPairTarget_holds T hT w
  have hShape := hFull
  rcases hShape with ⟨_hF,_hGlue,_hRange,hg,_hRank,hInt,_hCont,_hRest⟩
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCutOpposingSelfCapFromReadyTarget_holds T hT w g hg
      (fun z _ => hInt z) ht hNo himages hReady⟩

theorem originalCutOpposingSelfCapPair_exact : originalCutOpposingSelfCapPairTarget :=
  originalCutOpposingSelfCapPairTarget_holds

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapPairTarget_holds
