import OriginalSelfPhysicalCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- ONLY original tree inputs; SAME entire F/g witness, cap and existing mixed
family, plus genuinely simultaneous disjoint finite physical-self-image models. -/
theorem originalSelfPhysicalCapPairTarget_holds : originalSelfPhysicalCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ :=
    ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapPairTarget_holds T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalSelfPhysicalCapReady_of_boundary T hT w g hReady⟩

theorem originalSelfPhysicalCapPair_exact : originalSelfPhysicalCapPairTarget :=
  originalSelfPhysicalCapPairTarget_holds

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapPairTarget_holds
