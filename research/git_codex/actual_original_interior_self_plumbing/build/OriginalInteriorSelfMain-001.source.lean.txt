import OriginalInteriorSelfCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)

/-- Select the actual full original F/g/cap ONCE and enrich that SAME cap.
No new immersion, genericity, source uniqueness, isolating neighborhood or
successful plumbing is an extra original input. -/
theorem originalInteriorSelfCapPairTarget_holds : originalInteriorSelfCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ :=
    ActualOriginalClosedMixedPairs.originalClosedMixedPairCapPairTarget_holds T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalInteriorSelfCapReady_of_closed T hT w g hReady⟩

/-- Direct consumer through the literal frozen original-only predicate. -/
theorem originalInteriorSelfCapPair_exact : originalInteriorSelfCapPairTarget :=
  originalInteriorSelfCapPairTarget_holds

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapPairTarget_holds
