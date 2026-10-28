import OriginalFiniteMixedCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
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
theorem originalFiniteMixedCapPairTarget_holds : originalFiniteMixedCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ :=
    ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapPairTarget_holds T hT w
  have hShape := hFull
  rcases hShape with ⟨_hF,_hGlue,_hRange,hg,_hRank,_hInt,_hCont,_hRest⟩
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalFiniteMixedCapReady_of_isolated T hT w g hg hReady⟩

/-- Direct consumer through the literal frozen original-only predicate. -/
theorem originalFiniteMixedCapPair_exact : originalFiniteMixedCapPairTarget :=
  originalFiniteMixedCapPairTarget_holds

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.originalFiniteMixedCapPairTarget_holds
