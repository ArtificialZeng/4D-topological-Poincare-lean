import OriginalBoundaryCleanCapCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)

/-- Original-only tree inputs. Keep the ENTIRE selected original F/g witness;
actually clean its marked cap and supply all final-map geometric obligations. -/
theorem originalBoundaryCleanCapPairTarget_holds : originalBoundaryCleanCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ :=
    ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapPairTarget_holds T hT w
  have hShape := hFull
  rcases hShape with ⟨_hF,_hGlue,_hRange,hg,_hRank,_hInt,_hCont,_hRest⟩
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalBoundaryCleanCapReady_of_interior T hT w g hg hReady⟩

/-- Direct exact consumer, using the literal frozen original-only target. -/
theorem originalBoundaryCleanCapPair_exact : originalBoundaryCleanCapPairTarget :=
  originalBoundaryCleanCapPairTarget_holds

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapPairTarget_holds
