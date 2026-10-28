import OriginalBoundaryCleanupCore
import FixedBoundaryEnrichment

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)

/-- Actually perturb one selected original cap, retaining SAME original g/d0.
All geometric enrichment is performed on the explicitly visible final beta;
its boundary cleanliness is never transferred across an existential rechoice. -/
theorem originalBoundaryCleanCapReady_of_interior
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ g →
    ActualOriginalInteriorSelfPlumbing.OriginalInteriorSelfCapReady T hT w g →
    OriginalBoundaryCleanCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hg hReady
  rcases hReady with ⟨d0,d,a,hOld⟩
  have hBase : FixedCapBase T hT w g d0 d a := by
    dsimp only [FixedCapBase]
    tauto
  obtain ⟨β,hNew,hClean⟩ := cleanup_fixed_base T hT w g d0 d a hg hBase
  exact fixed_boundary_cap_exists T hT w g d0 β (a/2)
    (enrich_fixed_boundary_cap T hT w g d0 β (a/2) hg hNew hClean)

/-- Literal frozen ANY-original-g target, with no successful cleanup premise. -/
theorem originalBoundaryCleanCapReadyTarget_holds : originalBoundaryCleanCapReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hRank hInt hInc hD
  exact originalBoundaryCleanCapReady_of_interior T hT w g hg
    (ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapReadyTarget_holds
      T hT w g hg hRank hInt hInc hD)

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapReady_of_interior
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapReadyTarget_holds
