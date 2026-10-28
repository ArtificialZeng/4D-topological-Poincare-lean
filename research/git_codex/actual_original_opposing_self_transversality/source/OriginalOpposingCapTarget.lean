import OriginalOpposingSelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingSelfTransversality
open Set Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualImmersionSelfPairs
open ManifoldRelativeImmersion (IPlane JFour)

/-- The SAME newly generic original g carries its full original witness AND the
actual marked cap's full mixed-transverse/triple-controlled contract. This does
not yet assert avoidance of the finite g-double-image set by the cap. -/
def originalGenericOpposingCapTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualOriginalFixedSphereMixedTriples.OriginalMixedTripleCapReady T hT w g

end Poincare4D.ActualOriginalOpposingSelfTransversality
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.originalGenericOpposingCapTarget
