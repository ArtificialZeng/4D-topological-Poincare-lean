import ControlledSelfMain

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

/-- Refine an actual full original immersion witness, keeping the SAME original
extension F and EVERY old homotopy/marked-source/torus clause. Genericity is
produced, not assumed. -/
def originalOpposingSelfFromWitnessTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ F g0 : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g0 →
      ∃ g : ℂ → ieSet T (T.children 1 w).1,
        OriginalImmersionWitness T hT w F g ∧
        NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
        (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
        ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
        (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite

/-- Original-only terminal consumer, with no genericity or torus-control success
hypothesis. This original application is NOT the generic controlled producer. -/
def originalOpposingSelfTransverseTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite

end Poincare4D.ActualOriginalOpposingSelfTransversality
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfFromWitnessTarget
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget
