import ProtectedCrossingTripleTarget
import OriginalSelfPhysicalMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open Set Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ManifoldRelativeImmersion (IPlane JFour)

/-- Refine an actual full original immersion witness, keeping the SAME original
extension F and EVERY old homotopy/marked-source/torus clause. Genericity is
produced, not assumed. -/
def originalOpposingTripleFromWitnessTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ F g0 : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g0 →
      NativeSelfTransverse g0 (OriginalExpandedDisk T w : Set ℂ) →
      ∃ g : ℂ → ieSet T (T.children 1 w).1,
        OriginalImmersionWitness T hT w F g ∧
        NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
        selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
        (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
        ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
        (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite

/-- Original-only terminal consumer, with no genericity or torus-control success
hypothesis. This original application is NOT the generic controlled producer. -/
def originalOpposingTripleTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
        selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite

/-- ONLY original tree inputs; select triple-free opposing g ONCE and build
its actual full cap/finite self and mixed families against THAT SAME new g. -/
def originalOpposingTripleCapPairTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualOriginalFiniteSelfPlumbing.OriginalSelfPhysicalCapReady T hT w g

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleFromWitnessTarget
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleTarget
