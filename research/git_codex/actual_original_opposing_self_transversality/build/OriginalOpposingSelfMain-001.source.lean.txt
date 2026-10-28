import OriginalOpposingSelfCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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

/-- No successful disk/genericity/homotopy is an input: the original witness is
actually selected and refined, retaining the SAME original extension F. -/
theorem originalOpposingSelfTransverseTarget_holds : originalOpposingSelfTransverseTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g0,hOld⟩ : ∃ F g0, OriginalImmersionWitness T hT w F g0 :=
    ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds T hT w
  obtain ⟨g,hFull,ht,hpairs,hinv,himages⟩ :=
    originalOpposingSelfFromWitnessTarget_holds T hT w F g0 hOld
  exact ⟨F,g,hFull,ht,hpairs,hinv,himages⟩

/-- Literal original-only raw consumer, including the ENTIRE original witness. -/
theorem originalOpposingSelfTransverse_raw :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite :=
  originalOpposingSelfTransverseTarget_holds

end Poincare4D.ActualOriginalOpposingSelfTransversality
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget_holds
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverse_raw
