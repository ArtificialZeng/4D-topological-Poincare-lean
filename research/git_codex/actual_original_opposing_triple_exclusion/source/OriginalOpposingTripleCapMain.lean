import OriginalOpposingTripleMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open Set Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ManifoldRelativeImmersion (IPlane JFour)

/-- Select the actual new TRIPLE-FREE opposing g ONCE. Its full original F
witness and every cap/finite-family field refer to THAT g; never reuse a cap
prepared against its pre-perturbation predecessor. -/
theorem originalOpposingTripleCapPairTarget_holds : originalOpposingTripleCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages⟩ := originalOpposingTripleTarget_holds T hT w
  have hShape := hFull
  rcases hShape with ⟨_hF,_hFvalues,_hFimage,hg,hgRank,hgInt,_hgcont,hrest⟩
  obtain ⟨r,_hr,_hrsub,_hgerm,C,_hC,_hCsub,_hfar,H,_hends,_hfix,_hout,
    _htorus,_hincH,hinc,_hchart⟩ := hrest
  refine ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapReadyTarget_holds
      T hT w g hg hgRank hgInt ?_ himages⟩
  simpa only [ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing] using hinc

theorem originalOpposingTripleCapPair_exact : originalOpposingTripleCapPairTarget :=
  originalOpposingTripleCapPairTarget_holds

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPairTarget_holds
