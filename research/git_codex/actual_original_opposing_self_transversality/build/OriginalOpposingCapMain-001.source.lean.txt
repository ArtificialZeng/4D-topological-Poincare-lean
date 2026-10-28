import OriginalOpposingSelfMain
import OriginalOpposingCapTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingSelfTransversality
open Set Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualImmersionSelfPairs
open ManifoldRelativeImmersion (IPlane JFour)

/-- Consume the NEWLY generic opposing disk, not the old endpoint, to construct
the actual full marked cap. The original F/g witness is kept without weakening. -/
theorem originalGenericOpposingCapTarget_holds : originalGenericOpposingCapTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hpairs,hinv,himages⟩ := originalOpposingSelfTransverseTarget_holds T hT w
  have hshape := hFull
  rcases hshape with ⟨_hF,_hFvalues,_hFimage,hg,hgRank,hgInt,_hgcont,hrest⟩
  obtain ⟨r,_hr,_hrsub,_hgerm,C,_hC,_hCsub,_hfar,H,_hends,_hfix,_hout,
    _htorus,_hincH,hinc,_hchart⟩ := hrest
  refine ⟨F,g,hFull,ht,hpairs,hinv,himages,
    ActualOriginalFixedSphereMixedTriples.originalMixedTripleCapReadyTarget_holds T hT w g hg hgRank hgInt ?_⟩
  simpa only [ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing] using hinc

end Poincare4D.ActualOriginalOpposingSelfTransversality
#print axioms Poincare4D.ActualOriginalOpposingSelfTransversality.originalGenericOpposingCapTarget_holds
