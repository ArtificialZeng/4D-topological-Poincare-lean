import OriginalMixedTripleCapCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalC3TransverseAssembly ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)

/-- Select the original opposing immersion ONCE. Its entire witness and the
new cap conclusions use this SAME selected map. No cap/cover/avoidance or
successful geometric construction is an extra hypothesis. -/
theorem originalMixedTripleCapPairTarget_holds : originalMixedTripleCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hgfull⟩ : ∃ F g, OriginalImmersionWitness T hT w F g :=
    ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds T hT w
  have hshape := hgfull
  rcases hshape with ⟨_hF,_hFvalues,_hFimage,hg,hgRank,hgInt,_hgcont,hrest⟩
  obtain ⟨r,_hr,_hrsub,_hgerm,C,_hC,_hCsub,_hfar,H,_hends,_hfix,_hout,
    _htorus,_hincH,hinc,_hchart⟩ := hrest
  refine ⟨F,g,hgfull,originalMixedTripleCapReadyTarget_holds T hT w g hg hgRank hgInt ?_⟩
  simpa only [ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing] using hinc

/-- Actual producer through the literal frozen type. -/
theorem originalMixedTripleCapPair_exact : originalMixedTripleCapPairTarget :=
  originalMixedTripleCapPairTarget_holds

end Poincare4D.ActualOriginalFixedSphereMixedTriples
#print axioms Poincare4D.ActualOriginalFixedSphereMixedTriples.originalMixedTripleCapPairTarget_holds
