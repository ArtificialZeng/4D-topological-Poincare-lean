import OriginalBoundaryPlacementCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundaryPlacementAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalMarkedBoundaryPlacement
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- The actual selected SDR supplies its own open U and original-core inclusion.
Every old witness and BOTH preceding marker/isolation conclusions are retained. -/
theorem originalBoundaryPlacementFromReady_of_placement
    (hPlace : markedBoundaryPlacementTarget) : originalBoundaryPlacementFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalBoundaryIsolationReady at hReady
  unfold OriginalBoundaryPlacementReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp
      intro x
      try
        have hUopen := x.domain_open
        have hCoreSubset := x.core_subset
    | apply andMapKeepingLeft
      intro hKeep
  intro hIsolation
  refine ⟨hIsolation,?_⟩
  intro S R
  exact placementFromCore hPlace cap g (by assumption) (by assumption)
    (ieMarkedChart T v hT j) (β:ℂ) (a/2) S R

/-- Full pair has ONLY original T/hT/w inputs after the explicit geometry
hypothesis. SAME F/g/cap/S/R/r/SDR U/normalization/cuts are transported. -/
theorem originalBoundaryPlacementPair_of_placement
    (hPlace : markedBoundaryPlacementTarget) : originalBoundaryPlacementPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalBoundaryIsolationPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalBoundaryPlacementFromReady_of_placement hPlace T hT w g hReady⟩

theorem originalBoundaryPlacementForget : originalBoundaryPlacementForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalBoundaryPlacementReady OriginalBoundaryIsolationReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact And.left

theorem originalBoundaryPlacementPairForget : originalBoundaryPlacementPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalBoundaryPlacementForget T hT w g hReady⟩

end Poincare4D.ActualOriginalBoundaryPlacementAssembly
#print axioms Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReady_of_placement
#print axioms Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPair_of_placement
#print axioms Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementForget
#print axioms Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairForget
