import OriginalBoundaryNonlinearCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundaryNonlinearAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Upgrade exactly the old Norm witness on the SAME selected SDR union. Old
marker/isolation/placement callbacks and every other original field survive. -/
theorem originalBoundaryNonlinearFromReady_of_overlap
    (hOverlap : sameGMarkedOverlapTarget) : originalBoundaryNonlinearFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalBoundaryPlacementReady at hReady
  unfold OriginalBoundaryNonlinearReady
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
  intro hTail
  exact ⟨normalizedRealizedWithNonlinearOverlap_of_overlap hOverlap cap g
    (by assumption) (by assumption) (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- ONLY original tree inputs after the generic theorem: the old F/g/full
witness and entire placement package are selected once and retained. -/
theorem originalBoundaryNonlinearPair_of_overlap
    (hOverlap : sameGMarkedOverlapTarget) : originalBoundaryNonlinearPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalBoundaryPlacementPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalBoundaryNonlinearFromReady_of_overlap hOverlap T hT w g hReady⟩

theorem originalBoundaryNonlinearForget : originalBoundaryNonlinearForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalBoundaryNonlinearReady OriginalBoundaryPlacementReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithNonlinearOverlap_forget _ _ h.1,h.2⟩

theorem originalBoundaryNonlinearPairForget : originalBoundaryNonlinearPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalBoundaryNonlinearForget T hT w g hReady⟩

end Poincare4D.ActualOriginalBoundaryNonlinearAssembly
#print axioms Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearFromReady_of_overlap
#print axioms Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearPair_of_overlap
#print axioms Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearForget
#print axioms Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearPairForget
