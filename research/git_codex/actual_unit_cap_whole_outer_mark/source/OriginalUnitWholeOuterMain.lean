import OriginalUnitWholeOuterCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalUnitWholeOuterAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Upgrade the SAME selected normalization; retain every other original field. -/
theorem originalUnitWholeOuterFromReady_of_inside
    (hInside : unitWholeOuterInsideOpenTarget) : originalUnitWholeOuterFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalBoundaryNonlinearReady at hReady
  unfold OriginalUnitWholeOuterReady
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
  exact ⟨normalizedRealizedWithUnitWholeOuter_of_inside hInside cap g
    (by assumption) (by assumption) (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- Only original tree inputs after the one explicit producer argument. -/
theorem originalUnitWholeOuterPair_of_inside
    (hInside : unitWholeOuterInsideOpenTarget) : originalUnitWholeOuterPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalBoundaryNonlinearPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalUnitWholeOuterFromReady_of_inside hInside T hT w g hReady⟩

theorem originalUnitWholeOuterForget : originalUnitWholeOuterForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalUnitWholeOuterReady OriginalBoundaryNonlinearReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithUnitWholeOuter_forget _ _ h.1,h.2⟩

theorem originalUnitWholeOuterPairForget : originalUnitWholeOuterPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalUnitWholeOuterForget T hT w g hReady⟩

end Poincare4D.ActualOriginalUnitWholeOuterAssembly
#print axioms Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterFromReady_of_inside
#print axioms Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPair_of_inside
#print axioms Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterForget
#print axioms Poincare4D.ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPairForget
