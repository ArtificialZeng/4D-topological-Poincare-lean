import OriginalGlobalPushOffCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalGlobalPushOff
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark ActualSameGAnnularJetRoom
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut
open ActualOriginalRoundMarkerPullback ActualSameGGlobalPushOff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Enhance only the selected normalization callback of the whole original
Ready body; every selected existential and every old conjunct is retained. -/
theorem originalGlobalPushOffFromReady_of_global
    (hGeneric : sameGGlobalPushOffTarget) : originalGlobalPushOffFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold ActualOriginalRoundMarkerPullback.OriginalRoundMarkerPullbackReady at hReady
  unfold OriginalGlobalPushOffReady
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
    | apply andMapKeepingLeft
      intro hKeep
  intro hTail
  exact ⟨normalizedRealizedWithGlobalPushOff_of_global hGeneric cap g
    (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- The only explicit success input of this intermediate is the exact generic
producer. The final Consumer supplies the actual root theorem. -/
theorem originalGlobalPushOffPair_of_global
    (hGeneric : sameGGlobalPushOffTarget) : originalGlobalPushOffPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalRoundMarkerPullback.originalRoundMarkerPullbackPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalGlobalPushOffFromReady_of_global hGeneric T hT w g hReady⟩

theorem originalGlobalPushOffForget : originalGlobalPushOffForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalGlobalPushOffReady ActualOriginalRoundMarkerPullback.OriginalRoundMarkerPullbackReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithGlobalPushOff_forget _ _ h.1,h.2⟩

/-- Strong forget to the immediate old protected original-only pair, on the selected
same F and same g and same entire old Ready witnesses. -/
theorem originalGlobalPushOffPairForget : originalGlobalPushOffPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalGlobalPushOffForget T hT w g hReady⟩

end Poincare4D.ActualOriginalGlobalPushOff
#print axioms Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffFromReady_of_global
#print axioms Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPair_of_global
#print axioms Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffForget
#print axioms Poincare4D.ActualOriginalGlobalPushOff.originalGlobalPushOffPairForget
