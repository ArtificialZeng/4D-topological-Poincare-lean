import OriginalProtectedFieldCore
import OriginalIncomingOrientationMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalProtectedFieldEuler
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
open ActualOriginalGlobalPushOff ActualSameGProtectedNormalField ActualSameGGlobalPushOff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Enhance only the selected normalization callback of the whole original
Ready body; every selected existential and every old conjunct is retained. -/
theorem originalProtectedFieldEulerFromReady_of_field
    (hActual : sameGProtectedNormalFieldTarget) : originalProtectedFieldEulerFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  obtain ⟨oX⟩ := ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds T hT w
  unfold ActualOriginalGlobalPushOff.OriginalGlobalPushOffReady at hReady
  unfold OriginalProtectedFieldEulerReady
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
  exact ⟨normalizedRealizedWithProtectedFieldEuler_of_field hActual cap g hcap oX
    (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- The only explicit success input of this intermediate is the exact generic
producer. The final Consumer supplies the actual root theorem. -/
theorem originalProtectedFieldEulerPair_of_field
    (hActual : sameGProtectedNormalFieldTarget) : originalProtectedFieldEulerPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalGlobalPushOff.originalGlobalPushOffPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalProtectedFieldEulerFromReady_of_field hActual T hT w g hReady⟩

theorem originalProtectedFieldEulerForget : originalProtectedFieldEulerForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalProtectedFieldEulerReady ActualOriginalGlobalPushOff.OriginalGlobalPushOffReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithProtectedFieldEuler_forget _ _ h.1,h.2⟩

/-- Strong forget to the immediate old protected original-only pair, on the selected
same F and same g and same entire old Ready witnesses. -/
theorem originalProtectedFieldEulerPairForget : originalProtectedFieldEulerPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalProtectedFieldEulerForget T hT w g hReady⟩

end Poincare4D.ActualOriginalProtectedFieldEuler
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerFromReady_of_field
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPair_of_field
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerForget
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairForget
