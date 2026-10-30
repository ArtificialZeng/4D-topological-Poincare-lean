import OriginalAnnularCollarCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalAnnularMarkedCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark ActualSameGAnnularJetRoom
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Upgrade the SAME selected normalization; retain every other original field. -/
theorem originalAnnularMarkedCollarFromReady_of_annular
    (hAnnular : sameGAnnularJetRoomTarget) : originalAnnularMarkedCollarFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold ActualOriginalUnitWholeOuterAssembly.OriginalUnitWholeOuterReady at hReady
  unfold OriginalAnnularMarkedCollarReady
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
  exact ⟨normalizedRealizedWithAnnularMarkedCollar_of_annular hAnnular cap g
    (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- Only original tree inputs after the one explicit producer argument. -/
theorem originalAnnularMarkedCollarPair_of_annular
    (hAnnular : sameGAnnularJetRoomTarget) : originalAnnularMarkedCollarPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualUnitCapWholeOuterMark.originalUnitWholeOuterPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalAnnularMarkedCollarFromReady_of_annular hAnnular T hT w g hReady⟩

theorem originalAnnularMarkedCollarForget : originalAnnularMarkedCollarForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalAnnularMarkedCollarReady ActualOriginalUnitWholeOuterAssembly.OriginalUnitWholeOuterReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithAnnularMarkedCollar_forget _ _ h.1,h.2⟩

theorem originalAnnularMarkedCollarWholeOuterPairForget
    (h : originalAnnularMarkedCollarPairTarget) :
    ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalAnnularMarkedCollarForget T hT w g hReady⟩

theorem originalAnnularMarkedCollarPairForget : originalAnnularMarkedCollarPairForgetTarget := by
  intro h
  exact ActualOriginalUnitWholeOuterAssembly.originalUnitWholeOuterPairForget
    (originalAnnularMarkedCollarWholeOuterPairForget h)

end Poincare4D.ActualOriginalAnnularMarkedCollar
#print axioms Poincare4D.ActualOriginalAnnularMarkedCollar.originalAnnularMarkedCollarFromReady_of_annular
#print axioms Poincare4D.ActualOriginalAnnularMarkedCollar.originalAnnularMarkedCollarPair_of_annular
#print axioms Poincare4D.ActualOriginalAnnularMarkedCollar.originalAnnularMarkedCollarForget
#print axioms Poincare4D.ActualOriginalAnnularMarkedCollar.originalAnnularMarkedCollarPairForget
