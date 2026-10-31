import OriginalProtectedMarkedWholeCutCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalProtectedMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark ActualSameGAnnularJetRoom
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Enhance only the selected normalization callback of the whole original
Ready body; every selected existential and every old conjunct is retained. -/
theorem originalProtectedMarkedWholeCutFromReady_of_factory
    (hFactory : protectedMarkedWholeCutFactoryTarget) : originalProtectedMarkedWholeCutFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold ActualOriginalProtectedAmbientCollar.OriginalProtectedAmbientCollarReady at hReady
  unfold OriginalProtectedMarkedWholeCutReady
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
  exact ⟨normalizedRealizedWithProtectedMarkedWholeCut_of_factory hFactory cap g
    (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- The only explicit success input of this intermediate is the exact generic
producer. The final Consumer supplies the actual root theorem. -/
theorem originalProtectedMarkedWholeCutPair_of_factory
    (hFactory : protectedMarkedWholeCutFactoryTarget) : originalProtectedMarkedWholeCutPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalProtectedMarkedWholeCutFromReady_of_factory hFactory T hT w g hReady⟩

theorem originalProtectedMarkedWholeCutForget : originalProtectedMarkedWholeCutForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalProtectedMarkedWholeCutReady ActualOriginalProtectedAmbientCollar.OriginalProtectedAmbientCollarReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithProtectedMarkedWholeCut_forget _ _ h.1,h.2⟩

/-- Strong forget to the immediate old protected original-only pair, on the selected
same F and same g and same entire old Ready witnesses. -/
theorem originalProtectedMarkedWholeCutPairForget : originalProtectedMarkedWholeCutPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalProtectedMarkedWholeCutForget T hT w g hReady⟩

end Poincare4D.ActualOriginalProtectedMarkedWholeCut
#print axioms Poincare4D.ActualOriginalProtectedMarkedWholeCut.originalProtectedMarkedWholeCutFromReady_of_factory
#print axioms Poincare4D.ActualOriginalProtectedMarkedWholeCut.originalProtectedMarkedWholeCutPair_of_factory
#print axioms Poincare4D.ActualOriginalProtectedMarkedWholeCut.originalProtectedMarkedWholeCutForget
#print axioms Poincare4D.ActualOriginalProtectedMarkedWholeCut.originalProtectedMarkedWholeCutPairForget
