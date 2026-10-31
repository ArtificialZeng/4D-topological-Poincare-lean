import OriginalProtectedAmbientCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalProtectedAmbientCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark ActualSameGAnnularJetRoom
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Enhance only the selected normalization callback of the whole original
Ready body; every selected existential and every old conjunct is retained. -/
theorem originalProtectedAmbientCollarFromReady_of_protected
    (hProtected : protectedAmbientCollarTarget) : originalProtectedAmbientCollarFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalAnnularMarkedCollarReady at hReady
  unfold OriginalProtectedAmbientCollarReady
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
  exact ⟨normalizedRealizedWithProtectedAmbientCollar_of_protected hProtected cap g
    (ieMarkedChart T v hT j) (β:ℂ) (a/2) hTail.1,hTail.2⟩

/-- The only explicit success input of this intermediate is the exact generic
producer. The final Consumer supplies the actual root theorem. -/
theorem originalProtectedAmbientCollarPair_of_protected
    (hProtected : protectedAmbientCollarTarget) : originalProtectedAmbientCollarPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalAnnularMarkedCollarPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalProtectedAmbientCollarFromReady_of_protected hProtected T hT w g hReady⟩

theorem originalProtectedAmbientCollarForget : originalProtectedAmbientCollarForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalProtectedAmbientCollarReady OriginalAnnularMarkedCollarReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithProtectedAmbientCollar_forget _ _ h.1,h.2⟩

/-- Strong forget to the immediate old original-only pair, on the selected
same F and same g and same entire old Ready witnesses. -/
theorem originalProtectedAmbientCollarPairForget : originalProtectedAmbientCollarPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalProtectedAmbientCollarForget T hT w g hReady⟩

end Poincare4D.ActualOriginalProtectedAmbientCollar
#print axioms Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarFromReady_of_protected
#print axioms Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPair_of_protected
#print axioms Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarForget
#print axioms Poincare4D.ActualOriginalProtectedAmbientCollar.originalProtectedAmbientCollarPairForget
