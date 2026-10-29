import OriginalMarkedBoundaryMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalSameCapCanonicalRealization

theorem originalSameCapMarkedBoundaryForgetTarget_holds : originalSameCapMarkedBoundaryForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalSameCapMarkedBoundaryReady OriginalSameCapCanonicalReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact And.left

theorem originalSameCapMarkedBoundaryPairForgetTarget_holds : originalSameCapMarkedBoundaryPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalSameCapMarkedBoundaryForgetTarget_holds T hT w g hReady⟩

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryForgetTarget_holds
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryPairForgetTarget_holds
