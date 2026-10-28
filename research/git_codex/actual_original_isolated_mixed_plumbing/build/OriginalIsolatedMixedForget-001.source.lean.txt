import OriginalIsolatedMixedMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- All old cap fields use the SAME d0/cap/a; no map was silently reselected. -/
theorem originalIsolatedMixedCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalIsolatedMixedCapReady T hT w g) :
    ActualOriginalJointMixedTriples.OriginalJointMixedCapReady T hT w g := by
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  tauto

/-- The ENTIRE previous original-only F/g/genericity/cap consumer is retained. -/
theorem originalIsolatedMixedCapPair_forget (h : originalIsolatedMixedCapPairTarget) :
    ActualOriginalJointMixedTriples.originalJointMixedCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalIsolatedMixedCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReady_forget
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapPair_forget
