import OriginalClosedMixedPairMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalClosedMixedPairs
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- All old cap fields use the SAME d0/cap/a; no map was silently reselected. -/
theorem originalClosedMixedPairCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalClosedMixedPairCapReady T hT w g) :
    ActualOriginalFiniteMixedPlumbing.OriginalFiniteMixedCapReady T hT w g := by
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,_hRec⟩
  have hFamily := Nonempty.intro Q
  tauto

/-- The ENTIRE previous original-only F/g/genericity/cap consumer is retained. -/
theorem originalClosedMixedPairCapPair_forget (h : originalClosedMixedPairCapPairTarget) :
    ActualOriginalFiniteMixedPlumbing.originalFiniteMixedCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalClosedMixedPairCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.originalClosedMixedPairCapReady_forget
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.originalClosedMixedPairCapPair_forget
