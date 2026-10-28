import OriginalInteriorSelfMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- All old cap fields use the SAME d0/cap/a; no map was silently reselected. -/
theorem originalInteriorSelfCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalInteriorSelfCapReady T hT w g) :
    ActualOriginalClosedMixedPairs.OriginalClosedMixedPairCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,_hSelf⟩
  have hOld : ∃ Q : ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily cap g
      (Metric.closedBall (0:ℂ) 1) (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
      ∀ p : ActualOriginalFiniteMixedPlumbing.MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition (Q.localData p)) := ⟨Q,hRec⟩
  tauto

/-- The ENTIRE previous original-only F/g/genericity/cap consumer is retained. -/
theorem originalInteriorSelfCapPair_forget (h : originalInteriorSelfCapPairTarget) :
    ActualOriginalClosedMixedPairs.originalClosedMixedPairCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalInteriorSelfCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapReady_forget
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapPair_forget
