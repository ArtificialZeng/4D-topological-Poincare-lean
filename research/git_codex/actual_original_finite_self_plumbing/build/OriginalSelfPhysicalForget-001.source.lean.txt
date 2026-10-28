import OriginalSelfPhysicalMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalBoundarySelfCleaning ActualOriginalInteriorSelfPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs

/-- SAME cap/d0/a and SAME existing mixed Q give every prior boundary-clean
cap field. Dropping self-family data does not reselect any witness. -/
theorem originalSelfPhysicalCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalSelfPhysicalCapReady T hT w g) :
    OriginalBoundaryCleanCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,_hFamily⟩
  have hOld : ∃ Q : FiniteMixedPlumbingFamily cap g (Metric.closedBall (0:ℂ) 1)
      (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) ∧ BoundarySelfClean cap ∧
      FullSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) := ⟨Q,hRec,hSelf,hClean,hFull⟩
  tauto

theorem originalSelfPhysicalCapPair_forget (h : originalSelfPhysicalCapPairTarget) :
    originalBoundaryCleanCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalSelfPhysicalCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapReady_forget
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapPair_forget
