import OriginalBoundaryCleanMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology

/-- SAME final d0/cap/a and SAME final mixed family provide the previous cap
contract. The old pre-cleanup cap or its charts are not reselected here. -/
theorem originalBoundaryCleanCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalBoundaryCleanCapReady T hT w g) :
    ActualOriginalInteriorSelfPlumbing.OriginalInteriorSelfCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,_hClean,_hFull⟩
  have hOld : ∃ Q : ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily cap g
      (Metric.closedBall (0:ℂ) 1) (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
      (∀ p : ActualOriginalFiniteMixedPlumbing.MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition (Q.localData p))) ∧
      ActualOriginalInteriorSelfPlumbing.InteriorSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) :=
    ⟨Q,hRec,hSelf⟩
  tauto

/-- The ENTIRE previous original-only full F/g consumer remains available. -/
theorem originalBoundaryCleanCapPair_forget (h : originalBoundaryCleanCapPairTarget) :
    ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,hgt,hgpairs,hginv,hgimages,
    originalBoundaryCleanCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapReady_forget
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapPair_forget
