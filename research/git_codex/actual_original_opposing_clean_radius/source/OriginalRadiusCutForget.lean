import OriginalRadiusCutMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingCleanRadius
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalBoundarySelfCleaning

/-- Drop only the extra radius; SAME cap/d0/a/Q/self-family and old source K. -/
theorem originalRadiusCutCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalRadiusCutCapReady T hT w g) :
    OriginalSelfPhysicalCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,_hRadius⟩
  have hOld : ∃ Q : FiniteMixedPlumbingFamily cap g (Metric.closedBall (0:ℂ) 1)
      (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) ∧ BoundarySelfClean cap ∧
      FullSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ) Q) :=
    ⟨Q,hRec,hSelf,hClean,hFull,hFamily⟩
  tauto

theorem originalRadiusCutCapPair_forget (h : originalRadiusCutCapPairTarget) :
    ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalRadiusCutCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalOpposingCleanRadius
#print axioms Poincare4D.ActualOriginalOpposingCleanRadius.originalRadiusCutCapReady_forget
#print axioms Poincare4D.ActualOriginalOpposingCleanRadius.originalRadiusCutCapPair_forget
