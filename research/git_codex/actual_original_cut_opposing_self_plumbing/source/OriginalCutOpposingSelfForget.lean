import OriginalCutOpposingSelfMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalBoundarySelfCleaning ActualOriginalOpposingCleanRadius

/-- Drop only the opposing atlas; SAME cap/d0/a/Q/r and all old source fields.
No whole-K recognition is relabeled a whole-cut-disk recognition. -/
theorem originalCutOpposingSelfCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalCutOpposingSelfCapReady T hT w g) :
    OriginalRadiusCutCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,_hAtlas⟩
  have hOld : ∃ Q : FiniteMixedPlumbingFamily cap g (Metric.closedBall (0:ℂ) 1)
      (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) ∧ BoundarySelfClean cap ∧
      FullSelfPlumbingOn cap (Metric.closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (Metric.closedBall (0:ℂ) 1)
        (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ) Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+ActualTruncatedThirdCoreIncidence.t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
          (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
          ‖p.val.2‖<r) ∧ CutBoundaryClean g r
            (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ) :=
    ⟨Q,hRec,hSelf,hClean,hFull,hFamily,r,hrLo,hrHi,hMixed,hCutClean⟩
  exact ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,hOld⟩

theorem originalCutOpposingSelfCapPair_forget (h : originalCutOpposingSelfCapPairTarget) :
    originalRadiusCutCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCutOpposingSelfCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapReady_forget
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapPair_forget
