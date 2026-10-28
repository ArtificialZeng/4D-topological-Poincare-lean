import OriginalCutMixedSourceMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalCutMixedSource
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalBoundarySelfCleaning ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing

/-- Keep SAME old full witnesses/Q/r/opposing atlas; drop ONLY the new cut Qc.
The old expanded-source ledger was retained, not replaced or relabeled. -/
theorem originalCutMixedCapReady_forget
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) (h : OriginalCutMixedCapReady T hT w g) :
    OriginalCutOpposingSelfCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases h with ⟨d0,cap,a,h⟩
  refine ⟨d0,cap,a,?_⟩
  rcases h with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,_hCutFamily⟩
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
            (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ) ∧
        Nonempty (FiniteSelfAvoidingAtlas g (Metric.closedBall (0:ℂ) r)
          ((cap '' Metric.closedBall (0:ℂ) 1)∪
            ⋃ p : MixedPairs cap g (Metric.closedBall (0:ℂ) 1)
              (ActualOriginalC3TransverseAssembly.OriginalExpandedDisk T w : Set ℂ),
              mixedCell (Q.localData p))) :=
    ⟨Q,hRec,hSelf,hClean,hFull,hFamily,r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas⟩
  exact ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,hOld⟩

theorem originalCutMixedCapPair_forget (h : originalCutMixedCapPairTarget) :
    originalCutOpposingSelfCapPairTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalCutMixedCapReady_forget T hT w g hReady⟩

end Poincare4D.ActualOriginalCutMixedSource
#print axioms Poincare4D.ActualOriginalCutMixedSource.originalCutMixedCapReady_forget
#print axioms Poincare4D.ActualOriginalCutMixedSource.originalCutMixedCapPair_forget
