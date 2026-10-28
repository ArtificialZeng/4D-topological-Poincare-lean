import OriginalSelfPhysicalTarget
import FiniteSelfPhysicalCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalBoundarySelfCleaning ActualOriginalInteriorSelfPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs

/-- Keep SAME actual original cap/d0/a and SAME existing mixed Q, including
its actual charts/radii and recognitions. Only new finite SELF models are chosen. -/
theorem originalSelfPhysicalCapReady_of_boundary
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1)
    (hReady : OriginalBoundaryCleanCapReady T hT w g) :
    OriginalSelfPhysicalCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨_ha,_haR,_ha1,_hd0,_hr0,hcap,_hcapRank,_hcapInt,
    _hcapT,hcapN,_hself,_hinv,hdouble,_hrel,_hmark,_hcolinj,_hunit,
    _hAvoid,_hband,_hBoundary,_hhits,_hpairs,_hplane,_hCompl,_hsphere,
    _hNoLeft,_hDoubleAvoid,_hNoRight,_hIso,_hInjective,Q,hRec,hSelf,hClean,hFull⟩
  have hFamily := finiteSelfPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap g hcap (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ)
    Q hdouble hcapN hFull
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧ BoundarySelfClean cap ∧
      FullSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) Q) := ⟨Q,hRec,hSelf,hClean,hFull,hFamily⟩
  refine ⟨d0,cap,a,?_⟩
  tauto

/-- Exact original ANY-g target, all generic finite/self inputs supplied. -/
theorem originalSelfPhysicalCapReadyTarget_holds : originalSelfPhysicalCapReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hRank hInt hInc hD
  exact originalSelfPhysicalCapReady_of_boundary T hT w g
    (originalBoundaryCleanCapReadyTarget_holds T hT w g hg hRank hInt hInc hD)

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapReady_of_boundary
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapReadyTarget_holds
