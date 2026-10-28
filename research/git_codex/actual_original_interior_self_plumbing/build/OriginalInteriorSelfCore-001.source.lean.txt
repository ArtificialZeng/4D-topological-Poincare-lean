import OriginalInteriorSelfTarget
import InteriorSelfPlumbingCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualImmersionSelfPairs

/-- Add actual interior self-plumbing to the SAME original cap, keeping the
SAME chosen finite mixed family and every prior full-source recognition field. -/
theorem originalInteriorSelfCapReady_of_closed
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1)
    (hReady : ActualOriginalClosedMixedPairs.OriginalClosedMixedPairCapReady T hT w g) :
    OriginalInteriorSelfCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨_ha,_haR,_ha1,_hd0,_hr0,hcap,_hcapRank,hcapInt,
    hcapT,hcapN,_hself,_hinv,_hdouble,_hrel,_hmark,_hcolinj,_hunit,
    _hAvoid,_hband,_hBoundary,_hhits,_hpairs,_hplane,_hCompl,_hsphere,
    _hNoLeft,_hDoubleAvoid,_hNoRight,_hIso,_hInjective,Q,hRec⟩
  have hSelf := interiorSelfPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap hcap (closedBall (0:ℂ) 1) (isCompact_closedBall _ _)
    (fun z _ => hcapInt z) hcapT hcapN
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) := ⟨Q,hRec,hSelf⟩
  refine ⟨d0,cap,a,?_⟩
  tauto

/-- Literal frozen original cap target; all separation data are supplied. -/
theorem originalInteriorSelfCapReadyTarget_holds : originalInteriorSelfCapReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hRank hInt hInc hD
  exact originalInteriorSelfCapReady_of_closed T hT w g
    (ActualOriginalClosedMixedPairs.originalClosedMixedPairCapReadyTarget_holds
      T hT w g hg hRank hInt hInc hD)

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapReady_of_closed
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapReadyTarget_holds
