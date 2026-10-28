import OriginalClosedMixedPairTarget
import ClosedMixedPairCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalClosedMixedPairs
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

/-- Retain the SAME original cap and SAME chosen finite family. The chart
pair recognitions are supplied for that family's existing localData, without
modifying its radii, source footprints, neighborhoods or compact support. -/
theorem originalClosedMixedPairCapReady_of_finite
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1)
    (hReady : ActualOriginalFiniteMixedPlumbing.OriginalFiniteMixedCapReady T hT w g) :
    OriginalClosedMixedPairCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨_ha,_haR,_ha1,_hd0,_hr0,_hcap,_hcapRank,_hcapInt,
    _hcapT,_hcapN,_hself,_hinv,_hdouble,_hrel,_hmark,_hcolinj,_hunit,
    _hAvoid,_hband,_hBoundary,_hhits,_hpairs,_hplane,_hCompl,_hsphere,
    _hNoLeft,_hDoubleAvoid,_hNoRight,_hIso,_hInjective,hFamily⟩
  obtain ⟨Q⟩ := hFamily
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      ∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p)) :=
    ⟨Q,finiteMixedPairRecognitionTarget_holds (ieSet T (T.children 1 w).1)
      cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ) Q⟩
  refine ⟨d0,cap,a,?_⟩
  tauto

/-- Literal frozen original cap target; all separation data are supplied. -/
theorem originalClosedMixedPairCapReadyTarget_holds : originalClosedMixedPairCapReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hRank hInt hInc hD
  exact originalClosedMixedPairCapReady_of_finite T hT w g
    (ActualOriginalFiniteMixedPlumbing.originalFiniteMixedCapReadyTarget_holds
      T hT w g hg hRank hInt hInc hD)

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.originalClosedMixedPairCapReady_of_finite
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.originalClosedMixedPairCapReadyTarget_holds
