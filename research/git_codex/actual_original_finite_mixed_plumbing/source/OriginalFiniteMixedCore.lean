import OriginalFiniteMixedTarget
import FiniteMixedPlumbingCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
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

/-- Retain the SAME original d0/cap/a and every old field; actual finite pairs,
physical-image injection and pointwise plumbing are all read from the previous
original witness, not added to the original theorem as success premises. -/
theorem originalFiniteMixedCapReady_of_isolated
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ g →
    ActualOriginalIsolatedMixedPlumbing.OriginalIsolatedMixedCapReady T hT w g →
    OriginalFiniteMixedCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hg hReady
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨_ha,_haR,_ha1,_hd0,_hr0,hcap,_hcapRank,_hcapInt,
    _hcapT,_hcapN,_hself,_hinv,_hdouble,_hrel,_hmark,_hcolinj,_hunit,
    _hAvoid,_hband,_hBoundary,_hhits,hpairs,_hplane,_hCompl,_hsphere,
    _hNoLeft,_hDoubleAvoid,_hNoRight,hIso,hInjective⟩
  have hFamily := finiteMixedPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap g hcap hg (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ)
    hpairs hInjective (fun p => hIso p.val.1 p.property.1 p.val.2
      p.property.2.1 p.property.2.2)
  refine ⟨d0,cap,a,?_⟩
  tauto

/-- Literal frozen original cap target; all separation data are supplied. -/
theorem originalFiniteMixedCapReadyTarget_holds : originalFiniteMixedCapReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hRank hInt hInc hD
  exact originalFiniteMixedCapReady_of_isolated T hT w g hg
    (ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReadyTarget_holds
      T hT w g hg hRank hInt hInc hD)

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.originalFiniteMixedCapReady_of_isolated
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.originalFiniteMixedCapReadyTarget_holds
