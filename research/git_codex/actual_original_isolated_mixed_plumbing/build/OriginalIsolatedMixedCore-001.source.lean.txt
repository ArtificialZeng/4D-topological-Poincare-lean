import OriginalIsolatedMixedTarget
import IsolatedMixedPlumbingCore
import MixedSourceGeometry

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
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

/-- Enrich the SAME original d0/cap/a, without a new map or source label. Both
actual source uniqueness and source interior are derived from the true existing
mixed-triple/collar/opposing-boundary clauses before instantiating plumbing. -/
theorem originalIsolatedMixedCapReady_of_joint
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ContMDiff IPlane JFour ∞ g →
    ActualOriginalJointMixedTriples.OriginalJointMixedCapReady T hT w g →
    OriginalIsolatedMixedCapReady T hT w g := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hg hReady
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨ha,_haR,_ha1,_hd0,_hr0,hcap,_hcapRank,hcapInt,
    _hcapT,_hcapN,_hself,_hinv,_hdouble,_hrel,_hmark,_hcolinj,_hunit,
    hAvoid,_hband,hBoundary,_hhits,_hpairs,_hplane,hCompl,_hsphere,
    hNoLeft,_hDoubleAvoid,hNoRight⟩
  let S := closedBall (0:ℂ) 1
  let K : Set ℂ := OriginalExpandedDisk T w
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  have hIso : ∀ x∈S, ∀ y∈K, ∀ heq : cap x=g y,
      Nonempty (IsolatedMixedPlumbing cap g S K x y (cap x)) := by
    intro x hx y hy heq
    obtain ⟨hUniqueLeft,hUniqueRight⟩ := mixed_source_unique cap g S K
      hNoLeft hNoRight x y hx hy heq
    obtain ⟨hxInt,hyInt⟩ := mixed_source_interiors cap g R a ha
      (fun z hz y hy => hAvoid z hz ⟨y,hy⟩) hBoundary x y hx hy heq
    have hNative := nativeComplementaryDifferenceTarget_holds
      (ieSet T (T.children 1 w).1) cap g x y heq.symm (hCompl x hx y hy heq.symm)
    exact isolatedMixedPlumbingTarget_holds (ieSet T (T.children 1 w).1)
      cap g hcap hg S K (isCompact_closedBall _ _) (isCompact_closedBall _ _)
      x y (cap x) rfl heq.symm hxInt hyInt (hcapInt x) hNative hUniqueLeft hUniqueRight
  have hInjective := mixed_source_pair_image_injective cap g S K hNoLeft hNoRight
  refine ⟨d0,cap,a,?_⟩
  tauto

/-- All original successful-cap/unique-branch/interior/plumbing inputs are
supplied. Only the literal original hypotheses of the frozen target remain. -/
theorem originalIsolatedMixedCapReadyTarget_holds : originalIsolatedMixedCapReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hRank hInt hInc hD
  exact originalIsolatedMixedCapReady_of_joint T hT w g hg
    (ActualOriginalJointMixedTriples.originalJointMixedCapReadyTarget_holds
      T hT w g hg hRank hInt hInc hD)

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReady_of_joint
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReadyTarget_holds
