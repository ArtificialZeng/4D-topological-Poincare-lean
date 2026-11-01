import OriginalRepairedWitnessTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalRepairedCapApplication
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalProtectedFieldEuler
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction
open ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualUnitCapTorusAngularExtension ActualWhitneyBoundaryFraming

/-- Complete old witness body supplies every primitive old feed on the literal same cap. -/
theorem original_witness_old_feeds (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g d0 cap : ℂ → ieSet T (T.children 1 w).1) (aOld : ℝ) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    OriginalProtectedOldBody T hT w g d0 cap aOld →
      OriginalRepairedOldFeeds cap g (OriginalExpandedDisk T w)
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (ActualTruncatedThirdCoreIncidence.betaPt
          (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) : ℂ) aOld :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hOld => {
    positive := hOld.1
    smooth := hOld.2.2.2.2.2.1
    rank := hOld.2.2.2.2.2.2.1
    physical_interior := hOld.2.2.2.2.2.2.2.1
    collar := fun z hz => (hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz).2
    native := {
      self_transverse := hOld.2.2.2.2.2.2.2.2.1
      no_self_triples := hOld.2.2.2.2.2.2.2.2.2.1
      self_pairs_finite := hOld.2.2.2.2.2.2.2.2.2.2.1
      boundary_clean := (Classical.choose_spec (hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).2.2.1
      mixed_transverse := hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mixed_pairs_finite := hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      two_cap_one_g := hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      one_cap_two_g := hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
    mixed_interior := by
      intro x hx y hy heq
      exact ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors cap g _ aOld hOld.1
        (fun z hz y hy => hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz ⟨y,hy⟩)
        hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x y hx hy heq
    anchor_clear := by
      intro u
      rintro ⟨y,hy,heq⟩
      exact hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (u : ℂ)
        (by simpa only [Circle.norm_coe,sub_self,abs_zero] using half_pos hOld.1)
        ⟨y,hy⟩ heq.symm }

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_witness_old_feeds
