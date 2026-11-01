import OriginalRepairedOldPrefix
import OriginalRepairedOldMixed
import OriginalRepairedOldClean
import MarkedBoundaryFrameMain
import MixedSourceGeometry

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

/-- Assemble only small typed OLD projections, with no dependent rcases motive. -/
theorem original_old_choice_feeds (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let aOld := Classical.choose hA
      OriginalRepairedOldFeeds cap g (OriginalExpandedDisk T w)
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (ActualTruncatedThirdCoreIncidence.betaPt
          (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) : ℂ) aOld :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let cap := Classical.choose hCap
    let hA := Classical.choose_spec hCap
    let aOld := Classical.choose hA
    let basic := original_old_choice_basic T hT w g hReady
    {
      positive := basic.1
      smooth := basic.2
      rank := original_old_rank T hT w g hReady
      physical_interior := original_old_interior T hT w g hReady
      collar := original_old_collar T hT w g hReady
      native := {
        self_transverse := original_old_self_transverse T hT w g hReady
        no_self_triples := original_old_no_self_triples T hT w g hReady
        self_pairs_finite := original_old_self_pairs_finite T hT w g hReady
        boundary_clean := original_old_boundary_clean T hT w g hReady
        mixed_transverse := original_old_mixed_transverse T hT w g hReady
        mixed_pairs_finite := original_old_mixed_pairs_finite T hT w g hReady
        two_cap_one_g := original_old_two_cap_one_g T hT w g hReady
        one_cap_two_g := original_old_one_cap_two_g T hT w g hReady }
      mixed_interior := by
        intro x hx y hy heq
        exact ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors cap g _ aOld basic.1
          (original_old_collar_avoids T hT w g hReady)
          (original_old_boundary_avoids T hT w g hReady) x y hx hy heq
      anchor_clear := by
        intro u
        rintro ⟨y,hy,heq⟩
        exact original_old_collar_avoids T hT w g hReady (u : ℂ)
          (by simpa only [Circle.norm_coe,sub_self,abs_zero] using half_pos basic.1)
          y hy heq.symm }

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_old_choice_feeds
