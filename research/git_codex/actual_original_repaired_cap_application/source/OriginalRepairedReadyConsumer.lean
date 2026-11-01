import OriginalRepairedReadyTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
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

theorem original_repaired_from_ready : originalRepairedFromReadyTarget :=
  fun T hT w =>
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    let := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    fun g hgSmooth hReady caller hcaller =>
    let hCap := Classical.choose_spec hReady
    let cap := Classical.choose hCap
    let hA := Classical.choose_spec hCap
    let aOld := Classical.choose hA
    let hOld := Classical.choose_spec hA
    let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
    let old : OriginalRepairedOldFeeds cap g C c beta aOld :=
      original_old_choice_feeds T hT w g hReady
    let hC : IsCompact C := isCompact_closedBall _ _
    let hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source := fun u =>
      ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
        (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u
          (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j)))
    let G := Classical.choice
      (original_repaired_geometry cap g C hc hgSmooth hC c beta aOld old hsource)
    ⟨G.openRoom,G.interiorRoom,G.clearRoom,G.anchorRoom 1,old.native,
      old.mixed_interior,G.M,G.Dold,
      original_repaired_family T hT w cap g hc hgSmooth hC aOld old G caller hcaller⟩

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_repaired_from_ready
