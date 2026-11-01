import OriginalRepairedOldFeedsCore
import OriginalRepairedFamily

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

/-- Pure chosen witnesses: no dependent cases motive through the complete old Ready. -/
run_cmd liftIO <| IO.println "ROOT_ORIGINAL_OUTER_TERM_START"

theorem originalRepairedCapApplicationTarget_holds : originalRepairedCapApplicationTarget :=
  fun T hT w caller hcaller =>
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    let := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    let pair := originalProtectedFieldEulerPairTarget_holds T hT w
    let F := Classical.choose pair
    let pairG := Classical.choose_spec pair
    let g := Classical.choose pairG
    let rest := Classical.choose_spec pairG
    let hFull := rest.1
    let hReady := rest.2.2.2.2.2.2
    let hCap := Classical.choose_spec hReady
    let cap := Classical.choose hCap
    let hA := Classical.choose_spec hCap
    let aOld := Classical.choose hA
    let hOld := Classical.choose_spec hA
    let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
    let old : OriginalRepairedOldFeeds cap g C c beta aOld :=
      original_old_choice_feeds T hT w g hReady
    let hgSmooth : ContMDiff IPlane JFour ∞ g := hFull.2.2.2.1
    let hC : IsCompact C := isCompact_closedBall _ _
    let hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source := fun u =>
      ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
        (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u
          (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j)))
    let G := Classical.choice
      (original_repaired_geometry cap g C hc hgSmooth hC c beta aOld old hsource)
    let family := original_repaired_family T hT w cap g hc hgSmooth hC aOld old G caller hcaller
    let R := Classical.choose family
    let hFamily := Classical.choose_spec family
    let A := Classical.choose hFamily.2.2
    let hAend := Classical.choose_spec hFamily.2.2
    ⟨F,g,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,rest.2.2.2.2.1,
      rest.2.2.2.2.2.1,hReady,
      G.openRoom,G.interiorRoom,G.clearRoom,G.anchorRoom 1,old.native,
      old.mixed_interior,G.M,G.Dold,R,hFamily.1,hFamily.2.1,A,hAend.1,hAend.2⟩

run_cmd liftIO <| IO.println "ROOT_ORIGINAL_OUTER_TERM_DONE"
end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.originalRepairedCapApplicationTarget_holds
