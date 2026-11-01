import OriginalRepairedOldFeedsTarget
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


open Lean Elab Command in
run_cmd liftIO <| IO.println "OLD_CLEAN START"

theorem original_old_boundary_clean (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      ActualOriginalBoundarySelfCleaning.BoundarySelfClean cap :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    (Classical.choose_spec (hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_boundary_clean DONE"

end Poincare4D.ActualOriginalRepairedCapApplication
