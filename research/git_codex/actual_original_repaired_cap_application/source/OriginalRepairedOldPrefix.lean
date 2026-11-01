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
run_cmd liftIO <| IO.println "OLD_PREFIX START"

theorem original_old_rank (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      ∀ z∈disk,Injective (mfderiv IPlane JFour cap z) :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_rank DONE"

theorem original_old_interior (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      ∀ z : ℂ,JFour.IsInteriorPoint (cap z) :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_interior DONE"

theorem original_old_collar (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let aOld := Classical.choose hA
      ∀ z : ℂ,|‖z‖-1|<aOld/2 → cap z=(ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) (z,(ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) : ℂ)) :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    fun z hz => (hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz).2

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_collar DONE"

theorem original_old_self_transverse (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      NativeSelfTransverse cap disk :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_self_transverse DONE"

theorem original_old_no_self_triples (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      selfTriples cap disk=∅ :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_no_self_triples DONE"

theorem original_old_self_pairs_finite (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      (selfPairs cap disk).Finite :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_self_pairs_finite DONE"

end Poincare4D.ActualOriginalRepairedCapApplication
