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
run_cmd liftIO <| IO.println "OLD_MIXED START"

theorem original_old_mixed_pairs_finite (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      (ActualRepairedCapNativeLedger.mixedPairs cap g (OriginalExpandedDisk T w : Set ℂ)).Finite :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_mixed_pairs_finite DONE"

theorem original_old_mixed_transverse (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      ActualOriginalMixedTransversality.PlaneMixedSurjectiveOn cap g (disk ×ˢ (OriginalExpandedDisk T w : Set ℂ)) :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_mixed_transverse DONE"

theorem original_old_two_cap_one_g (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      ∀ x∈disk,∀ x'∈disk,∀ y∈(OriginalExpandedDisk T w : Set ℂ),x≠x' → cap x=cap x' → cap x=g y → False :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_two_cap_one_g DONE"

theorem original_old_one_cap_two_g (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      ∀ x∈disk,∀ y∈(OriginalExpandedDisk T w : Set ℂ),∀ y'∈(OriginalExpandedDisk T w : Set ℂ),y≠y' → g y=g y' → cap x=g y → False :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_one_cap_two_g DONE"

theorem original_old_collar_avoids (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let aOld := Classical.choose hA
      ∀ z : ℂ,|‖z‖-1|<aOld/2 → ∀ y∈(OriginalExpandedDisk T w : Set ℂ),cap z≠g y :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    fun z hz y hy => hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz ⟨y,hy⟩

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_collar_avoids DONE"

theorem original_old_boundary_avoids (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let _aOld := Classical.choose hA
      Disjoint (cap '' disk) (g '' sphere (0 : ℂ) ((1+ActualTruncatedThirdCoreIncidence.t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) :=
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  fun hReady =>
    let hCap := Classical.choose_spec hReady
    let hA := Classical.choose_spec hCap
    let hOld := Classical.choose_spec hA
    hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open Lean Elab Command in
run_cmd liftIO <| IO.println "original_old_boundary_avoids DONE"

end Poincare4D.ActualOriginalRepairedCapApplication
