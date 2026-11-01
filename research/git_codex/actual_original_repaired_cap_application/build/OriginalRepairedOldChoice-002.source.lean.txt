import OriginalRepairedApplicationTarget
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

/-- Small typed leaf: only the old existential choice prefix, no new dependent repair data. -/
theorem original_old_choice_basic (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g : ℂ → ieSet T (T.children 1 w).1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ hReady : OriginalProtectedFieldEulerReady T hT w g,
      let hCap := Classical.choose_spec hReady
      let cap := Classical.choose hCap
      let hA := Classical.choose_spec hCap
      let aOld := Classical.choose hA
      0 < aOld ∧ ContMDiff IPlane JFour ∞ cap := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hReady
  let hCap := Classical.choose_spec hReady
  let hA := Classical.choose_spec hCap
  have hOld := Classical.choose_spec hA
  exact ⟨hOld.1,hOld.2.2.2.2.2.1⟩

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_old_choice_basic
