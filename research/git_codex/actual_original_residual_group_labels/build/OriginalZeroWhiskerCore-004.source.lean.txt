import OriginalZeroWhiskerLiteral
import NullMeridianLabel
import SphereArcLift
import WhitneyCircleLoopAdapter

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
namespace Poincare4D.ActualOriginalResidualGroupLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open DifferentialGeometry.Topology (CellBoundary)
open WhiskeredWhitney
open ActualOriginalResidualWhiskerLabels

theorem cellBoundaryThree_simplyConnected : SimplyConnectedSpace (CellBoundary 3) := by
  have hSphere : ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖=1} : Set _) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    simp
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    sphereTwo_source_simplyConnected
  exact (Homeomorph.setCongr hSphere).toHomotopyEquiv.simplyConnectedSpace

theorem originalCentralResidualWhiskerEqualityTarget_holds :
    originalCentralResidualWhiskerEqualityTarget := by
  intro T hT i
  let := lChartedSpace (ieFamily T i)
  let := lIsManifold (ieFamily T i)
  intro k β d κ δ a b c hκ hκR hκ4 hδ hδpi hProf hcol S0 hS0 x hx qL qU R hR f y hdy
  let : SimplyConnectedSpace (CellBoundary 3) := cellBoundaryThree_simplyConnected
  let : ContractibleSpace (closedBall (0:ℂ) R) :=
    (convex_closedBall (0:ℂ) R).contractibleSpace ⟨0,mem_closedBall_self hR.le⟩
  obtain ⟨hSL,hSU,P,hP⟩ := actual_original_central_residual_phase_nullity
    T hT i k β d κ δ a b hκ hκR hκ4 hδ hδpi hProf hcol S0 hS0 x hx
  have hL : S0 qL=f y := hSL.trans hdy
  have hU : S0 qU=f y := hSU.trans hdy
  have hPN : ((P.map S0.continuous).cast rfl (hL.trans hU.symm)).Homotopic
      (Path.refl (S0 qL)) := by
    have hc := hP.pathCast hSL hSL
    convert hc using 1
    · rfl
    · apply Path.ext
      funext t
      exact hSL
  refine ⟨hL,hU,?_⟩
  intro W pL pU q
  exact actual_null_meridian_label (CellBoundary 3) (closedBall (0:ℂ) R) (ieSet T i)
    S0 f W qL qU y hL hU P hPN pL pU q

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.originalCentralResidualWhiskerEqualityTarget_holds
