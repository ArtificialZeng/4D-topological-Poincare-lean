import Poincare4D.CutSeamEdgeChart
import Poincare4D.HalfSpaceChartBoundary
import Poincare4D.DumbbellBoundary

/-! The actual marked sphere boundary is flattened at every original
attaching-circle point. All chart and whole-ball membership hypotheses
are supplied by the explicit geometric construction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamEdgeBoundary
open Set Metric Topology
open GlobalSelfPlumbing

def endpoint (negative b : Bool)
    (w : sphere (0:Plane) (ExplicitPeriodicTube.radius negative)) : CocoreSphereChart.S3 :=
  CutParentCocore.sphereCocore negative b
    (ActualParentKirbyBridge.tubeCutDisk negative ⟨w.val,sphere_subset_closedBall w.property⟩)

/-- An actual ambient chart at every original attaching-circle point,
flattening the full marked boundary and identifying the two ball sides. -/
theorem exists_edge_boundary_chart (negative b : Bool)
    (w : sphere (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    ∃ e : OpenPartialHomeomorph CocoreSphereChart.S3 HalfSpaceChartBoundary.Spatial,
      endpoint negative b w ∈ e.source ∧ e (endpoint negative b w) = ((0,0),0) ∧
      (∀ x ∈ e.source, x ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e x).1.2) ∧
      (∀ x ∈ e.source, x ∈ range (CutDumbbell.sphereBoundary negative) ↔ (e x).1.2 = 0) ∧
      (∀ x ∈ e.source, x ∈ interior (range (CutDumbbell.sphereBall negative)) ↔ 0 < (e x).1.2) ∧
      e '' (e.source ∩ range (CutDumbbell.sphereBoundary negative)) =
        e.target ∩ {p : HalfSpaceChartBoundary.Spatial | p.1.2 = 0} := by
  obtain ⟨e,hx,he,hA⟩ := CutSeamEdgeChart.exists_edge_halfSpace_chart negative b w
  refine ⟨e,hx,he,hA,?_,?_,?_⟩
  · intro x hx
    rw [CutDumbbell.range_sphereBoundary]
    exact HalfSpaceChartBoundary.mem_frontier_iff e _ hA hx
  · intro x hx
    exact HalfSpaceChartBoundary.mem_interior_iff e _ hA hx
  · rw [CutDumbbell.range_sphereBoundary]
    exact HalfSpaceChartBoundary.image_frontier e _ hA

end Poincare4D.CutSeamEdgeBoundary
