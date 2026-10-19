import Poincare4D.DumbbellBoundaryCover
import Poincare4D.CutSeamEdgeChart
import Poincare4D.HalfSpaceChartBoundary
import Poincare4D.SphereTubeSideChart

/-! Actual ambient pair charts on the entire marked dumbbell boundary.
All three geometric families and their exhaustive coverage are proved
constructions for the same original sphereBall. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellLocalFlatness
open Set Metric Topology
abbrev S3 := CocoreSphereChart.S3
abbrev Spatial := HalfSpaceChartBoundary.Spatial

/-- Every point of the actual ambient frontier has an ambient half-space
chart. The predicate holds on the whole chart source for the entire ball. -/
theorem exists_frontier_halfSpace_chart (negative : Bool) (x : S3)
    (hx : x ∈ frontier (range (CutDumbbell.sphereBall negative))) :
    ∃ e : OpenPartialHomeomorph S3 Spatial,
      x ∈ e.source ∧ e x = ((0,0),0) ∧
      ∀ y ∈ e.source, y ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e y).1.2 := by
  rcases DumbbellBoundaryCover.frontier_cases negative x hx with hf | he | ht
  · obtain ⟨b,p,hp,ha,rfl⟩ := hf
    exact FootAwayHalfSpace.exists_foot_away_halfSpace_chart negative b p hp ha
  · obtain ⟨b,w,rfl⟩ := he
    exact CutSeamEdgeChart.exists_edge_halfSpace_chart negative b w
  · obtain ⟨t,w,h0,h1,rfl⟩ := ht
    exact SphereTubeSideChart.exists_sphereTube_side_halfSpace_chart negative t h0 h1 w

/-- The complete original marked S2 is locally the coordinate plane in
the same original S3, and the two ball sides have their exact meanings.
No collar, ambient standardness, or chart-existence hypothesis is added. -/
theorem exists_marked_boundary_chart (negative : Bool) (x : S3)
    (hx : x ∈ range (CutDumbbell.sphereBoundary negative)) :
    ∃ e : OpenPartialHomeomorph S3 Spatial,
      x ∈ e.source ∧ e x = ((0,0),0) ∧
      (∀ y ∈ e.source, y ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e y).1.2) ∧
      (∀ y ∈ e.source, y ∈ range (CutDumbbell.sphereBoundary negative) ↔ (e y).1.2 = 0) ∧
      (∀ y ∈ e.source, y ∈ interior (range (CutDumbbell.sphereBall negative)) ↔ 0 < (e y).1.2) ∧
      e '' (e.source ∩ range (CutDumbbell.sphereBoundary negative)) =
        e.target ∩ {p : Spatial | p.1.2 = 0} := by
  rw [CutDumbbell.range_sphereBoundary] at hx
  obtain ⟨e,he,hzero,hA⟩ := exists_frontier_halfSpace_chart negative x hx
  refine ⟨e,he,hzero,hA,?_,?_,?_⟩
  · intro y hy
    rw [CutDumbbell.range_sphereBoundary]
    exact HalfSpaceChartBoundary.mem_frontier_iff e _ hA hy
  · intro y hy
    exact HalfSpaceChartBoundary.mem_interior_iff e _ hA hy
  · rw [CutDumbbell.range_sphereBoundary]
    exact HalfSpaceChartBoundary.image_frontier e _ hA

end Poincare4D.DumbbellLocalFlatness
