import CompactBoundaryIdentification
import OuterFaceBoundaryCharts
import CompactPlumbingCover

/-! A full E3 atlas on the actual boundary of the compact signed plumbing
quotient. Actual quotient representatives and the retained radius-two line
are included in the coverage proof. No boundary atlas is assumed. -/

noncomputable section

open scoped Manifold

namespace Poincare4D.CompactBoundaryAtlas

open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

abbrev Model := EuclideanSpace ℝ (Fin 3)

theorem retained_covered (negative : Bool) (x : BoundarySpace negative) (p : Outside)
    (hp : outsideInclusion negative p = x.val)
    (hbase₂ : 2 ≤ ‖(p.1 : Plane)‖)
    (hface : ‖(p.1 : Plane)‖ = 3 ∨ ‖(p.2 : Plane)‖ = normalRadius) :
    ∃ e : OpenPartialHomeomorph (BoundarySpace negative) Model, x ∈ e.source := by
  by_cases hb : ‖(p.1 : Plane)‖ = 3
  · by_cases hn : ‖(p.2 : Plane)‖ < normalRadius
    · obtain ⟨c, hc⟩ := OuterBoundaryIdentification.exists_baseFaceE3Chart
        negative x p hp.symm hb hn
      exact ⟨OuterBoundaryIdentification.baseFaceE3Chart negative c, hc⟩
    · have hn' : ‖(p.2 : Plane)‖ = normalRadius :=
        le_antisymm (mem_closedBall_zero_iff.mp p.2.property) (le_of_not_gt hn)
      exact CompactBoundaryIdentification.exists_cornerBoundaryChart negative x p hp hb hn'
  · have hb' : ‖(p.1 : Plane)‖ < 3 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property.1) hb
    have hn : ‖(p.2 : Plane)‖ = normalRadius := hface.resolve_left hb
    obtain ⟨c, hc⟩ := OuterBoundaryIdentification.exists_normalFaceE3Chart
      negative x p hp.symm hb' hbase₂ hn
    exact ⟨OuterBoundaryIdentification.normalFaceE3Chart negative c, hc⟩

/-- Every actual boundary point, including both faces and the old outer
corners, belongs to the source of a constructed Euclidean boundary chart. -/
theorem exists_chart (negative : Bool) (x : BoundarySpace negative) :
    ∃ e : OpenPartialHomeomorph (BoundarySpace negative) Model, x ∈ e.source := by
  rcases CompactPlumbingCover.boundary_cases negative x.val x.property with
      hs | ⟨p, hp, hb, hf⟩
  · exact CompactBoundaryIdentification.exists_collarBoundaryChart negative x hs
  · exact retained_covered negative x p hp hb hf

def chosenChart (negative : Bool) (x : BoundarySpace negative) :
    OpenPartialHomeomorph (BoundarySpace negative) Model := Classical.choose (exists_chart negative x)

theorem chosenChart_mem_source (negative : Bool) (x : BoundarySpace negative) :
    x ∈ (chosenChart negative x).source := Classical.choose_spec (exists_chart negative x)

/-- This atlas uses the actual boundary's existing subtype topology. -/
@[instance_reducible]
def chartedSpace (negative : Bool) : ChartedSpace Model (BoundarySpace negative) where
  atlas := range (chosenChart negative)
  chartAt x := chosenChart negative x
  mem_chart_source x := chosenChart_mem_source negative x
  chart_mem_atlas x := mem_range_self x

theorem secondCountableSpace (negative : Bool) :
    SecondCountableTopology (BoundarySpace negative) := by
  let : ChartedSpace Model (BoundarySpace negative) := chartedSpace negative
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (BoundarySpace negative)

theorem isManifold_zero (negative : Bool) :
    letI := chartedSpace negative
    IsManifold (𝓡 3) 0 (BoundarySpace negative) := by
  infer_instance

/-- The physical boundary itself has no boundary in its constructed
three-dimensional Euclidean atlas. -/
theorem boundaryless (negative : Bool) :
    letI := chartedSpace negative
    BoundarylessManifold (𝓡 3) (BoundarySpace negative) := by
  infer_instance

end Poincare4D.CompactBoundaryAtlas

#print axioms Poincare4D.CompactBoundaryAtlas.Model
#print axioms Poincare4D.CompactBoundaryAtlas.retained_covered
#print axioms Poincare4D.CompactBoundaryAtlas.exists_chart
#print axioms Poincare4D.CompactBoundaryAtlas.chosenChart
#print axioms Poincare4D.CompactBoundaryAtlas.chosenChart_mem_source
#print axioms Poincare4D.CompactBoundaryAtlas.chartedSpace
#print axioms Poincare4D.CompactBoundaryAtlas.secondCountableSpace
#print axioms Poincare4D.CompactBoundaryAtlas.isManifold_zero
#print axioms Poincare4D.CompactBoundaryAtlas.boundaryless
