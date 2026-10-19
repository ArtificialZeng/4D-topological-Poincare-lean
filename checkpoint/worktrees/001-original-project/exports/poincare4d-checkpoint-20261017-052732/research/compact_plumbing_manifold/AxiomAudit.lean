import CompactPlumbingCover
import CornerHalfSpace
import InteriorHalfSpace
import OuterFaceHalfSpace
import CompactCollarAtlas

/-! A complete topological four-dimensional half-space atlas on the actual
compact signed self-plumbing quotient. Coverage is proved from the quotient,
the actual interior, the full lateral collar, and all retained outer faces.
This does not establish a smooth structure, zero framing, or an infinite tower. -/

noncomputable section

open scoped Manifold

namespace Poincare4D.CompactPlumbingManifold

open Set Metric Topology GlobalSelfPlumbing
open GlobalPlumbingInterior GlobalPlumbingBoundaryDefs GlobalPlumbingInwardHeight

abbrev Model := EuclideanHalfSpace 4

theorem interior_covered (negative : Bool) (x : Space negative)
    (hx : x ∈ interiorSet negative) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model, x ∈ e.source := by
  have h : x ∈ ⋃ i : GlobalPlumbingInteriorAtlas.ChartIndex,
      (InteriorHalfSpace.ambientChart negative i).source := by
    rw [InteriorHalfSpace.iUnion_ambientChart_source]
    exact hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact ⟨InteriorHalfSpace.ambientChart negative i, hi⟩

theorem side_covered (negative : Bool) (x : Space negative)
    (hx : x ∈ sideBoundary negative) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model, x ∈ e.source := by
  obtain ⟨i, hi⟩ := CompactCollarAtlas.target_covered negative
    ⟨x, sideBoundary_subset_offCoreAndCollar negative hx⟩
  exact ⟨CompactCollarAtlas.ambientChart negative i, hi⟩

theorem corner_covered (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : Plane)‖ = 3) (hnormal : ‖(p.2 : Plane)‖ = normalRadius) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model,
      outsideInclusion negative p ∈ e.source := by
  let z : sphere (0 : Plane) 3 := ⟨p.1.val, mem_sphere_zero_iff_norm.mpr hbase⟩
  let w : sphere (0 : Plane) normalRadius :=
    ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hnormal⟩
  obtain ⟨c, d, h⟩ := CompactAtlasModels.exists_outerCornerChart negative z w
  exact ⟨CompactAtlasModels.outerCornerChart negative c d, h⟩

/-- Both single faces and their intersection are covered, including the
radius-two line and zero normal coordinate on the outer base face. -/
theorem retained_boundary_covered (negative : Bool) (p : Outside)
    (hbase₂ : 2 ≤ ‖(p.1 : Plane)‖)
    (hface : ‖(p.1 : Plane)‖ = 3 ∨ ‖(p.2 : Plane)‖ = normalRadius) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model,
      outsideInclusion negative p ∈ e.source := by
  by_cases hbase : ‖(p.1 : Plane)‖ = 3
  · by_cases hn : ‖(p.2 : Plane)‖ < normalRadius
    · obtain ⟨c, hc⟩ := OuterFaceHalfSpace.exists_baseFaceChartH4 negative p hbase hn
      exact ⟨OuterFaceHalfSpace.baseFaceChartH4 negative c, hc⟩
    · have he : ‖(p.2 : Plane)‖ = normalRadius :=
        le_antisymm (mem_closedBall_zero_iff.mp p.2.property) (le_of_not_gt hn)
      exact corner_covered negative p hbase he
  · have hb : ‖(p.1 : Plane)‖ < 3 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property.1) hbase
    have hn : ‖(p.2 : Plane)‖ = normalRadius := hface.resolve_left hbase
    obtain ⟨c, hc⟩ := OuterFaceHalfSpace.exists_normalFaceChartH4 negative p hb hbase₂ hn
    exact ⟨OuterFaceHalfSpace.normalFaceChartH4 negative c, hc⟩

/-- Every point of the actual compact quotient has a genuine open local
homeomorphism to Mathlib's standard four-dimensional closed half-space. -/
theorem exists_chart (negative : Bool) (x : Space negative) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model, x ∈ e.source := by
  rcases CompactPlumbingCover.space_cases negative x with hi | hs | ⟨p, he, hb, hf⟩
  · exact interior_covered negative x hi
  · exact side_covered negative x hs
  · rw [← he]
    exact retained_boundary_covered negative p hb hf

def chosenChart (negative : Bool) (x : Space negative) :
    OpenPartialHomeomorph (Space negative) Model := Classical.choose (exists_chart negative x)

theorem chosenChart_mem_source (negative : Bool) (x : Space negative) :
    x ∈ (chosenChart negative x).source := Classical.choose_spec (exists_chart negative x)

/-- The atlas uses the existing quotient topology; all charts and all source
coverage have been constructed above. This is a topological boundary atlas. -/
@[instance_reducible]
def chartedSpace (negative : Bool) : ChartedSpace Model (Space negative) where
  atlas := range (chosenChart negative)
  chartAt x := chosenChart negative x
  mem_chart_source x := chosenChart_mem_source negative x
  chart_mem_atlas x := mem_range_self x

/-- Compactness and the constructed atlas give the required countability
property for the existing quotient topology. -/
theorem secondCountableSpace (negative : Bool) : SecondCountableTopology (Space negative) := by
  let : ChartedSpace Model (Space negative) := chartedSpace negative
  let : SecondCountableTopology Model := by
    change SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (Space negative)

/-- Compatibility at regularity zero is the topological manifold structure;
no positive differentiability of the corner-flattening map is asserted. -/
theorem isManifold_zero (negative : Bool) :
    letI := chartedSpace negative
    IsManifold (𝓡∂ 4) 0 (Space negative) := by
  infer_instance

end Poincare4D.CompactPlumbingManifold

#print axioms Poincare4D.CompactPlumbingManifold.Model
#print axioms Poincare4D.CompactPlumbingManifold.interior_covered
#print axioms Poincare4D.CompactPlumbingManifold.side_covered
#print axioms Poincare4D.CompactPlumbingManifold.corner_covered
#print axioms Poincare4D.CompactPlumbingManifold.retained_boundary_covered
#print axioms Poincare4D.CompactPlumbingManifold.exists_chart
#print axioms Poincare4D.CompactPlumbingManifold.chosenChart
#print axioms Poincare4D.CompactPlumbingManifold.chosenChart_mem_source
#print axioms Poincare4D.CompactPlumbingManifold.chartedSpace
#print axioms Poincare4D.CompactPlumbingManifold.secondCountableSpace
#print axioms Poincare4D.CompactPlumbingManifold.isManifold_zero
