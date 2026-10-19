import CompactBoundaryIdentification
import OuterFaceBoundaryCharts
import InteriorHalfSpace
import CompactPlumbingCover

/-! A complete ambient half-space atlas whose zero-normal slice is exactly
the actual physical plumbing boundary. Both manifold boundary and interior
are identified using the constructed compatible charts. -/

noncomputable section

open scoped Manifold

namespace Poincare4D.BoundaryCompatibleAtlas

open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GlobalPlumbingInterior GlobalPlumbingInwardHeight HalfSpaceBoundaryRestriction

abbrev Model := EuclideanHalfSpace 4

theorem interiorChart_compatible (negative : Bool) (i : GlobalPlumbingInteriorAtlas.ChartIndex) :
    Compatible (InteriorHalfSpace.ambientChart negative i) (boundarySet negative) := by
  intro x hx
  have hp := InteriorHalfSpace.ambientChart_normal_pos negative i x hx
  have hi := InteriorHalfSpace.ambientChart_source_subset negative i hx
  constructor
  · intro hz
    linarith
  · intro hb
    exact (hb hi).elim

theorem retained_covered (negative : Bool) (p : Outside)
    (hbase₂ : 2 ≤ ‖(p.1 : Plane)‖)
    (hface : ‖(p.1 : Plane)‖ = 3 ∨ ‖(p.2 : Plane)‖ = normalRadius) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model,
      outsideInclusion negative p ∈ e.source ∧ Compatible e (boundarySet negative) := by
  by_cases hb : ‖(p.1 : Plane)‖ = 3
  · by_cases hn : ‖(p.2 : Plane)‖ < normalRadius
    · obtain ⟨c, hc⟩ := OuterFaceHalfSpace.exists_baseFaceChartH4 negative p hb hn
      exact ⟨OuterFaceHalfSpace.baseFaceChartH4 negative c, hc,
        OuterBoundaryIdentification.baseFaceCompatible negative c⟩
    · have hn' : ‖(p.2 : Plane)‖ = normalRadius :=
        le_antisymm (mem_closedBall_zero_iff.mp p.2.property) (le_of_not_gt hn)
      let z : sphere (0 : Plane) 3 := ⟨p.1.val, mem_sphere_zero_iff_norm.mpr hb⟩
      let w : sphere (0 : Plane) normalRadius :=
        ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hn'⟩
      obtain ⟨c, d, hc⟩ := CompactAtlasModels.exists_outerCornerChart negative z w
      exact ⟨CompactAtlasModels.outerCornerChart negative c d, hc,
        CompactBoundaryIdentification.cornerChart_compatible negative c d⟩
  · have hb' : ‖(p.1 : Plane)‖ < 3 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property.1) hb
    have hn : ‖(p.2 : Plane)‖ = normalRadius := hface.resolve_left hb
    obtain ⟨c, hc⟩ := OuterFaceHalfSpace.exists_normalFaceChartH4 negative p hb' hbase₂ hn
    exact ⟨OuterFaceHalfSpace.normalFaceChartH4 negative c, hc,
      OuterBoundaryIdentification.normalFaceCompatible negative c⟩

/-- Complete actual source coverage, together with whole-source boundary
compatibility. Neither property is an assumed geometric input. -/
theorem exists_chart (negative : Bool) (x : Space negative) :
    ∃ e : OpenPartialHomeomorph (Space negative) Model,
      x ∈ e.source ∧ Compatible e (boundarySet negative) := by
  rcases CompactPlumbingCover.space_cases negative x with hi | hs | ⟨p, hp, hb, hf⟩
  · obtain ⟨i, he⟩ := InteriorHalfSpace.exists_ambientChart negative x hi
    exact ⟨InteriorHalfSpace.ambientChart negative i, he, interiorChart_compatible negative i⟩
  · obtain ⟨i, he⟩ := CompactCollarAtlas.target_covered negative
      ⟨x, sideBoundary_subset_offCoreAndCollar negative hs⟩
    exact ⟨CompactCollarAtlas.ambientChart negative i, he,
      CompactBoundaryIdentification.collarChart_compatible negative i⟩
  · rw [← hp]
    exact retained_covered negative p hb hf

def chosenChart (negative : Bool) (x : Space negative) :
    OpenPartialHomeomorph (Space negative) Model := Classical.choose (exists_chart negative x)

theorem chosenChart_mem_source (negative : Bool) (x : Space negative) :
    x ∈ (chosenChart negative x).source := (Classical.choose_spec (exists_chart negative x)).1

theorem chosenChart_compatible (negative : Bool) (x : Space negative) :
    Compatible (chosenChart negative x) (boundarySet negative) :=
  (Classical.choose_spec (exists_chart negative x)).2

@[instance_reducible]
def chartedSpace (negative : Bool) : ChartedSpace Model (Space negative) where
  atlas := range (chosenChart negative)
  chartAt x := chosenChart negative x
  mem_chart_source x := chosenChart_mem_source negative x
  chart_mem_atlas x := mem_range_self x

theorem chosenChart_normal_zero_iff (negative : Bool) (x y : Space negative)
    (hy : y ∈ (chosenChart negative x).source) :
    (chosenChart negative x y).val 0 = 0 ↔ y ∈ boundarySet negative :=
  chosenChart_compatible negative x y hy

/-- The actual geometric boundary is the manifold boundary in this
constructed atlas, including every corner and the radius-two line. -/
theorem isBoundaryPoint_iff (negative : Bool) (x : Space negative) :
    letI := chartedSpace negative
    (𝓡∂ 4).IsBoundaryPoint x ↔ x ∈ boundarySet negative := by
  let : ChartedSpace Model (Space negative) := chartedSpace negative
  change (chosenChart negative x x).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (chosenChart negative x x).val 0 ↔ _
  simpa only [eq_comm] using chosenChart_normal_zero_iff negative x x
    (chosenChart_mem_source negative x)

theorem manifoldBoundary_eq (negative : Bool) :
    letI := chartedSpace negative
    (𝓡∂ 4).boundary (Space negative) = boundarySet negative := by
  let : ChartedSpace Model (Space negative) := chartedSpace negative
  ext x
  exact isBoundaryPoint_iff negative x

theorem manifoldInterior_eq (negative : Bool) :
    letI := chartedSpace negative
    (𝓡∂ 4).interior (Space negative) = interiorSet negative := by
  let : ChartedSpace Model (Space negative) := chartedSpace negative
  ext x
  change (𝓡∂ 4).IsInteriorPoint x ↔ x ∈ interiorSet negative
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_iff]
  simp only [boundarySet, mem_compl_iff, not_not]

theorem isManifold_zero (negative : Bool) :
    letI := chartedSpace negative
    IsManifold (𝓡∂ 4) 0 (Space negative) := by
  infer_instance

end Poincare4D.BoundaryCompatibleAtlas

#print axioms Poincare4D.BoundaryCompatibleAtlas.Model
#print axioms Poincare4D.BoundaryCompatibleAtlas.interiorChart_compatible
#print axioms Poincare4D.BoundaryCompatibleAtlas.retained_covered
#print axioms Poincare4D.BoundaryCompatibleAtlas.exists_chart
#print axioms Poincare4D.BoundaryCompatibleAtlas.chosenChart
#print axioms Poincare4D.BoundaryCompatibleAtlas.chosenChart_mem_source
#print axioms Poincare4D.BoundaryCompatibleAtlas.chosenChart_compatible
#print axioms Poincare4D.BoundaryCompatibleAtlas.chartedSpace
#print axioms Poincare4D.BoundaryCompatibleAtlas.chosenChart_normal_zero_iff
#print axioms Poincare4D.BoundaryCompatibleAtlas.isBoundaryPoint_iff
#print axioms Poincare4D.BoundaryCompatibleAtlas.manifoldBoundary_eq
#print axioms Poincare4D.BoundaryCompatibleAtlas.manifoldInterior_eq
#print axioms Poincare4D.BoundaryCompatibleAtlas.isManifold_zero
