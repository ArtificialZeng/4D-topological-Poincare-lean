import ExplicitLensStrip
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection CollarFillingInsertion

theorem circle_eq_same_time_nonpositive (z w : Circle)
    (ht : circleTime z = circleTime w) (hz : z.val.im ≤ 0) (hw : w.val.im ≤ 0) : z = w := by
  have hre : z.val.re = w.val.re := by
    have h := congrArg (fun t : unitInterval => t.val) ht
    rw [circleTime_val, circleTime_val] at h
    linarith
  have him : z.val.im = w.val.im := by
    have hzc := circle_coordinates z
    have hwc := circle_coordinates w
    rw [hre] at hzc
    nlinarith
  exact Subtype.ext (Complex.ext hre him)

theorem boundary_lower_exact (E : Lens ≃ₜ ClosedDisk) (hE : BoundaryComparison E)
    (t : unitInterval) : (E (lensDiam t)).val = (semicirclePoint t true).val := by
  obtain ⟨z, hz, ht, hs⟩ := hE.1 t
  have he : z = semicirclePoint t true := circle_eq_of_time_and_side z _
    (by simpa only [circleTime_semicirclePoint] using ht)
    (iff_of_true hs (by exact Real.sqrt_nonneg _))
  rw [hz, he]

theorem boundary_upper_exact (E : Lens ≃ₜ ClosedDisk) (hE : BoundaryComparison E)
    (t : unitInterval) : (E (lensUpper t)).val = (semicirclePoint t false).val := by
  obtain ⟨z, hz, ht, hs⟩ := hE.2 t
  have he : z = semicirclePoint t false := circle_eq_same_time_nonpositive z _
    (by simpa only [circleTime_semicirclePoint] using ht) hs
    (neg_nonpos.mpr (Real.sqrt_nonneg _))
  rw [hz, he]

/-- Any two actual comparisons coincide on the WHOLE frontier, including both vertices. -/
theorem boundary_comparisons_frontier (E F : Lens ≃ₜ ClosedDisk)
    (hE : BoundaryComparison E) (hF : BoundaryComparison F)
    (z : Lens) (hz : z.val ∈ frontier lens) : E z = F z := by
  obtain ⟨t, ht | ht⟩ := frontier_lens_edges hz
  · have he : z = lensDiam t := Subtype.ext ht
    apply Subtype.ext
    rw [he, boundary_lower_exact E hE, boundary_lower_exact F hF]
  · have he : z = lensUpper t := Subtype.ext ht
    apply Subtype.ext
    rw [he, boundary_upper_exact E hE, boundary_upper_exact F hF]

theorem same_selected_comparison_frontier (E F : Lens ≃ₜ ClosedDisk)
    (hE : BoundaryComparison E) (hF : BoundaryComparison F)
    (z : complexLens) (hz : z.val ∈ frontier complexLens) :
    sameSourceDiskHomeo E z = sameSourceDiskHomeo F z := by
  apply boundary_comparisons_frontier E F hE hF (sourceLensHomeo z)
  have h := planeCoordinates.toHomeomorph.preimage_frontier lens
  change z.val ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens
  rw [h]
  exact hz
end Poincare4D.ActualOriginalLensRoundRooms
