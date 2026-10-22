import LensBoundaryUniqueness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection CollarFillingInsertion

theorem interior_complex_lens_strict {z : ℂ} (hz : z ∈ interior complexLens) :
    0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < lensQ z.re := by
  have hp : planeCoordinates z ∈ interior lens := by
    change z ∈ planeCoordinates.toHomeomorph ⁻¹' interior lens
    rw [planeCoordinates.toHomeomorph.preimage_interior]
    exact hz
  have hm := interior_subset hp
  have hn : planeCoordinates z ∉ frontier lens := fun hf => hf.2 hp
  have hy0 : z.im ≠ 0 := by
    intro h
    exact hn ((lens_frontier_iff ⟨_, hm⟩).mpr (Or.inl h))
  have hy1 : z.im ≠ lensQ z.re := by
    intro h
    exact hn ((lens_frontier_iff ⟨_, hm⟩).mpr (Or.inr h))
  change z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc 0 (z.re * (1 - z.re)) at hm
  have hy : 0 < z.im := lt_of_le_of_ne hm.2.1 (Ne.symm hy0)
  have hy' : z.im < lensQ z.re := lt_of_le_of_ne hm.2.2 hy1
  exact ⟨by nlinarith [hm.1.1, hm.1.2, hm.2.2], by nlinarith [hm.1.1, hm.1.2, hm.2.2], hy, hy'⟩

theorem square_strip_formula (p : Square) (hx : 0 < p.1.val ∧ p.1.val < 1) :
    stripF (planeCoordinates.symm (squareLens p).val) = (squareDisk p).val := by
  have hq := lensQ_pos hx
  have hn : Real.sqrt (lensQ p.1.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hs2 := Real.sq_sqrt hq.le
  have hpoly : 1 - (2 * p.1.val - 1) ^ 2 = 4 * lensQ p.1.val := by dsimp [lensQ]; ring
  have hs : Real.sqrt (1 - (2 * p.1.val - 1) ^ 2) = 2 * Real.sqrt (lensQ p.1.val) := by
    rw [hpoly, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  apply Complex.ext
  · rfl
  · change 2 * Real.sqrt (lensQ p.1.val) -
      4 * (p.2.val * (p.1.val * (1 - p.1.val))) / Real.sqrt (lensQ p.1.val) =
        (1 - 2 * p.2.val) * Real.sqrt (1 - (2 * p.1.val - 1) ^ 2)
    rw [hs]
    change 2 * Real.sqrt (lensQ p.1.val) -
      4 * (p.2.val * lensQ p.1.val) / Real.sqrt (lensQ p.1.val) = _
    field_simp [hn]
    rw [hs2]
    ring

/-- The actual quotient comparison is internally obtained and equals the explicit smooth
strip formula on every original interior point. No arbitrary comparison is called smooth. -/
theorem actual_comparison_strip : ∃ E : Lens ≃ₜ ClosedDisk,
    BoundaryComparison E ∧
    (∀ t : unitInterval, (E (lensDiam t)).val = (semicirclePoint t true).val) ∧
    (∀ t : unitInterval, (E (lensUpper t)).val = (semicirclePoint t false).val) ∧
    ∀ (z : complexLens), z.val ∈ interior complexLens →
      (sameSourceDiskHomeo E z).val = stripF z.val := by
  obtain ⟨E, hE, hsq⟩ := comparison_with_square
  refine ⟨E, hE, boundary_lower_exact E hE, boundary_upper_exact E hE, ?_⟩
  intro z hz
  obtain ⟨p, hp⟩ := squareLens_surjective (sourceLensHomeo z)
  have hx : p.1.val = z.val.re := congrArg (fun w : Lens => w.val.1) hp
  have hcoord : planeCoordinates.symm (squareLens p).val = z.val := by
    rw [hp]
    exact planeCoordinates.symm_apply_apply z.val
  change (E (sourceLensHomeo z)).val = stripF z.val
  rw [← hp, hsq]
  rw [← hcoord]
  exact (square_strip_formula p (by
    rw [hx]
    exact ⟨(interior_complex_lens_strict hz).1, (interior_complex_lens_strict hz).2.1⟩)).symm
end Poincare4D.ActualOriginalLensRoundRooms
