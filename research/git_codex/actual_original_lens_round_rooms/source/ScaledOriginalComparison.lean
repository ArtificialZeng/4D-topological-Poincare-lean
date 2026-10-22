import OriginalSquareStrip
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection CollarFillingInsertion

def scaleClosedDisk (R : ℝ) (hR : 0 < R) :
    ClosedDisk ≃ₜ ↥(Metric.closedBall (0 : ℂ) R) where
  toFun z := ⟨R • z.val, by
    have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith⟩
  invFun z := ⟨R⁻¹ • z.val, by
    have hz : ‖z.val‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa using hz)⟩
  left_inv z := by apply Subtype.ext; simp [smul_smul, ne_of_gt hR]
  right_inv z := by apply Subtype.ext; simp [smul_smul, ne_of_gt hR]
  continuous_toFun := (continuous_subtype_val.const_smul R).subtype_mk _
  continuous_invFun := (continuous_subtype_val.const_smul (R⁻¹ : ℝ)).subtype_mk _

/-- Actual base disk comparison, retaining the square equation in the interior and every
original boundary parameter. Finite nonempty room corrections are a separate open step. -/
theorem actual_scaled_original_comparison (n : ℕ) :
    ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)),
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) ∧
      (∀ z : complexLens, z.val ∈ interior complexLens →
        (h z).val = (FiniteKinkPorts.outerRadius n) • stripF z.val) ∧
      ∀ (E : Lens ≃ₜ ClosedDisk), BoundaryComparison E →
        ∀ z : complexLens, z.val ∈ frontier complexLens →
          (h z).val = (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val := by
  obtain ⟨E, hE, hl, hu, hi⟩ := actual_comparison_strip
  let h := (sameSourceDiskHomeo E).trans
    (scaleClosedDisk (FiniteKinkPorts.outerRadius n) (FiniteKinkPorts.outerRadius_pos n))
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro t
    change (FiniteKinkPorts.outerRadius n) • (E (sourceLensHomeo (sourceLensHomeo.symm (lensDiam t)))).val = _
    rw [sourceLensHomeo.apply_symm_apply, hl]
  · intro t
    change (FiniteKinkPorts.outerRadius n) • (E (sourceLensHomeo (sourceLensHomeo.symm (lensUpper t)))).val = _
    rw [sourceLensHomeo.apply_symm_apply, hu]
  · intro z hz
    change (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val = _
    rw [hi z hz]
  · intro F hF z hz
    change (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val = _
    rw [same_selected_comparison_frontier E F hE hF z hz]

theorem empty_original_lens_rooms (p : FiniteKinkPorts.Label 0 → ℂ) (A : ℝ) (hA : 0 < A) :
    ∃ a : ℝ, 0 < a ∧ a < min A GlobalSelfPlumbing.portRadius ∧
      ∃ hroom : ∀ l, Metric.closedBall (p l) a ⊆ interior complexLens,
      ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 0)),
        Pairwise (fun l k => Disjoint (Metric.closedBall (p l) a) (Metric.closedBall (p k) a)) ∧
        (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
          (FiniteKinkPorts.outerRadius 0) • (semicirclePoint t true).val) ∧
        (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
          (FiniteKinkPorts.outerRadius 0) • (semicirclePoint t false).val) ∧
        (∀ l u (hu : ‖u‖ ≤ a),
          (h ⟨p l + u, interior_subset (hroom l (by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hu))⟩).val =
              FiniteKinkPorts.center l + (GlobalSelfPlumbing.portRadius / a) • star u) := by
  have hb : 0 < min A GlobalSelfPlumbing.portRadius := lt_min hA (by norm_num [GlobalSelfPlumbing.portRadius])
  obtain ⟨h, hl, hu, _, _⟩ := actual_scaled_original_comparison 0
  refine ⟨min A GlobalSelfPlumbing.portRadius / 2, by linarith, by linarith,
    (fun l => Fin.elim0 l.1), h, ?_, hl, hu, ?_⟩
  · intro l; exact Fin.elim0 l.1
  · intro l; exact Fin.elim0 l.1
end Poincare4D.ActualOriginalLensRoundRooms
