import DifferentialGeometry.Topology.ClosedBall.RadialCompression

noncomputable section
open Set Metric
open DifferentialGeometry.Topology

namespace DSShellGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial stretch as an explicit scalar multiple (definitional form). -/
theorem radialStretch_smul_form (δ c : ℝ) (x : E) :
    radialStretch δ c x = ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖) • x := rfl

/-- The scalar of a radial stretch is positive when `δ > 0` and `c > 0`. -/
theorem radialStretch_scalar_pos {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (x : E) :
    0 < (δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖ := by
  apply div_pos
  · have : 0 ≤ c * (max δ ‖x‖ - δ) := by
      apply mul_nonneg hc.le
      exact sub_nonneg.mpr (le_max_left δ ‖x‖)
    linarith
  · exact lt_of_lt_of_le hδ (le_max_left δ ‖x‖)

/-- The composition of two radial stretches is a scalar multiple of the original point. -/
theorem radialStretch_comp_smul_form {δ η c d : ℝ} (hδ : 0 < δ) (hη : 0 < η) (x : E) :
    radialStretch η (d / c) (radialStretch δ c x) =
      (((η + d / c * (max η ‖radialStretch δ c x‖ - η)) / max η ‖radialStretch δ c x‖) *
        ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖)) • x := by
  rw [radialStretch_smul_form, radialStretch_smul_form, smul_smul]

end DSShellGeometry
