import DifferentialGeometry.Topology.ClosedBall.RadialCompression

noncomputable section
open Set Metric
open DifferentialGeometry.Topology

namespace DSShellGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A radial stretch with factor `c ≤ 1` does not increase the norm on the ball of radius `b ≥ δ`. -/
theorem norm_radialStretch_le {δ c b : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hb : δ ≤ b) {x : E} (hx : ‖x‖ ≤ b) :
    ‖DifferentialGeometry.Topology.radialStretch δ c x‖ ≤ b := by
  by_cases h : ‖x‖ ≤ δ
  · rw [DifferentialGeometry.Topology.radialStretch_of_norm_le hδ h]
    exact le_trans h hb
  · have hx' : δ ≤ ‖x‖ := le_of_lt (lt_of_not_ge h)
    rw [DifferentialGeometry.Topology.norm_radialStretch_of_le_norm hδ hc hx']
    have h1 : c * (‖x‖ - δ) ≤ 1 * (‖x‖ - δ) := by
      exact mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hx')
    nlinarith

end DSShellGeometry
