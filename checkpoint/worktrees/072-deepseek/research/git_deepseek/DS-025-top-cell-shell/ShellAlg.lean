import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology

namespace DSTopCellShell

/-- The second stretch's scalar algebra: with `c * (R - δ) = η - δ`, the composition's second factor
turns `δ + c(r-δ)` into `η + d(r-R)`. -/
theorem key2 {c d η δ R r : ℝ} (hcne : c ≠ 0) (hcR : c * (R - δ) = η - δ)
    (hr : R ≤ r) :
    d / c * (δ + c * (r - δ) - η) = d * (r - R) := by
  have hsub : δ + c * (r - δ) - η = c * (r - R) := by
    have h : c * (r - R) = c * (r - δ) - c * (R - δ) := by ring
    rw [h, hcR]
    ring
  rw [hsub]
  field_simp

/-- The third stretch's scalar algebra: with `d * (S - R) = S - η`, the outer region returns `r`. -/
theorem key3 {d η S R r : ℝ} (hdne : d ≠ 0) (hdS : d * (S - R) = S - η)
    (hr : S ≤ r) :
    d⁻¹ * (η + d * (r - R) - S) = r - S := by
  have hsub : η + d * (r - R) - S = d * (r - R) - d * (S - R) := by
    rw [hdS]
    ring
  rw [hsub]
  have h : d * (r - R) - d * (S - R) = d * ((r - R) - (S - R)) := by ring
  rw [h]
  have h2 : (r - R) - (S - R) = r - S := by ring
  rw [h2]
  field_simp

end DSTopCellShell
