import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology

namespace DSTopCellShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem key2 {c d η δ R r : ℝ} (hcne : c ≠ 0) (hcR : c * (R - δ) = η - δ) :
    d / c * (δ + c * (r - δ) - η) = d * (r - R) := by
  have hsub : δ + c * (r - δ) - η = c * (r - R) := by
    have h : c * (r - R) = c * (r - δ) - c * (R - δ) := by ring
    rw [h, hcR]; ring
  rw [hsub]; field_simp

/-- The three-stretch composition maps the `a`-ball into the open `ρ`-ball. -/
theorem compression_mapsTo {δ ε R S η c d ρ a : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c)
    (hηdef : η = (δ + ε) / 2) (hcR : c * (R - δ) = η - δ)
    (hδε : δ < ε) (hεR : ε < R) (hηε : η < ε) (hερ : ε = ρ) (hηS : η < S)
    (hR : R = a) :
    MapsTo (fun x : E => radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)))
      (closedBall (0 : E) a) (ball (0 : E) ρ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_ball, dist_zero_right]
  change ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ < ρ
  by_cases h1 : ‖x‖ ≤ δ
  · rw [radialStretch_of_norm_le hδ h1]
    have hxη : ‖x‖ ≤ η := le_trans h1 (by rw [hηdef]; linarith)
    rw [radialStretch_of_norm_le hη hxη]
    rw [radialStretch_of_norm_le hS (le_trans hxη (le_of_lt hηS))]
    linarith [hxη, hηε, hερ]
  · have h1' : δ ≤ ‖x‖ := le_of_lt (lt_of_not_ge h1)
    rw [radialStretch_of_le_norm h1']
    set v : E := ((δ + c * (‖x‖ - δ)) / ‖x‖) • x with hvdef
    have hvn : ‖v‖ = δ + c * (‖x‖ - δ) := by
      rw [hvdef, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le hδ h1'))
    have hy1η : ‖v‖ ≤ η := by
      rw [hvn]
      have hle : c * (‖x‖ - δ) ≤ c * (R - δ) :=
        mul_le_mul_of_nonneg_left (by rw [hR]; linarith) hc.le
      rw [hcR] at hle
      linarith
    rw [radialStretch_of_norm_le hη hy1η]
    rw [radialStretch_of_norm_le hS (le_trans hy1η (le_of_lt hηS))]
    rw [hvn]
    have hle : c * (‖x‖ - δ) ≤ c * (R - δ) :=
      mul_le_mul_of_nonneg_left (by rw [hR]; linarith) hc.le
    rw [hcR] at hle
    linarith [hηε, hερ]

end DSTopCellShell
