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

theorem key3 {d η S R r : ℝ} (hdne : d ≠ 0) (hdS : d * (S - R) = S - η)
    (hr : S ≤ r) :
    d⁻¹ * (η + d * (r - R) - S) = r - S := by
  have hsub : η + d * (r - R) - S = d * (r - R) - d * (S - R) := by
    rw [hdS]; ring
  rw [hsub]
  have h : d * (r - R) - d * (S - R) = d * ((r - R) - (S - R)) := by ring
  rw [h]
  have h2 : (r - R) - (S - R) = r - S := by ring
  rw [h2]; field_simp

theorem compression_ball {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hηdef : η = (δ + ε) / 2) (hcR : c * (R - δ) = η - δ) (hdS : d * (S - R) = S - η)
    (hδε : δ < ε) (hεR : ε < R) (hRS : R < S) (hS1 : S < 1) :
    ∀ x : E, ‖x‖ ≤ 1 →
      ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ ≤ 1 := by
  intro x hx
  have hηε : η < ε := by rw [hηdef]; linarith
  have hδη : δ < η := by rw [hηdef]; linarith
  have hηR : η < R := lt_trans hηε hεR
  have hc1 : c ≤ 1 := by
    have hRδ : 0 < R - δ := by linarith
    nlinarith [hcR, hηR]
  have hd1 : 1 ≤ d := by
    have hSR : 0 < S - R := by linarith
    nlinarith [hdS, hηR]
  by_cases h1 : ‖x‖ ≤ δ
  · rw [radialStretch_of_norm_le hδ h1]
    have hxη : ‖x‖ ≤ η := le_trans h1 hδη.le
    rw [radialStretch_of_norm_le hη hxη]
    rw [radialStretch_of_norm_le hS (le_trans hxη (by linarith))]
    exact hx
  · have h1' : δ ≤ ‖x‖ := le_of_lt (lt_of_not_ge h1)
    rw [radialStretch_of_le_norm h1']
    set v : E := ((δ + c * (‖x‖ - δ)) / ‖x‖) • x with hvdef
    have hvn : ‖v‖ = δ + c * (‖x‖ - δ) := by
      rw [hvdef, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le hδ h1'))
    have hvpos : 0 < ‖v‖ := by
      rw [hvn]
      have : 0 ≤ c * (‖x‖ - δ) := mul_nonneg hc.le (by linarith)
      linarith
    have hpos : 0 < δ + c * (‖x‖ - δ) := by rw [← hvn]; exact hvpos
    by_cases h2 : ‖v‖ ≤ η
    · rw [radialStretch_of_norm_le hη h2]
      rw [radialStretch_of_norm_le hS (le_trans h2 (by linarith))]
      rw [hvn]
      have hcb : c * (‖x‖ - δ) ≤ 1 * (‖x‖ - δ) :=
        mul_le_mul_of_nonneg_right hc1 (by linarith)
      linarith
    · have h2' : η ≤ ‖v‖ := le_of_lt (lt_of_not_ge h2)
      rw [radialStretch_of_le_norm h2']
      set w : E := ((η + d / c * (‖v‖ - η)) / ‖v‖) • v with hwdef
      have hwn : ‖w‖ = η + d * (‖x‖ - R) := by
        rw [hwdef, norm_smul, Real.norm_of_nonneg (by positivity), hvn]
        have hkey := key2 (d := d) (η := η) (δ := δ) (R := R) (r := ‖x‖)
          (ne_of_gt hc) hcR
        rw [hkey]
        field_simp
      by_cases h3 : ‖x‖ ≤ S
      · -- regime C: the third stretch fixes the second value, which is at most `S < 1`
        have hwS : ‖w‖ ≤ S := by
          rw [hwn]
          have : d * (‖x‖ - R) ≤ d * (S - R) :=
            mul_le_mul_of_nonneg_left (by linarith) hd.le
          rw [hdS] at this
          linarith
        rw [radialStretch_of_norm_le hS hwS]
        linarith
      · -- regime D: the third stretch returns `‖x‖`
        have h3' : S ≤ ‖x‖ := le_of_lt (lt_of_not_ge h3)
        have hwS : S ≤ ‖w‖ := by
          rw [hwn]
          have : d * (S - R) ≤ d * (‖x‖ - R) :=
            mul_le_mul_of_nonneg_left (by linarith) hd.le
          rw [hdS] at this
          linarith
        rw [norm_radialStretch_of_le_norm hS (inv_pos.mpr hd) hwS, hwn]
        have hkey := key3 (d := d) (η := η) (S := S) (R := R) (r := ‖x‖) (ne_of_gt hd) hdS h3'
        rw [hkey]
        linarith

end DSTopCellShell
