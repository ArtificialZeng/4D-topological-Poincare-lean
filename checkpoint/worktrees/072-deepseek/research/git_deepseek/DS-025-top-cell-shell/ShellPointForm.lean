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

/-- A single radial stretch is a positive scalar multiple. -/
theorem radialStretch_eq_smul (δ c : ℝ) (x : E) :
    radialStretch δ c x = ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖) • x := rfl

theorem radialStretch_scalar_pos {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (x : E) :
    0 < (δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖ := by
  apply div_pos
  · have : 0 ≤ c * (max δ ‖x‖ - δ) :=
      mul_nonneg hc.le (sub_nonneg.mpr (le_max_left δ ‖x‖))
    linarith
  · exact lt_of_lt_of_le hδ (le_max_left δ ‖x‖)

/-- On the outer region the composition is a positive scalar multiple of `x`. -/
theorem compression_outer_eq_smul {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    {x : E} (hx : S ≤ ‖x‖) :
    ∃ T : ℝ, 0 < T ∧
      radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)) = T • x := by
  refine ⟨((S + d⁻¹ * (max S ‖radialStretch η (d / c) (radialStretch δ c x)‖ - S)) /
      max S ‖radialStretch η (d / c) (radialStretch δ c x)‖) *
    (((η + d / c * (max η ‖radialStretch δ c x‖ - η)) / max η ‖radialStretch δ c x‖) *
      ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖)), ?_, ?_⟩
  · have h1 : 0 < (δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖ :=
      radialStretch_scalar_pos hδ hc x
    have h2 : 0 < (η + d / c * (max η ‖radialStretch δ c x‖ - η)) / max η ‖radialStretch δ c x‖ :=
      radialStretch_scalar_pos hη (div_pos hd hc) _
    have h3 : 0 < (S + d⁻¹ * (max S ‖radialStretch η (d / c) (radialStretch δ c x)‖ - S)) /
        max S ‖radialStretch η (d / c) (radialStretch δ c x)‖ :=
      radialStretch_scalar_pos hS (inv_pos.mpr hd) _
    positivity
  · rw [radialStretch_eq_smul, radialStretch_eq_smul, radialStretch_eq_smul]
    rw [smul_smul, smul_smul]
    congr 1
    ring

/-- The outer region has the same norm after the composition. -/
theorem compression_outer_norm {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hcR : c * (R - δ) = η - δ) (hdS : d * (S - R) = S - η)
    (hηdef : η = (δ + ε) / 2) (hδε : δ < ε) (hηε : η < ε) (hεR : ε < R) (hRS : R < S)
    {x : E} (hx : S ≤ ‖x‖) :
    ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ = ‖x‖ := by
  have hδη : δ < η := by rw [hηdef]; linarith
  have hδR : δ < R := lt_trans (lt_trans hδη hηε) hεR
  have hxδ : δ ≤ ‖x‖ := le_trans hδR.le (le_trans hRS.le hx)
  have h1 : ‖radialStretch δ c x‖ = δ + c * (‖x‖ - δ) :=
    norm_radialStretch_of_le_norm hδ hc hxδ
  have hy1R : δ + c * (‖x‖ - δ) = η + c * (‖x‖ - R) := by
    have hsplit : c * (‖x‖ - δ) = c * (R - δ) + c * (‖x‖ - R) := by ring
    rw [hsplit, hcR]; ring
  have hy1ge : η ≤ δ + c * (‖x‖ - δ) := by
    rw [hy1R]
    have hpos : 0 ≤ c * (‖x‖ - R) := mul_nonneg hc.le (by linarith)
    linarith
  have h2 : ‖radialStretch η (d / c) (radialStretch δ c x)‖ = η + d * (‖x‖ - R) := by
    rw [norm_radialStretch_of_le_norm hη (div_pos hd hc) (by rw [h1]; exact hy1ge), h1]
    have hkey : d / c * (δ + c * (‖x‖ - δ) - η) = d * (‖x‖ - R) :=
      key2 (ne_of_gt hc) hcR
    rw [hkey]
  have hy2S : S ≤ η + d * (‖x‖ - R) := by
    have hmono : d * (S - R) ≤ d * (‖x‖ - R) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [hdS] at hmono
    linarith
  rw [norm_radialStretch_of_le_norm hS (inv_pos.mpr hd) (by rw [h2]; exact hy2S), h2]
  have hkey : d⁻¹ * (η + d * (‖x‖ - R) - S) = ‖x‖ - S :=
    key3 (ne_of_gt hd) hdS hx
  rw [hkey]
  ring

/-- The outer region is fixed by the composition. -/
theorem compression_outer_fixed {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hcR : c * (R - δ) = η - δ) (hdS : d * (S - R) = S - η)
    (hηdef : η = (δ + ε) / 2) (hδε : δ < ε) (hηε : η < ε) (hεR : ε < R) (hRS : R < S)
    {x : E} (hx : S ≤ ‖x‖) :
    radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)) = x := by
  obtain ⟨T, hT, hTx⟩ := compression_outer_eq_smul (ε := ε) (R := R) hδ hη hS hc hd hx
  have hnorm : ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ = ‖x‖ :=
    compression_outer_norm hδ hη hS hc hd hcR hdS hηdef hδε hηε hεR hRS hx
  rw [hTx, norm_smul, Real.norm_of_nonneg hT.le] at hnorm
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hS hx)
  have hT1 : T = 1 := by
    field_simp at hnorm
    linarith
  rw [hTx, hT1, one_smul]

end DSTopCellShell
