/-
Copyright (c) 2026 Yuan Liao; adapted by the present task.
Released under Apache 2.0 license as described in the reference LICENSE.
The construction generalizes the radius-two radialCompression in the read-only
DifferentialGeometry.Topology.Homeomorph.RadialCompactification reference.
-/
import Submission.P4D.Port436
import Submission.P4D.AllIndexDerivedPair
import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Topology

namespace EdwardsKirbyExpandedDerivedChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def tubeCompressValue (a : ℝ) (x : E) : E :=
  (a / max a (a - 1 + ‖x‖)) • x

noncomputable def tubeExpandValue (a : ℝ) (x : E) : E :=
  (min 1 ((a - ‖x‖) / (a - 1)))⁻¹ • x

variable (a : ℝ) (ha : 1 < a)
include ha

theorem tubeCompress_eq_self {x : E} (hx : ‖x‖ ≤ 1) : tubeCompressValue a x = x := by
  rw [tubeCompressValue, max_eq_left (by linarith : a - 1 + ‖x‖ ≤ a),
    div_self (zero_lt_one.trans ha).ne', one_smul]

theorem tubeExpand_eq_self {x : E} (hx : ‖x‖ ≤ 1) : tubeExpandValue a x = x := by
  have hmin : 1 ≤ (a - ‖x‖) / (a - 1) := (one_le_div (by linarith : 0 < a - 1)).mpr (by linarith)
  rw [tubeExpandValue, min_eq_left hmin, inv_one, one_smul]

theorem norm_tubeCompress (x : E) :
    ‖tubeCompressValue a x‖ = a * ‖x‖ / max a (a - 1 + ‖x‖) := by
  rw [tubeCompressValue, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (zero_lt_one.trans ha) (lt_of_lt_of_le (zero_lt_one.trans ha) (le_max_left _ _)))]
  ring

theorem tubeCompress_mem_ball (x : E) : tubeCompressValue a x ∈ ball (0 : E) a := by
  rw [mem_ball, dist_zero_right, norm_tubeCompress a ha,
    div_lt_iff₀ (lt_of_lt_of_le (zero_lt_one.trans ha) (le_max_left a (a - 1 + ‖x‖)))]
  have h := le_max_right a (a - 1 + ‖x‖)
  have hpos := mul_pos (zero_lt_one.trans ha) (sub_pos.mpr ha)
  nlinarith

theorem tubeExpand_compress (x : E) : tubeExpandValue a (tubeCompressValue a x) = x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [tubeCompress_eq_self a ha hx, tubeExpand_eq_self a ha hx]
  · have hx' : 1 < ‖x‖ := lt_of_not_ge hx
    have hd : max a (a - 1 + ‖x‖) = a - 1 + ‖x‖ := max_eq_right (by linarith)
    have hpos : 0 < a - 1 + ‖x‖ := by linarith
    have hn : ‖tubeCompressValue a x‖ = a * ‖x‖ / (a - 1 + ‖x‖) := by rw [norm_tubeCompress a ha, hd]
    have hc : 1 < ‖tubeCompressValue a x‖ := by
      rw [hn, lt_div_iff₀ hpos]
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx')]
    have he : (a - ‖tubeCompressValue a x‖) / (a - 1) = a / (a - 1 + ‖x‖) := by
      rw [hn]
      field_simp [(sub_pos.mpr ha).ne', hpos.ne']
      ring
    rw [tubeExpandValue, min_eq_right ((div_le_one (sub_pos.mpr ha)).mpr (by linarith)), he,
      tubeCompressValue, hd, inv_smul_smul₀ (div_pos (zero_lt_one.trans ha) hpos).ne']

theorem tubeCompress_expand {x : E} (hx : x ∈ ball (0 : E) a) :
    tubeCompressValue a (tubeExpandValue a x) = x := by
  have hxa : ‖x‖ < a := mem_ball_zero_iff.mp hx
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [tubeExpand_eq_self a ha hx1, tubeCompress_eq_self a ha hx1]
  · have hx' : 1 < ‖x‖ := lt_of_not_ge hx1
    have hp : 0 < a - ‖x‖ := sub_pos.mpr hxa
    have hq : 0 < a - 1 := sub_pos.mpr ha
    have he : tubeExpandValue a x = ((a - ‖x‖) / (a - 1))⁻¹ • x := by
      rw [tubeExpandValue, min_eq_right ((div_le_one hq).mpr (by linarith))]
    have hn : ‖tubeExpandValue a x‖ = (a - 1) * ‖x‖ / (a - ‖x‖) := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (div_pos hp hq))]
      field_simp
    have hg : 1 < ‖tubeExpandValue a x‖ := by
      rw [hn, lt_div_iff₀ hp]
      nlinarith [mul_pos (zero_lt_one.trans ha) (sub_pos.mpr hx')]
    have hc : a / (a - 1 + ‖tubeExpandValue a x‖) = (a - ‖x‖) / (a - 1) := by
      rw [hn]
      have hden : a - 1 + (a - 1) * ‖x‖ / (a - ‖x‖) = a * (a - 1) / (a - ‖x‖) := by
        field_simp [hp.ne']
        ring
      rw [hden]
      field_simp [hp.ne', hq.ne', (zero_lt_one.trans ha).ne']
    rw [tubeCompressValue, max_eq_right (by linarith : a ≤ a - 1 + ‖tubeExpandValue a x‖),
      hc, he, smul_inv_smul₀ (div_pos hp hq).ne']

noncomputable def tubeCompression : OpenPartialHomeomorph E E where
  toFun := tubeCompressValue a
  invFun := tubeExpandValue a
  source := univ
  target := ball 0 a
  map_source' x _ := tubeCompress_mem_ball a ha x
  map_target' _ _ := mem_univ _
  left_inv' x _ := tubeExpand_compress a ha x
  right_inv' _ hx := tubeCompress_expand a ha hx
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := by
    exact ((continuous_const.div (continuous_const.max (continuous_const.sub continuous_const |>.add continuous_norm))
      fun x => (lt_of_lt_of_le (zero_lt_one.trans ha) (le_max_left a (a - 1 + ‖x‖))).ne').smul
        continuous_id).continuousOn
  continuousOn_invFun := by
    apply ContinuousOn.smul _ continuousOn_id
    apply ContinuousOn.inv₀
      ((continuous_const.min ((continuous_const.sub continuous_norm).div_const (a - 1))).continuousOn)
    intro x hx
    exact (lt_min zero_lt_one (div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx)) (sub_pos.mpr ha))).ne'

theorem tubeCompress_mem_unit_iff (x : E) : ‖tubeCompressValue a x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have heq := tubeExpand_compress a ha x
    rw [tubeExpand_eq_self a ha h] at heq
    exact heq ▸ h
  · intro h
    rwa [tubeCompress_eq_self a ha h]

theorem tubeCompress_norm_eq_one_iff (x : E) : ‖tubeCompressValue a x‖ = 1 ↔ ‖x‖ = 1 := by
  constructor
  · intro h
    have hx := (tubeCompress_mem_unit_iff a ha x).mp h.le
    rwa [tubeCompress_eq_self a ha hx] at h
  · intro h
    rwa [tubeCompress_eq_self a ha h.le]

end EdwardsKirbyExpandedDerivedChart
