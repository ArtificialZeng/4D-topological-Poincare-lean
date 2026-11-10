import HoleBundleChart
import HoleBundleFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

/-- Tube position in the common planar collar. -/
theorem tubeBundle_plane (x : TubeDomain) (h : ℝ) : (tubeBundle x h).1.val = kappa (baseParam x) :=
  planarProj_tubeStrip x h

theorem tubeBundle_normal (x : TubeDomain) (h : ℝ) :
    (tubeBundle x h).2.2 = -(wtr * (x.val.2 / collarNormal x.val.1).im) / ‖WI (innerCircleMap 2 x.val.1).1‖ := by
  obtain ⟨P⟩ := exists_normalProfile x.val.1
  have hf := profile_complexQuotient P (baseParam x).2.property.2.le (normal_representation x)
  have hn := norm_WI_kappa (baseParam x)
  rw [kappa_profile _ P] at hn
  change ((tubeChart x).2 / WI (tubeAngleLift x)).im = _
  rw [hf]
  simp [hn]
  rfl

theorem anchor_tubeBundle (x : TubeDomain) (h : ℝ) (hr : (baseParam x).2.val ≤ 2) :
    planarAnchor (tubeBundle x h).1.val = innerCircleMap 2 x.val.1 := by
  rw [tubeBundle_plane, anchor_kappa]
  have hc : collarClamp (baseParam x) = (x.val.1, ⟨2, by norm_num⟩) := by
    apply Prod.ext
    · rfl
    exact Subtype.ext (max_eq_right hr)
  rw [hc, kappa_edge]

theorem outward_tubeBundle (x : TubeDomain) (h : ℝ) (hr : (baseParam x).2.val ≤ 2) :
    planarOutward (tubeBundle x h).1.val = 2 - (baseParam x).2.val := by
  rw [tubeBundle_plane, outward_kappa, max_eq_left (sub_nonneg.mpr hr)]

theorem normalProduct_tubeBundle (x : TubeDomain) (h : ℝ) (hr : (baseParam x).2.val ≤ 2) :
    normalScale (tubeBundle x h) * (tubeBundle x h).2.2 = -(x.val.2 / collarNormal x.val.1).im := by
  unfold normalScale
  rw [anchor_tubeBundle x h hr, tubeBundle_normal]
  have hn := (norm_WI_pos (innerCircleMap 2 x.val.1).1).ne'
  have hw := wtr_pos.ne'
  field_simp

theorem anchorHeight_tubeBundle {H : ℝ × ℝ → ℝ} {m : ℝ}
    (hH : ∀ p ∈ truncEdge 2, H p = m) (x : TubeDomain) (h : ℝ) (hr : (baseParam x).2.val ≤ 2) :
    anchorHeight H (tubeBundle x h) = m := by
  unfold anchorHeight
  rw [anchor_tubeBundle x h hr]
  exact hH _ (collarMap_one_mem_truncEdge (by norm_num) le_rfl _)

theorem tube_parts_bound (x : TubeDomain) (hw : ‖x.val.2‖ ≤ 2) :
    |(baseParam x).2.val| ≤ 2 ∧ |(x.val.2 / collarNormal x.val.1).im| ≤ 2 := by
  have hh : ‖x.val.2 / collarNormal x.val.1‖ ≤ 2 := by rw [norm_div, norm_collarNormal, div_one]; exact hw
  exact ⟨(Complex.abs_re_le_norm _).trans hh, (Complex.abs_im_le_norm _).trans hh⟩

theorem bundleRadius_tube {H : ℝ × ℝ → ℝ} {m : ℝ} (hH : ∀ p ∈ truncEdge 2, H p = m)
    (j : ℝ) (x : TubeDomain) (h : ℝ) (hr : (baseParam x).2.val ≤ 2) :
    bundleRadius H j (tubeBundle x h) = max ((2 - (baseParam x).2.val) / 4)
      (max (|(x.val.2 / collarNormal x.val.1).im| / 4) (|h - m| / j)) := by
  unfold bundleRadius
  rw [outward_tubeBundle x h hr, normalProduct_tubeBundle x h hr, anchorHeight_tubeBundle hH x h hr, abs_neg]
  rfl

theorem bundleRadius_tube_le_one {H : ℝ × ℝ → ℝ} {m j : ℝ} (hj : 0 < j)
    (hH : ∀ p ∈ truncEdge 2, H p = m) (x : TubeDomain) (h : ℝ)
    (hw : ‖x.val.2‖ ≤ 2) (hh : h ∈ Icc (m - j) (m + j)) : bundleRadius H j (tubeBundle x h) ≤ 1 := by
  obtain ⟨hr, hn⟩ := tube_parts_bound x hw
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp hr
  rw [bundleRadius_tube hH j x h hrhi]
  apply max_le
  · linarith
  apply max_le
  · linarith
  · rw [div_le_one hj]
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem bundleRadius_face {H : ℝ × ℝ → ℝ} {m j : ℝ} (hj : 0 < j)
    (hH : ∀ p ∈ truncEdge 2, H p = m) (x : TubeDomain) (h : ℝ)
    (hw : ‖x.val.2‖ ≤ 2) (hh : |h - m| = j) : bundleRadius H j (tubeBundle x h) = 1 := by
  have hgap : h ∈ Icc (m - j) (m + j) := by
    have hb := abs_le.mp hh.le
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hu := bundleRadius_tube_le_one hj hH x h hw hgap
  have hl := height_le_bundleRadius H hj (tubeBundle x h)
  have hr := (abs_le.mp (tube_parts_bound x hw).1).2
  rw [anchorHeight_tubeBundle hH x h hr] at hl
  change |h - m| ≤ j * bundleRadius H j (tubeBundle x h) at hl
  rw [hh] at hl
  exact le_antisymm hu (by nlinarith)

end Poincare4D.IdealDesign.HoleParam
