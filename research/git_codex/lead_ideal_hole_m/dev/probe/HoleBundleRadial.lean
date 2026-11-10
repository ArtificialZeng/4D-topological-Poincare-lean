import HoleBundleBody
import HoleRayCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

theorem norm_tubeHom_le_two {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : TubeDomain) (hw : ‖x.val.2‖ ≤ 2) : ‖(tubeHom t x).2‖ ≤ 2 := by
  have hid : (tubeHom t x).2 = ((1-t : ℝ) : ℂ) * ((2 : ℂ) * collarNormal x.val.1) + (t : ℂ) * x.val.2 := by
    simp only [tubeHom, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have he : ‖(2 : ℂ) * collarNormal x.val.1‖ = 2 := by simp [norm_collarNormal]
  rw [hid]
  calc
    _ ≤ ‖((1-t : ℝ) : ℂ) * ((2 : ℂ) * collarNormal x.val.1)‖ + ‖(t : ℂ) * x.val.2‖ := norm_add_le _ _
    _ = (1-t)*2 + t*‖x.val.2‖ := by
      rw [norm_mul, he, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
    _ ≤ (1-t)*2 + t*2 := by nlinarith [mul_le_mul_of_nonneg_left hw ht]
    _ = 2 := by ring

theorem bundleHole_radial {H : ℝ × ℝ → ℝ} {m j : ℝ} (hj : 0 < j)
    (hH : ∀ p ∈ truncEdge 2, H p = m) (t : Nonneg) (ht : t.val ≤ 1)
    {b : Bundle} (hb : b ∈ bundleHole (m-j) (m+j)) :
    bundleFlow H t b ∈ bundleHole (m-j) (m+j) := by
  obtain ⟨p, rfl⟩ := hb
  let x := bodyTube p
  have hw : ‖x.val.2‖ ≤ 2 := mem_closedBall_zero_iff.mp p.2.1.property
  have hw' := norm_tubeHom_le_two t.property ht x hw
  let y : TubeDomain := ⟨tubeHom t.val x, hw'.trans_lt (by norm_num)⟩
  let h := m+t.val*(p.2.2.val-m)
  have hh : h ∈ Icc (m-j) (m+j) := by
    have hlo := mul_le_mul_of_nonneg_left (show -j ≤ p.2.2.val-m by linarith [p.2.2.property.1]) t.property
    have hhi := mul_le_mul_of_nonneg_left (show p.2.2.val-m ≤ j by linarith [p.2.2.property.2]) t.property
    have hjt := mul_le_mul_of_nonneg_right ht hj.le
    dsimp [h]
    constructor <;> nlinarith
  have hN : bundleRadius H j (bodyBundle p) ≤ 1 := bundleHole_radius_le_one hj hH ⟨p,rfl⟩
  have hr := (abs_le.mp (tube_parts_bound x hw).1).2
  have ha : t.val * planarOutward (tubeBundle x p.2.2.val).1.val < 9/2 :=
    cutoff_inactive_of_radius H j t _ (by
      have hm := mul_le_mul_of_nonneg_left hN t.property
      change t.val * bundleRadius H j (bodyBundle p) < 9/8
      nlinarith)
  change bundleFlow H t (tubeBundle x p.2.2.val) ∈ _
  rw [bundleFlow_tube hH t x y _ rfl hr ha]
  refine ⟨(y.val.1, ⟨y.val.2, mem_closedBall_zero_iff.mpr hw'⟩, ⟨h,hh⟩), ?_⟩
  rfl

theorem bundleDisk_radial (H : ℝ × ℝ → ℝ) {j : ℝ} (hj : 0 < j) (t : Nonneg)
    {b : Bundle} (hb : b ∈ bundleDisk H) : bundleFlow H t b ∈ bundleDisk H := by
  rw [bundleDisk_eq_zero H hj] at hb ⊢
  change bundleRadius H j b = 0 at hb
  change bundleRadius H j (bundleFlow H t b) = 0
  rw [bundleRadius_flow_of_radius H j t b (by rw [hb,mul_zero]; norm_num), hb, mul_zero]

end Poincare4D.IdealDesign.HoleParam
