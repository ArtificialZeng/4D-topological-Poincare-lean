import A9XRepairContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2

def signedRimDepth : Set ℝ := {s | |s| < rimWindowWidth}

def rimSourceOpen (b : Bool) : Set CylinderSphere :=
  (compressionDepth b) ⁻¹' signedRimDepth

theorem isOpen_rimSourceOpen (b : Bool) : IsOpen (rimSourceOpen b) :=
  (isOpen_lt continuous_abs continuous_const).preimage (compressionDepth_continuous b)

private theorem smallWidth : rimWindowWidth < 1 := by norm_num [rimWindowWidth]

private theorem in_standardDepth {s : ℝ} (h : |s| < rimWindowWidth) :
    s ∈ Ioo (-1 : ℝ) 1 := by
  exact abs_lt.mp (h.trans smallWidth)

private def rimClosedIn (b : Bool) (p : rimSourceOpen b) : compressionBand rimWindowWidth b :=
  ⟨p.val,by
    change |compressionDepth b p.val| ≤ rimWindowWidth
    have hp : |compressionDepth b p.val| < rimWindowWidth := p.property
    exact hp.le⟩

def rimSourceDirection (b : Bool) (p : rimSourceOpen b) : S1 :=
  compressionBandDirection smallWidth b (rimClosedIn b p)

private theorem continuous_joint_meridian (b : Bool) :
    Continuous (fun q : S1 × ℝ => compressionMeridian q.1 b q.2) := by
  let r (s : ℝ) : ℝ := (1 + max s 0)⁻¹
  let d (s : ℝ) : ℝ := min (max (-s / 2) 0) (1 / 2)
  have hr : Continuous r := by
    apply (continuous_const.add (continuous_id.max continuous_const)).inv₀
    intro s
    exact ne_of_gt (by linarith [le_max_right s 0] : 0 < 1 + max s 0)
  have hd : Continuous d := (((continuous_id.neg.div_const 2).max continuous_const).min continuous_const)
  have hh : Continuous (fun q : S1 × ℝ => ((compressionMeridian q.1 b q.2).val.2 : ℝ)) := by
    cases b
    · exact hd.comp continuous_snd
    · exact continuous_const.sub (hd.comp continuous_snd)
  have hfirst : Continuous (fun q : S1 × ℝ => ((compressionMeridian q.1 b q.2).val.1 : ℂ)) :=
    (hr.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  exact (hfirst.subtype_mk _ |>.prodMk (hh.subtype_mk _)).subtype_mk _

private def rimBandParam (b : Bool) (q : S1 × signedRimDepth) : rimSourceOpen b :=
  ⟨compressionMeridian q.1 b q.2.val, by
    change |compressionDepth b (compressionMeridian q.1 b q.2.val)| < rimWindowWidth
    rw [compressionDepth_meridian q.1 b (in_standardDepth q.2.property)]
    exact q.2.property⟩

private theorem band_direction_read (b : Bool) (q : S1 × signedRimDepth) :
    rimSourceDirection b (rimBandParam b q) = q.1 := by
  apply Subtype.ext
  let r : ℝ := (1 + max q.2.val 0)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith [le_max_right q.2.val 0])
  change ‖r • (q.1 : ℂ)‖⁻¹ • (r • (q.1 : ℂ)) = (q.1 : ℂ)
  rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp q.1.property,
    mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem rimBandParam_inverse (b : Bool) (p : rimSourceOpen b) :
    compressionMeridian (rimSourceDirection b p) b (compressionDepth b p.val) = p.val := by
  let z : ℂ := p.val.val.1
  let u := rimSourceDirection b p
  let s := compressionDepth b p.val
  have hw : (1 : ℝ) / 2 < ‖z‖ :=
    compressionBand_radius smallWidth b p.val (rimClosedIn b p).property
  have hr : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hw
  have hs : s ∈ Ioo (-1 : ℝ) 1 := in_standardDepth p.property
  have hZ : (u : ℂ) = ‖z‖⁻¹ • z := rfl
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (1 + max s 0)⁻¹ • (u : ℂ) = z
    have hh : (1 + max s 0)⁻¹ = ‖z‖ := by
      rcases p.val.property with hside | hcap
      · have he : s = -2 * compressionHeight b p.val := compressionDepth_side b _ hside
        have hnon : 0 ≤ compressionHeight b p.val := by
          cases b
          · exact unitInterval.nonneg _
          · exact sub_nonneg.mpr (unitInterval.le_one _)
        have hn : s ≤ 0 := by linarith
        change ‖z‖ = 1 at hside
        rw [max_eq_right hn,hside,add_zero,inv_one]
      · have he : s = ‖z‖⁻¹ - 1 :=
          compressionDepth_cap_band smallWidth b p.val (rimClosedIn b p).property hcap
        have hball : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp p.val.val.1.property
        have hge : 1 ≤ ‖z‖⁻¹ := by
          rw [← one_div]
          exact (le_div_iff₀ hr).mpr (by simpa using hball)
        have hnon : 0 ≤ s := by linarith
        rw [max_eq_left hnon,he,show 1 + (‖z‖⁻¹ - 1) = ‖z‖⁻¹ by ring,inv_inv]
    rw [hh,hZ,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · apply Subtype.ext
    rcases p.val.property with hside | hcap
    · have he : s = -2 * compressionHeight b p.val := compressionDepth_side b _ hside
      have hnon : 0 ≤ compressionHeight b p.val := by
        cases b
        · exact unitInterval.nonneg _
        · exact sub_nonneg.mpr (unitInterval.le_one _)
      have hn : s ≤ 0 := by linarith
      rw [compressionMeridian_height u b hn hs.1.le]
      cases b <;> simp only [compressionHeight,Bool.false_eq_true,reduceIte] at he ⊢ <;> linarith
    · have hh := compressionHeight_cap_band smallWidth b p.val (rimClosedIn b p).property hcap
      have he : s = ‖z‖⁻¹ - 1 :=
        compressionDepth_cap_band smallWidth b p.val (rimClosedIn b p).property hcap
      have hball : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp p.val.val.1.property
      have hge : 1 ≤ ‖z‖⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hr).mpr (by simpa using hball)
      have hnon : 0 ≤ s := by linarith
      have hdepth : min (max (-s / 2) 0) (1 / 2) = 0 := by
        rw [max_eq_right (by linarith),min_eq_left (by norm_num)]
      change (if b then 1 - min (max (-s / 2) 0) (1 / 2)
        else min (max (-s / 2) 0) (1 / 2)) = (p.val.val.2 : ℝ)
      rw [hdepth]
      cases b <;> simp only [compressionHeight,Bool.false_eq_true,reduceIte] at hh ⊢ <;> linarith

/-- The accepted angular meridians parametrize a genuine open band in the
literal compression source, with a continuous inverse from direction and depth. -/
def rimSourceHomeomorph (b : Bool) : (S1 × signedRimDepth) ≃ₜ rimSourceOpen b where
  toFun := rimBandParam b
  invFun p := (rimSourceDirection b p,⟨compressionDepth b p.val,p.property⟩)
  left_inv q := by
    apply Prod.ext
    · exact band_direction_read b q
    · exact Subtype.ext (compressionDepth_meridian q.1 b (in_standardDepth q.2.property))
  right_inv p := Subtype.ext (rimBandParam_inverse b p)
  continuous_toFun :=
    ((continuous_joint_meridian b).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have hv : Continuous (Subtype.val : rimSourceOpen b → CylinderSphere) := continuous_subtype_val
    have hi : Continuous (rimClosedIn b) := hv.subtype_mk _
    have hd : Continuous (rimSourceDirection b) :=
      (compressionBandDirection_continuous smallWidth b).comp hi
    have ht : Continuous (fun p : rimSourceOpen b =>
        (⟨compressionDepth b p.val,p.property⟩ : signedRimDepth)) :=
      ((compressionDepth_continuous b).comp hv).subtype_mk _
    exact hd.prodMk ht

theorem rimSourceHomeomorph_apply (b : Bool) (q : S1 × signedRimDepth) :
    (rimSourceHomeomorph b q).val = compressionMeridian q.1 b q.2.val := rfl

end Poincare4D.A9X
