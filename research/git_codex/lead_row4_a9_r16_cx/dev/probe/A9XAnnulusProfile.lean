import A9XFoldHomotopy

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X

def terminalRadius (r : ℝ) : ℝ := unfoldRadius 1 r

def terminalAngle (r : ℝ) : ℝ := unfoldAngle 1 r

theorem terminalRadius_formula (r : ℝ) :
    terminalRadius r = 7 / 8 + (1 - foldBump r) * |r - 7 / 8| := by
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  rcases le_total r (7 / 8) with hl | hr
  · simp only [terminalRadius,unfoldRadius,hOne,one_mul,foldedRadius,
      max_eq_right (by linarith : r ≤ 7 / 4 - r),abs_of_nonpos (by linarith : r - 7 / 8 ≤ 0)]
    ring
  · simp only [terminalRadius,unfoldRadius,hOne,one_mul,foldedRadius,
      max_eq_left (by linarith : 7 / 4 - r ≤ r),abs_of_nonneg (by linarith : 0 ≤ r - 7 / 8)]
    ring

theorem terminalAngle_formula (r : ℝ) : terminalAngle r = foldBump r * (r - 7 / 8) := by
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp [terminalAngle,unfoldAngle,hOne]

theorem foldBump_smooth : ContDiff ℝ ∞ foldBump := by
  unfold foldBump
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem terminalAngle_smooth : ContDiff ℝ ∞ terminalAngle := by
  rw [show terminalAngle = (fun r => foldBump r * (r - 7 / 8)) from funext terminalAngle_formula]
  exact foldBump_smooth.mul (contDiff_id.sub contDiff_const)

private theorem radius_left {r : ℝ} (hr : r < 7 / 8) :
    terminalRadius =ᶠ[𝓝 r] (fun x => 7 / 8 + (1 - foldBump x) * (7 / 8 - x)) := by
  apply Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hr)
  intro x hx
  have hx' : x - 7 / 8 ≤ 0 := sub_nonpos.mpr hx.le
  rw [terminalRadius_formula,abs_of_nonpos hx']
  ring

private theorem radius_right {r : ℝ} (hr : 7 / 8 < r) :
    terminalRadius =ᶠ[𝓝 r] (fun x => 7 / 8 + (1 - foldBump x) * (x - 7 / 8)) := by
  apply Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr)
  intro x hx
  rw [terminalRadius_formula,abs_of_nonneg (sub_nonneg.mpr hx.le)]

theorem terminalRadius_smooth (r : ℝ) : ContDiffAt ℝ ∞ terminalRadius r := by
  rcases lt_trichotomy r (7 / 8) with h | h | h
  · exact (contDiff_const.add ((contDiff_const.sub foldBump_smooth).mul
      (contDiff_const.sub contDiff_id))).contDiffAt.congr_of_eventuallyEq (radius_left h)
  · subst r
    have he : terminalRadius =ᶠ[𝓝 (7 / 8 : ℝ)] (fun _ => (7 / 8 : ℝ)) := by
      apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds
        (show (7 / 8 : ℝ) ∈ Ioo (27 / 32) (29 / 32) by norm_num))
      intro x hx
      simp [terminalRadius_formula,foldBump_one hx.1.le hx.2.le]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiff_const.add ((contDiff_const.sub foldBump_smooth).mul
      (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq (radius_right h)

private theorem bump_deriv_left {r : ℝ} (h : r < 7 / 8) : 0 ≤ deriv foldBump r := by
  let L : ℝ → ℝ := fun x => Real.smoothTransition (32 * (x - 13 / 16))
  have he : foldBump =ᶠ[𝓝 r] L := by
    apply Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds h)
    intro x hx
    change x < (7 : ℝ) / 8 at hx
    simp [foldBump,L,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 32 * (15 / 16 - x))]
  have hL : Monotone L := by
    intro x y hxy
    exact Real.smoothTransition.monotone (by linarith)
  rw [he.deriv_eq]
  exact hL.deriv_nonneg

private theorem bump_deriv_right {r : ℝ} (h : 7 / 8 < r) : deriv foldBump r ≤ 0 := by
  let U : ℝ → ℝ := fun x => Real.smoothTransition (32 * (15 / 16 - x))
  have he : foldBump =ᶠ[𝓝 r] U := by
    apply Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h)
    intro x hx
    change (7 : ℝ) / 8 < x at hx
    simp [foldBump,U,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 32 * (x - 13 / 16))]
  have hU : Antitone U := by
    intro x y hxy
    exact Real.smoothTransition.monotone (by linarith)
  rw [he.deriv_eq]
  exact hU.deriv_nonpos

/-- Across the interpolation shoulders and the central annulus,
at least one of the radial and phase derivatives is nonzero. -/
theorem terminalProfile_regular (r : ℝ) :
    deriv terminalRadius r ≠ 0 ∨ deriv terminalAngle r ≠ 0 := by
  have db : HasDerivAt foldBump (deriv foldBump r) r :=
    (foldBump_smooth.differentiable (by simp) r).hasDerivAt
  by_cases hB : foldBump r = 1
  · right
    have hmax : IsLocalMax foldBump r := Filter.Eventually.of_forall
      (fun x => hB.symm ▸ foldBump_le_one x)
    have hd : HasDerivAt terminalAngle 1 r := by
      have h := db.mul ((hasDerivAt_id r).sub_const (7 / 8))
      have hx : deriv foldBump r = 0 := hmax.deriv_eq_zero
      rw [show terminalAngle = (fun r => foldBump r * (r - 7 / 8)) from funext terminalAngle_formula]
      change HasDerivAt (foldBump * (fun x : ℝ => x - 7 / 8)) 1 r
      simpa only [hx,hB,zero_mul,one_mul,zero_add,id_eq] using h
    rw [hd.deriv]
    exact one_ne_zero
  · left
    have hlt : foldBump r < 1 := lt_of_le_of_ne (foldBump_le_one r) hB
    have hr : r ≠ 7 / 8 := by
      intro h
      subst r
      exact hB (foldBump_one (by norm_num) (by norm_num))
    have hbase := (hasDerivAt_const r (1 : ℝ)).sub db
    rcases lt_or_gt_of_ne hr with h | h
    · have hd := (hbase.mul ((hasDerivAt_id r).const_sub (7 / 8))).const_add (7 / 8)
      rw [(radius_left h).deriv_eq]
      erw [hd.deriv]
      have hnon := mul_nonneg (bump_deriv_left h) (sub_nonneg.mpr h.le)
      simp only [zero_sub,id_eq,Pi.sub_apply] 
      nlinarith
    · have hd := (hbase.mul ((hasDerivAt_id r).sub_const (7 / 8))).const_add (7 / 8)
      rw [(radius_right h).deriv_eq]
      erw [hd.deriv]
      have hnon := mul_nonpos_of_nonpos_of_nonneg (bump_deriv_right h) (sub_nonneg.mpr h.le)
      simp only [zero_sub,id_eq,Pi.sub_apply]
      nlinarith

end Poincare4D.A9X
