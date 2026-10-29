import OuterOnlyClipTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOuterOnlySourceClip
open Set Function Filter Metric Topology

lemma outer_clip_continuous {r : ℝ} (hr : 0 < r) : Continuous (outerOnlyClip r) := by
  have hc : Continuous (fun z : ℂ => r / max r ‖z‖) :=
    continuous_const.div (continuous_const.max continuous_norm)
      (fun z => ne_of_gt (hr.trans_le (le_max_left _ ‖z‖)))
  exact hc.smul continuous_id

lemma outer_homotopy_continuous {r : ℝ} (hr : 0 < r) : Continuous (outerOnlyHomotopy r) :=
  ((continuous_const.sub continuous_fst).smul continuous_snd).add
    (continuous_fst.smul ((outer_clip_continuous hr).comp continuous_snd))

lemma outer_homotopy_start (r : ℝ) (z : ℂ) : outerOnlyHomotopy r (0,z) = z := by
  simp [outerOnlyHomotopy]

lemma outer_homotopy_finish (r : ℝ) (z : ℂ) : outerOnlyHomotopy r (1,z) = outerOnlyClip r z := by
  simp [outerOnlyHomotopy]

lemma outer_clip_fixed {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) :
    outerOnlyClip r z = z := by
  rw [outerOnlyClip,max_eq_left (mem_closedBall_zero_iff.mp hz),div_self hr.ne',one_smul]

lemma outer_clip_mem {r : ℝ} (hr : 0 < r) (z : ℂ) : outerOnlyClip r z ∈ closedBall (0:ℂ) r := by
  by_cases hz : ‖z‖ ≤ r
  · rw [outer_clip_fixed hr (mem_closedBall_zero_iff.mpr hz)]
    exact mem_closedBall_zero_iff.mpr hz
  · have hlarge : r ≤ ‖z‖ := (lt_of_not_ge hz).le
    have hn : 0 < ‖z‖ := hr.trans_le hlarge
    apply mem_closedBall_zero_iff.mpr
    have heq : ‖outerOnlyClip r z‖ = r := by
      rw [outerOnlyClip,max_eq_right hlarge,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr.le hn.le),div_mul_cancel₀ _ hn.ne']
    exact heq.le

/-- EVERY disk point is fixed, independent of any residual/hole data. -/
lemma outer_homotopy_fixed {r : ℝ} (hr : 0 < r) (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) r) : outerOnlyHomotopy r (t,z) = z := by
  change (1-t) • z + t • outerOnlyClip r z = z
  rw [outer_clip_fixed hr hz,←add_smul]
  simp

lemma outer_clip_along_homotopy {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (z : ℂ) :
    outerOnlyClip r (outerOnlyHomotopy r (t,z)) = outerOnlyClip r z := by
  by_cases hz : ‖z‖ ≤ r
  · rw [outer_homotopy_fixed hr t (mem_closedBall_zero_iff.mpr hz)]
  · have hlarge : r ≤ ‖z‖ := (lt_of_not_ge hz).le
    have hn : 0 < ‖z‖ := hr.trans_le hlarge
    have hfrac : 0 < r / ‖z‖ := div_pos hr hn
    have hfrac_le : r / ‖z‖ ≤ 1 := (div_le_one hn).mpr hlarge
    let k : ℝ := (1-t) + t*(r/‖z‖)
    have hk : 0 < k := by
      dsimp [k]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hfrac_le)]
    have hH : outerOnlyHomotopy r (t,z) = k • z := by
      change (1-t) • z + t • ((r / max r ‖z‖) • z) = k • z
      rw [max_eq_right hlarge,smul_smul,←add_smul]
    have hnorm : ‖outerOnlyHomotopy r (t,z)‖ = k*‖z‖ := by
      rw [hH,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    have hge : r ≤ ‖outerOnlyHomotopy r (t,z)‖ := by
      rw [hnorm]
      dsimp [k]
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hlarge)]
    change (r / max r ‖outerOnlyHomotopy r (t,z)‖) • outerOnlyHomotopy r (t,z) =
      (r / max r ‖z‖) • z
    rw [max_eq_right hge,max_eq_right hlarge,hnorm,hH,smul_smul]
    congr 1
    field_simp [hk.ne',hn.ne']

lemma composed_time_mem {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    s+t-s*t ∈ Icc (0:ℝ) 1 := by
  constructor
  · nlinarith [hs.1,mul_nonneg (sub_nonneg.mpr hs.2) ht.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)]

lemma outer_homotopy_semigroup {r : ℝ} (hr : 0 < r) (s : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (z : ℂ) :
    outerOnlyHomotopy r (s,outerOnlyHomotopy r (t,z)) = outerOnlyHomotopy r (s+t-s*t,z) := by
  change (1-s) • outerOnlyHomotopy r (t,z) +
    s • outerOnlyClip r (outerOnlyHomotopy r (t,z)) = _
  rw [outer_clip_along_homotopy hr ht z]
  unfold outerOnlyHomotopy
  module

theorem outerOnlyClipTarget_holds : outerOnlyClipTarget := by
  intro r hr
  exact ⟨{
    clip_continuous := outer_clip_continuous hr
    homotopy_continuous := outer_homotopy_continuous hr
    start := outer_homotopy_start r
    finish := outer_homotopy_finish r
    clip_range := fun z _ => outer_clip_mem hr z
    clip_fixed := fun _ hz => outer_clip_fixed hr hz
    homotopy_fixed := fun t _ hz => outer_homotopy_fixed hr t hz
    clip_along_homotopy := fun _ ht z => outer_clip_along_homotopy hr ht z
    semigroup := fun s _ _ ht z => outer_homotopy_semigroup hr s ht z
  }⟩

end Poincare4D.ActualOuterOnlySourceClip
#print axioms Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget_holds
