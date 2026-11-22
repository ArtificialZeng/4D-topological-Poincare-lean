import A9XNegativeModel3
import A9XCoreTrack4

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)

/-- Smooth the positive part at positive width and keep its exact closed
zero-width trace. -/
def bendPositive (w s : ℝ) : ℝ :=
  if 0 < w then s * Real.smoothTransition ((s+w)/(2*w)) else max s 0

theorem bendPositive_of_nonpos_width {w : ℝ} (hw : w ≤ 0) (s : ℝ) :
    bendPositive w s = max s 0 := ite_eq_right (not_lt.mpr hw)

theorem bendPositive_left {w s : ℝ} (hw : 0 < w) (hs : s ≤ -w) :
    bendPositive w s = 0 := by
  rw [bendPositive,ite_eq_left hw,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),mul_zero]

theorem bendPositive_right {w s : ℝ} (hw : 0 < w) (hs : w ≤ s) :
    bendPositive w s = s := by
  have he : 1 ≤ (s+w)/(2*w) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  rw [bendPositive,ite_eq_left hw,Real.smoothTransition.one_of_one_le he,mul_one]

theorem bendPositive_deviation (w s : ℝ) :
    |bendPositive w s - max s 0| ≤ max w 0 := by
  by_cases hw : 0 < w
  · rw [max_eq_left hw.le]
    by_cases hsl : s ≤ -w
    · rw [bendPositive_left hw hsl,max_eq_right (by linarith),sub_self,abs_zero]
      exact hw.le
    by_cases hsr : w ≤ s
    · rw [bendPositive_right hw hsr,max_eq_left (hw.le.trans hsr),sub_self,abs_zero]
      exact hw.le
    have hC := Real.smoothTransition.nonneg ((s+w)/(2*w))
    have h₁ := Real.smoothTransition.le_one ((s+w)/(2*w))
    rw [bendPositive,ite_eq_left hw]
    obtain hs | hs := le_total 0 s
    · rw [max_eq_left hs]
      apply abs_le.mpr
      have h := mul_le_of_le_one_right hs h₁
      exact ⟨by linarith [mul_nonneg hs hC],by linarith⟩
    · rw [max_eq_right hs,sub_zero]
      apply abs_le.mpr
      exact ⟨by linarith [mul_le_mul_of_nonpos_left h₁ hs],(mul_nonpos_of_nonpos_of_nonneg hs hC).trans hw.le⟩
  · rw [bendPositive_of_nonpos_width (le_of_not_gt hw),sub_self,abs_zero]
    exact le_max_right _ _

theorem bendPositive_stationary {w s : ℝ} (h : w ≤ |s|) :
    bendPositive w s = max s 0 := by
  by_cases hw : 0 < w
  · obtain hs | hs := le_total 0 s
    · rw [abs_of_nonneg hs] at h
      rw [bendPositive_right hw h,max_eq_left hs]
    · rw [abs_of_nonpos hs] at h
      rw [bendPositive_left hw (by linarith),max_eq_right hs]
  · exact bendPositive_of_nonpos_width (le_of_not_gt hw) _

theorem bendPositive_smooth {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => bendPositive z.1 z.2) p := by
  have he : (fun z : ℝ × ℝ => bendPositive z.1 z.2) =ᶠ[𝓝 p]
      (fun z => z.2 * Real.smoothTransition ((z.2+z.1)/(2*z.1))) := by
    apply Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)
    intro z hz
    exact ite_eq_left hz
  have hQ : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.2+z.1)/(2*z.1)) p :=
    (contDiffAt_snd.add contDiffAt_fst).div (contDiffAt_const.mul contDiffAt_fst)
      (mul_ne_zero (by norm_num) hp.ne')
  exact (contDiffAt_snd.mul (Real.smoothTransition.contDiff.contDiffAt.comp p hQ)).congr_of_eventuallyEq he

theorem bendPositive_continuous : Continuous (fun z : ℝ × ℝ => bendPositive z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : 0 < p.1
  · exact (bendPositive_smooth hp).continuousAt
  have hn : p.1 ≤ 0 := le_of_not_gt hp
  have hC : Continuous (fun z : ℝ × ℝ => max z.2 0) := continuous_snd.max continuous_const
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδC⟩ := Metric.continuousAt_iff.mp hC.continuousAt (ε/2) (by linarith)
  refine ⟨min δ (ε/2),lt_min hδ (by linarith),?_⟩
  intro q hq
  have h₁ : |q.1-p.1| < ε/2 := by
    have hl : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hq' := hl.trans_lt (hq.trans_le (min_le_right _ _))
    simpa only [Real.dist_eq] using hq'
  have hq₁ : q.1 < ε/2 := by
    have ha := (abs_lt.mp h₁).2
    linarith
  have hB := hδC (hq.trans_le (min_le_left _ _))
  rw [Real.dist_eq,bendPositive_of_nonpos_width hn]
  have hdeviation : |bendPositive q.1 q.2 - max q.2 0| < ε/2 :=
    (bendPositive_deviation q.1 q.2).trans_lt (max_lt hq₁ (by linarith))
  have hdiff : |max q.2 0 - max p.2 0| < ε/2 := by
    simpa only [Real.dist_eq] using hB
  exact (abs_sub_le _ (max q.2 0) _).trans_lt ((add_lt_add hdeviation hdiff).trans_eq (by ring))

def bendWidth (t : ℝ) : ℝ := t*(1-t)/128

theorem bendWidth_bounds (u : unitInterval) :
    0 ≤ bendWidth u.val ∧ bendWidth u.val ≤ u.val/128 ∧ bendWidth u.val ≤ (1-u.val)/128 := by
  have hu₀ := u.property.1
  have hu₁ := u.property.2
  unfold bendWidth
  refine ⟨by positivity,?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hu₀ (by linarith)) (by norm_num)
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by linarith) hu₁) (by norm_num)

theorem bendWidth_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < bendWidth t :=
  div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (by norm_num)

def movingBendPositive (m t s : ℝ) : ℝ :=
  (1-m) * max s 0 + m * bendPositive (bendWidth t) s

theorem movingBend_stationary (m t s : ℝ) (h : bendWidth t ≤ |s|) :
    movingBendPositive m t s = max s 0 := by
  unfold movingBendPositive
  rw [bendPositive_stationary h]
  ring

theorem movingBend_zero (t s : ℝ) : movingBendPositive 0 t s = max s 0 := by
  simp [movingBendPositive]

theorem movingBend_width_zero (m t s : ℝ) (ht : bendWidth t = 0) :
    movingBendPositive m t s = max s 0 :=
  movingBend_stationary m t s (ht ▸ abs_nonneg _)

theorem movingBend_deviation (m u : unitInterval) (s : ℝ) :
    |movingBendPositive m.val u.val s - max s 0| ≤ bendWidth u.val := by
  have h := bendWidth_bounds u
  have he : movingBendPositive m.val u.val s - max s 0 =
      m.val * (bendPositive (bendWidth u.val) s - max s 0) := by unfold movingBendPositive; ring
  rw [he,abs_mul,abs_of_nonneg m.property.1]
  have hb := bendPositive_deviation (bendWidth u.val) s
  rw [max_eq_left h.1] at hb
  exact (mul_le_of_le_one_left (abs_nonneg _) m.property.2).trans hb

end Poincare4D.A9X
