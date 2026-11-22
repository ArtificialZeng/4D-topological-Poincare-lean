import A9XJoinHinge5

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X

def joinHinge (w s : ℝ) : ℝ :=
  if 0 < w then w * joinHingeUnit (s/w) else max s 0

theorem joinHinge_of_width_nonpos {w : ℝ} (hw : w ≤ 0) (s : ℝ) :
    joinHinge w s = max s 0 := ite_eq_right (not_lt.mpr hw)

theorem joinHinge_fixed {w s : ℝ} (hs : w ≤ |s|) :
    joinHinge w s = max s 0 := by
  by_cases hw : 0 < w
  · rw [joinHinge,ite_eq_left hw]
    rcases le_total 0 s with hp | hn
    · rw [abs_of_nonneg hp] at hs
      rw [joinHingeUnit_right ((le_div_iff₀ hw).mpr (by simpa using hs)),
        mul_div_cancel₀ _ hw.ne',max_eq_left hp]
    · rw [abs_of_nonpos hn] at hs
      rw [joinHingeUnit_zero ((div_le_iff₀ hw).mpr (by linarith)),
        mul_zero,max_eq_right hn]
  · exact joinHinge_of_width_nonpos (le_of_not_gt hw) s

theorem joinHinge_middle {w s : ℝ} (hw : 0 < w) (hs : |s| ≤ w) :
    max s 0 ≤ joinHinge w s ∧ joinHinge w s ≤ w := by
  have hh : |s/w| ≤ 1 := by rw [abs_div,abs_of_pos hw,div_le_one hw]; exact hs
  have h := joinHingeUnit_middle hh
  rw [joinHinge,ite_eq_left hw]
  have h' := mul_le_mul_of_nonneg_left h.1 hw.le
  rw [mul_max_of_nonneg _ _ hw.le,mul_div_cancel₀ _ hw.ne',mul_zero] at h'
  exact ⟨h',mul_le_of_le_one_right hw.le h.2⟩

theorem joinHinge_deviation (w s : ℝ) : |joinHinge w s - max s 0| ≤ max w 0 := by
  by_cases hw : 0 < w
  · rcases le_total w |s| with hs | hs
    · rw [joinHinge_fixed hs,sub_self,abs_zero]; exact le_max_right _ _
    · obtain ⟨h₁,h₂⟩ := joinHinge_middle hw hs
      rw [abs_of_nonneg (sub_nonneg.mpr h₁),max_eq_left hw.le]
      linarith [le_max_right s 0]
  · rw [joinHinge_of_width_nonpos (le_of_not_gt hw),sub_self,abs_zero]
    exact le_max_right _ _

theorem joinHinge_smooth {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => joinHinge z.1 z.2) p := by
  have he : (fun z : ℝ × ℝ => joinHinge z.1 z.2) =ᶠ[𝓝 p]
      (fun z => z.1 * joinHingeUnit (z.2/z.1)) := by
    apply Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)
    intro z hz
    exact ite_eq_left hz
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.2/z.1) p :=
    contDiffAt_snd.div contDiffAt_fst hp.ne'
  exact (contDiffAt_fst.mul (joinHingeUnit_smooth.contDiffAt.comp p hd)).congr_of_eventuallyEq he

theorem joinHinge_deriv {w : ℝ} (hw : 0 < w) (s : ℝ) :
    HasDerivAt (joinHinge w) (joinStep (s/w)) s := by
  have h := ((joinHingeUnit_deriv (s/w)).comp s ((hasDerivAt_id s).div_const w)).const_mul w
  have he : w * (joinStep (s/w) * ((1 : ℝ)/w)) = joinStep (s/w) := by
    field_simp [hw.ne']
  rw [he] at h
  convert h using 1
  funext x
  exact ite_eq_left hw

theorem joinHinge_continuous : Continuous (fun z : ℝ × ℝ => joinHinge z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : 0 < p.1
  · exact (joinHinge_smooth hp).continuousAt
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
  rw [Real.dist_eq,joinHinge_of_width_nonpos hn]
  have hdeviation : |joinHinge q.1 q.2 - max q.2 0| < ε/2 :=
    (joinHinge_deviation q.1 q.2).trans_lt (max_lt hq₁ (by linarith))
  have hdiff : |max q.2 0 - max p.2 0| < ε/2 := by
    simpa only [Real.dist_eq] using hB
  exact (abs_sub_le _ (max q.2 0) _).trans_lt ((add_lt_add hdeviation hdiff).trans_eq (by ring))

end Poincare4D.A9X
