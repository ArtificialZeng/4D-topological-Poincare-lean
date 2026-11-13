import SBA5R3ParentFacts
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.SBA5.R3

def smoothClip (t : ℝ) : ℝ := t-(t-1)*Real.smoothTransition (t-1)

theorem smoothClip_smooth : ContDiff ℝ ∞ smoothClip := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.sub ((contDiff_id.sub contDiff_const).mul (hs.comp (contDiff_id.sub contDiff_const)))

theorem smoothClip_left {t : ℝ} (ht : t ≤ 1) : smoothClip t = t := by
  simp [smoothClip,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]

theorem smoothClip_right {t : ℝ} (ht : 2 ≤ t) : smoothClip t = 1 := by
  simp [smoothClip,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1)]

theorem smoothClip_positive {t : ℝ} (ht : 0 < t) : 0 < smoothClip t ∧ smoothClip t ≤ 2 := by
  by_cases h1 : t ≤ 1
  · rw [smoothClip_left h1]
    exact ⟨ht,h1.trans (by norm_num)⟩
  · by_cases h2 : 2 ≤ t
    · rw [smoothClip_right h2]
      norm_num
    · have hs0 := Real.smoothTransition.nonneg (t-1)
      have hs1 := Real.smoothTransition.le_one (t-1)
      unfold smoothClip
      constructor <;> nlinarith

theorem smoothClip_deriv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |deriv smoothClip t| ≤ C := by
  have hc : Continuous (fun t => |deriv smoothClip t|) :=
    (smoothClip_smooth.continuous_deriv (by simp)).abs
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro t
  by_cases h1 : t < 1
  · have heq : smoothClip =ᶠ[𝓝 t] id := (eventually_lt_nhds h1).mono fun x hx => smoothClip_left hx.le
    rw [heq.deriv_eq]
    simpa using (le_max_left (1 : ℝ) M)
  · by_cases h2 : 2 < t
    · have heq : smoothClip =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) :=
        (eventually_gt_nhds h2).mono fun x hx => smoothClip_right hx.le
      rw [heq.deriv_eq]
      simpa using (zero_le_one.trans (le_max_left (1 : ℝ) M))
    · exact (hM ⟨t,⟨le_of_not_gt h1,le_of_not_gt h2⟩,rfl⟩).trans (le_max_right _ _)

def clipAt (δ r t : ℝ) : ℝ := δ+r*smoothClip ((t-δ)/r)

theorem clipAt_smooth (δ r : ℝ) : ContDiff ℝ ∞ (clipAt δ r) :=
  contDiff_const.add (contDiff_const.mul (smoothClip_smooth.comp ((contDiff_id.sub contDiff_const).div_const r)))

theorem clipAt_left {δ r t : ℝ} (hr : 0 < r) (ht : t ≤ δ+r) : clipAt δ r t = t := by
  have h : (t-δ)/r ≤ 1 := (div_le_one hr).mpr (by linarith)
  unfold clipAt
  rw [smoothClip_left h]
  field_simp
  ring

theorem clipAt_range {δ r t : ℝ} (hr : 0 < r) (ht : δ < t) :
    δ < clipAt δ r t ∧ clipAt δ r t ≤ δ+2*r := by
  have hs := smoothClip_positive (div_pos (sub_pos.mpr ht) hr)
  unfold clipAt
  constructor
  · exact lt_add_of_pos_right δ (mul_pos hr hs.1)
  · nlinarith
end Poincare4D.SBA5.R3
