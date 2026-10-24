import VariableWidthTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3VariableWidth
open Set Topology Function Filter
open scoped ContDiff
open ActualC3SmoothCrease (smoothCrease)

theorem smoothMax_zero (q : ℝ) : smoothMax (0,q) = max q 0 := by simp [smoothMax]

theorem smoothMax_eq_max (e q : ℝ) (hq : max e 0 ≤ |q|) :
    smoothMax (e,q) = max q 0 := by
  by_cases he : 0 < e
  · simp only [smoothMax, he, ↓reduceIte]
    exact ActualC3SmoothCrease.smoothCrease_eq_max he ((le_max_left e 0).trans hq)
  · simp [smoothMax, he]

theorem smoothMax_bound (e q : ℝ) : |smoothMax (e,q)| ≤ |q| := by
  by_cases he : 0 < e
  · simpa only [smoothMax, he, ↓reduceIte] using ActualC3SmoothCrease.abs_smoothCrease_le e q
  · simp only [smoothMax, he, ↓reduceIte, abs_of_nonneg (le_max_right q 0)]
    exact max_le (le_abs_self q) (abs_nonneg q)

theorem smoothMax_error (e q : ℝ) : |smoothMax (e,q) - max q 0| ≤ 2 * max e 0 := by
  by_cases hq : max e 0 ≤ |q|
  · rw [smoothMax_eq_max e q hq, sub_self, abs_zero]
    positivity
  · have hm : |max q 0| ≤ |q| := by
      rw [abs_of_nonneg (le_max_right q 0)]
      exact max_le (le_abs_self q) (abs_nonneg q)
    have hb := smoothMax_bound e q
    have ht := abs_sub_le (smoothMax (e,q)) 0 (max q 0)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    have hh : |q| < max e 0 := lt_of_not_ge hq
    linarith

theorem smoothMax_contDiffAt {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ smoothMax p := by
  have hc : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => smoothCrease x.1 x.2) p := by
    unfold smoothCrease
    exact contDiffAt_snd.mul (Real.smoothTransition.contDiff.contDiffAt.comp p
      ((contDiffAt_snd.add contDiffAt_fst).div
        (contDiffAt_const.mul contDiffAt_fst) (by dsimp; positivity)))
  have he : smoothMax =ᶠ[𝓝 p] (fun x : ℝ × ℝ => smoothCrease x.1 x.2) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)] with x hx
    have hx0 : 0 < x.1 := hx
    simp [smoothMax, hx0]
  exact hc.congr_of_eventuallyEq he

theorem smoothMax_continuous : Continuous smoothMax := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : 0 < p.1
  · exact (smoothMax_contDiffAt hp).continuousAt
  · have hp0 : p.1 ≤ 0 := le_of_not_gt hp
    have hv : smoothMax p = max p.2 0 := by simp [smoothMax, hp]
    have hcE : Continuous (fun x : ℝ × ℝ => max x.1 0) := continuous_fst.max continuous_const
    have hcQ : Continuous (fun x : ℝ × ℝ => max x.2 0) := continuous_snd.max continuous_const
    rw [Metric.continuousAt_iff']
    intro eta heta
    have he := (Metric.continuousAt_iff'.mp (hcE.continuousAt (x := p))) (eta/4) (by positivity)
    have hq := (Metric.continuousAt_iff'.mp (hcQ.continuousAt (x := p))) (eta/2) (by positivity)
    filter_upwards [he,hq] with x hxE hxQ
    rw [Real.dist_eq, hv]
    have hE : max x.1 0 < eta/4 := by
      simpa only [max_eq_right hp0, Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right x.1 0)] using hxE
    have hQ : |max x.2 0 - max p.2 0| < eta/2 := by simpa only [Real.dist_eq] using hxQ
    have herr := smoothMax_error x.1 x.2
    have htri := abs_sub_le (smoothMax x) (max x.2 0) (max p.2 0)
    linarith

theorem variableWidthScalarTarget_holds : variableWidthScalarTarget :=
  ⟨smoothMax_continuous, smoothMax_zero, smoothMax_eq_max, smoothMax_error,
    smoothMax_bound, fun _ hp => smoothMax_contDiffAt hp⟩

end Poincare4D.ActualC3VariableWidth
#print axioms Poincare4D.ActualC3VariableWidth.variableWidthScalarTarget_holds
