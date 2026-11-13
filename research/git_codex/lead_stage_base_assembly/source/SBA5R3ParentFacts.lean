import SBA5R3Halves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.SBA5.R3
open ParentCollarLead

theorem jCut_eq_one {η X : ℝ} (hη : 0 < η) (hX : |X| ≤ η/2) : jCut η X = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : 2*|X|/η ≤ 1 := (div_le_one hη).mpr (by linarith)
  linarith

theorem junction_cutoff_agrees (negative j : Bool) (lam : ℝ → ℝ) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') (q : ℂ × ℂ)
    (hX : |q.1.re-ThreeStageSmoothAtlas.jTau j| ≤ min η η'/2) :
    jPolarR2 negative j lam η q = jPolarR2 negative j lam η' q := by
  have h1 : |q.1.re-ThreeStageSmoothAtlas.jTau j| ≤ η/2 :=
    hX.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have h2 : |q.1.re-ThreeStageSmoothAtlas.jTau j| ≤ η'/2 :=
    hX.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  simp only [jPolarR2,jLocalR2,jCut_eq_one hη h1,jCut_eq_one hη' h2]

theorem profile_nonneg {lam : ℝ → ℝ} {δ L κ : ℝ} (h : IsProfile lam δ L κ) (t : ℝ) : 0 ≤ lam t := by
  by_cases ht : t ≤ δ
  · rw [h.2.1 t ht]
  · exact (h.2.2.1 t (lt_of_not_ge ht)).le

theorem profile_deriv_zero {lam : ℝ → ℝ} {δ L κ : ℝ} (h : IsProfile lam δ L κ) : deriv lam δ = 0 := by
  have hm : IsLocalMin lam δ := by
    change ∀ᶠ t in 𝓝 δ, lam δ ≤ lam t
    exact Filter.Eventually.of_forall fun t => by rw [h.2.1 δ le_rfl]; exact profile_nonneg h t
  exact hm.deriv_eq_zero

theorem profile_small_deriv {lam : ℝ → ℝ} {δ L κ c : ℝ} (h : IsProfile lam δ L κ) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t-δ| < r → |deriv lam t| < c := by
  have hcont : Continuous (deriv lam) := h.1.continuous_deriv (by simp)
  have hU : IsOpen {t : ℝ | |deriv lam t| < c} := isOpen_lt hcont.abs continuous_const
  have hδ : δ ∈ {t : ℝ | |deriv lam t| < c} := by
    change |deriv lam δ| < c
    rw [profile_deriv_zero h,abs_zero]
    exact hc
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU δ hδ
  exact ⟨r,hr,fun t ht => hsub (by simpa only [Metric.mem_ball,Real.dist_eq] using ht)⟩
end Poincare4D.SBA5.R3
