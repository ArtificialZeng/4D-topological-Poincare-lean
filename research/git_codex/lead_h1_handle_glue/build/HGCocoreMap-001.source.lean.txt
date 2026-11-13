import HGCocoreRadius

/-! Coordinate-aligned radial conversion of the sup-norm cocore ball. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def hg_stack {n : ℕ} (q : Disk n × ℝ) : Disk (n + 1) :=
  WithLp.toLp 2 (Fin.cons q.2 (fun i => q.1 i))

lemma hg_stack_zero (n : ℕ) : hg_stack (0 : Disk n × ℝ) = 0 := by
  ext i
  cases i using Fin.cases <;> simp [hg_stack]

lemma hg_stack_injective (n : ℕ) : Injective (@hg_stack n) := by
  intro x y h
  apply Prod.ext
  · ext i
    exact congrArg (fun z : Disk (n+1) => z i.succ) h
  · exact congrArg (fun z : Disk (n+1) => z 0) h

lemma hg_stack_smul {n : ℕ} (a : ℝ) (q : Disk n × ℝ) : hg_stack (a • q) = a • hg_stack q := by
  ext i
  cases i using Fin.cases <;> simp [hg_stack]

lemma hg_stack_continuous (n : ℕ) : Continuous (@hg_stack n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_snd
  | succ i => exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_fst

lemma hg_stack_ne_zero {n : ℕ} {q : Disk n × ℝ} (hq : q ≠ 0) : hg_stack q ≠ 0 := by
  intro h
  exact hq (hg_stack_injective n (h.trans (hg_stack_zero n).symm))

def hg_cubeMap {n : ℕ} (r : ℝ) (q : Disk n × ℝ) : Disk (n+1) :=
  (r * min 1 ‖q‖ / ‖hg_stack q‖) • hg_stack q

lemma hg_cubeMap_zero (n : ℕ) (r : ℝ) : hg_cubeMap r (0 : Disk n × ℝ) = 0 := by
  simp [hg_cubeMap, hg_stack_zero]

lemma hg_cubeMap_norm {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (q : Disk n × ℝ) :
    ‖hg_cubeMap r q‖ = r * min 1 ‖q‖ := by
  by_cases hq : q = 0
  · simp [hq, hg_cubeMap_zero]
  · have hn : ‖hg_stack q‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_stack_ne_zero hq)
    have hm : 0 ≤ min 1 ‖q‖ := le_min (by norm_num) (norm_nonneg _)
    have hc : 0 ≤ r * min 1 ‖q‖ / ‖hg_stack q‖ := div_nonneg (mul_nonneg hr hm) (norm_nonneg _)
    rw [hg_cubeMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact div_mul_cancel₀ _ hn

lemma hg_cubeMap_continuous {n : ℕ} {r : ℝ} (hr : 0 ≤ r) : Continuous (@hg_cubeMap n r) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q = 0
  · subst q
    change Tendsto (hg_cubeMap r) (𝓝 0) (𝓝 (hg_cubeMap r 0))
    rw [hg_cubeMap_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [hg_cubeMap_norm hr]
    convert (continuous_const.mul (continuous_const.min continuous_norm)).tendsto (0 : Disk n × ℝ) using 1 <;> simp
  · unfold hg_cubeMap
    have hn : ‖hg_stack q‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_stack_ne_zero hq)
    exact ((continuous_const.mul (continuous_const.min continuous_norm)).continuousAt.div
      (hg_stack_continuous n).continuousAt.norm hn).smul (hg_stack_continuous n).continuousAt

lemma hg_cubeMap_injOn {n : ℕ} {r : ℝ} (hr : 0 < r) :
    InjOn (@hg_cubeMap n r) (closedBall 0 1) := by
  intro x hx y hy he
  have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  have hn : ‖x‖ = ‖y‖ := by
    have hh := congrArg norm he
    rw [hg_cubeMap_norm hr.le, hg_cubeMap_norm hr.le, min_eq_right hx1, min_eq_right hy1] at hh
    nlinarith
  by_cases hx0 : x = 0
  · subst x
    have : y = 0 := norm_eq_zero.mp (by simpa using hn.symm)
    exact this.symm
  · let a : ℝ := r * min 1 ‖x‖ / ‖hg_stack x‖
    let b : ℝ := r * min 1 ‖y‖ / ‖hg_stack y‖
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hny : 0 < ‖y‖ := by rwa [← hn]
    have hy0 : y ≠ 0 := norm_pos_iff.mp hny
    have ha : 0 < a := by
      dsimp [a]
      rw [min_eq_right hx1]
      exact div_pos (mul_pos hr hnx) (norm_pos_iff.mpr (hg_stack_ne_zero hx0))
    have hb : 0 < b := by
      dsimp [b]
      rw [min_eq_right hy1]
      exact div_pos (mul_pos hr hny) (norm_pos_iff.mpr (hg_stack_ne_zero hy0))
    have hv : a • x = b • y := by
      apply hg_stack_injective n
      rw [hg_stack_smul, hg_stack_smul]
      exact he
    have hab : a = b := by
      have hh := congrArg norm hv
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_pos hb, ← hn] at hh
      nlinarith
    rw [← hab] at hv
    have hh := congrArg (fun z : Disk n × ℝ => a⁻¹ • z) hv
    simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using hh

end Poincare4D.H1.Handle
