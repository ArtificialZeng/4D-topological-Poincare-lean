import HGCocoreMap

/-! The radial conversion covers the Euclidean ball and preserves its first face. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def hg_unstack {n : ℕ} (z : Disk (n+1)) : Disk n × ℝ :=
  (WithLp.toLp 2 (fun i => z i.succ), z 0)

lemma hg_stack_unstack {n : ℕ} (z : Disk (n+1)) : hg_stack (hg_unstack z) = z := by
  ext i
  cases i using Fin.cases <;> rfl

lemma hg_cubeMap_surj {n : ℕ} {r : ℝ} (hr : 0 < r) :
    closedBall (0 : Disk (n+1)) r ⊆ hg_cubeMap r '' closedBall 0 1 := by
  intro z hz
  have hz1 : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
  by_cases hz0 : z = 0
  · exact ⟨0, by simp, by simp [hz0, hg_cubeMap_zero]⟩
  · let u := hg_unstack z
    have hu : u ≠ 0 := by
      intro h
      have hh := hg_stack_unstack z
      change hg_stack u = z at hh
      rw [h, hg_stack_zero] at hh
      exact hz0 hh.symm
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let d : ℝ := ‖z‖ / (r * ‖u‖)
    have hd : 0 < d := div_pos hzn (mul_pos hr hun)
    have hde : d * (r * ‖u‖) = ‖z‖ := div_mul_cancel₀ _ (mul_ne_zero hr.ne' hun.ne')
    let q := d • u
    have hnq : ‖q‖ = d * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    have hq1 : ‖q‖ ≤ 1 := by rw [hnq]; nlinarith
    have hst : hg_stack q = d • z := by rw [hg_stack_smul, hg_stack_unstack]
    have hnst : ‖hg_stack q‖ = d * ‖z‖ := by rw [hst, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    refine ⟨q, by simpa [mem_closedBall, dist_zero_right] using hq1, ?_⟩
    rw [hg_cubeMap, min_eq_right hq1, hnq, hnst, hst, smul_smul]
    have hc : (r * (d * ‖u‖) / (d * ‖z‖)) * d = 1 := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_one_iff_eq (mul_ne_zero hd.ne' hzn.ne')).mpr
      calc
        r * (d * ‖u‖) * d = d * (d * (r * ‖u‖)) := by ring
        _ = d * ‖z‖ := by rw [hde]
    rw [hc, one_smul]

lemma hg_cubeMap_fc {n : ℕ} (r : ℝ) (q : Disk n × ℝ) :
    fc (hg_cubeMap r q) = (r * min 1 ‖q‖ / ‖hg_stack q‖) * q.2 := by
  rw [hg_cubeMap, hg_fc_smul]
  rfl

lemma hg_cubeMap_fc_zero_iff {n : ℕ} {r : ℝ} (hr : 0 < r) (q : Disk n × ℝ) :
    fc (hg_cubeMap r q) = 0 ↔ q.2 = 0 := by
  by_cases hq : q = 0
  · simp [hq, hg_cubeMap_zero, fc]
  · have hm : 0 < min 1 ‖q‖ := lt_min (by norm_num) (norm_pos_iff.mpr hq)
    have hc : 0 < r * min 1 ‖q‖ / ‖hg_stack q‖ :=
      div_pos (mul_pos hr hm) (norm_pos_iff.mpr (hg_stack_ne_zero hq))
    rw [hg_cubeMap_fc, mul_eq_zero]
    simp [hc.ne']

lemma hg_cubeMap_fc_nonneg_iff {n : ℕ} {r : ℝ} (hr : 0 < r) (q : Disk n × ℝ) :
    0 ≤ fc (hg_cubeMap r q) ↔ 0 ≤ q.2 := by
  by_cases hq : q = 0
  · simp [hq, hg_cubeMap_zero, fc]
  · have hm : 0 < min 1 ‖q‖ := lt_min (by norm_num) (norm_pos_iff.mpr hq)
    have hc : 0 < r * min 1 ‖q‖ / ‖hg_stack q‖ :=
      div_pos (mul_pos hr hm) (norm_pos_iff.mpr (hg_stack_ne_zero hq))
    rw [hg_cubeMap_fc]
    exact mul_nonneg_iff_of_pos_left hc

end Poincare4D.H1.Handle
