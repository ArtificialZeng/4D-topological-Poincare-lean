import ARCCutoff
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff NNReal
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth germ with zero first jet has a globally smooth compactly supported
extension with Lipschitz constant less than one. -/
theorem small_jet_extension {g : E → E} {S : Set E} (hS : IsOpen S) (h0 : (0:E) ∈ S)
    (hg : ContDiffOn ℝ ∞ g S) (hg0 : g 0 = 0) (hd0 : fderiv ℝ g 0 = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (F : E → E) (K : ℝ≥0) (b : ℝ), 0 < b ∧ K < 1 ∧
      ContDiff ℝ ∞ F ∧ LipschitzWith K F ∧
      (∀ x ∈ ball (0:E) b, F x = g x) ∧
      (∀ x, x ∉ ball (0:E) R → F x = 0) := by
  let ψ : ContDiffBump (0:E) := ⟨1/2, 1, by norm_num, by norm_num⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
    (ψ.contDiff : ContDiff ℝ ∞ (ψ : E → ℝ)) (by simp)
  let C : ℝ≥0 := ⟨1 / (2 * ((L:ℝ) + 1)), by positivity⟩
  have hC : (0:ℝ) < C := by
    change 0 < 1 / (2 * ((L:ℝ) + 1))
    positivity
  have hdf := (hg.contDiffAt (hS.mem_nhds h0)).continuousAt_fderiv (by simp)
  have hn : {x | ‖fderiv ℝ g x‖ < C} ∈ 𝓝 (0:E) := by
    change (fun x => ‖fderiv ℝ g x‖) ⁻¹' Iio (C:ℝ) ∈ 𝓝 (0:E)
    apply hdf.norm.preimage_mem_nhds
    apply isOpen_Iio.mem_nhds
    change ‖fderiv ℝ g 0‖ < (C:ℝ)
    rw [hd0, norm_zero]
    exact hC
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hS.mem_nhds h0) hn)
  have hgd : ∀ x ∈ ball (0:E) δ, DifferentiableAt ℝ g x := by
    intro x hx
    exact (hg.contDiffAt (hS.mem_nhds (hδsub hx).1)).differentiableAt (by simp)
  have hglip : LipschitzOnWith C g (ball (0:E) δ) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le hgd _ (convex_ball _ _)
    intro x hx
    exact_mod_cast (hδsub hx).2.le
  let r := min δ R / 2
  have hr : 0 < r := half_pos (lt_min hδ hR)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hR)).trans_le (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hδ hR)).trans_le (min_le_right _ _)
  let θ : E → ℝ := fun x => ψ (r⁻¹ • x)
  have hscale : LipschitzWith ‖r⁻¹‖₊ (fun x:E => r⁻¹ • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, coe_nnnorm, le_refl]
  have hθlip : LipschitzWith (L * ‖r⁻¹‖₊) θ := hL.comp hscale
  have hθsmooth : ContDiff ℝ ∞ θ := ψ.contDiff.comp (contDiff_const.smul contDiff_id)
  have hθ1 : ∀ x, ‖θ x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg ψ.nonneg]
    exact ψ.le_one
  have hθzero : ∀ x, x ∉ ball (0:E) r → θ x = 0 := by
    intro x hx
    apply ψ.zero_of_le_dist
    change 1 ≤ dist (r⁻¹ • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hx' : r ≤ ‖x‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hx
    exact (le_inv_mul_iff₀ hr).mpr (by simpa using hx')
  have hθsupport : tsupport θ ⊆ ball (0:E) δ := by
    apply (closure_mono (show support θ ⊆ ball (0:E) r from ?_)).trans
    · exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
        (closedBall_subset_ball hrδ)
    · intro x hx
      by_contra h
      exact hx (hθzero x h)
  have hbound : ∀ x ∈ ball (0:E) r, ‖g x‖ ≤ (C * ⟨r,hr.le⟩ : ℝ≥0) := by
    intro x hx
    have hh := hglip.norm_sub_le (ball_subset_ball hrδ.le hx) (mem_ball_self hδ)
    rw [hg0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hx).le) C.coe_nonneg)
  let K : ℝ≥0 := C + (L * ‖r⁻¹‖₊) * (C * ⟨r,hr.le⟩)
  have hK : K < 1 := by
    change (C:ℝ) + ((L:ℝ) * ‖r⁻¹‖) * ((C:ℝ) * r) < 1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    change 1 / (2 * ((L:ℝ)+1)) + ((L:ℝ) * r⁻¹) *
      ((1 / (2 * ((L:ℝ)+1))) * r) < 1
    have hLpos : (0:ℝ) < (L:ℝ) + 1 := by positivity
    have heq : 1 / (2 * ((L:ℝ)+1)) + ((L:ℝ) * r⁻¹) *
        ((1 / (2 * ((L:ℝ)+1))) * r) = 1/2 := by field_simp; ring
    rw [heq]; norm_num
  refine ⟨fun x => θ x • g x, K, r/2, half_pos hr, hK,
    cutoff_smooth hθsmooth isOpen_ball (hg.mono (fun x hx => (hδsub hx).1)) hθsupport,
    cutoff_lipschitz hθlip hθ1 hθzero (hglip.mono (ball_subset_ball hrδ.le)) hbound, ?_, ?_⟩
  · intro x hx
    have hθx : θ x = 1 := by
      apply ψ.one_of_mem_closedBall
      change dist (r⁻¹ • x) 0 ≤ 1/2
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      apply (inv_mul_le_iff₀ hr).mpr
      have hh : ‖x‖ < r/2 := by simpa only [mem_ball, dist_zero_right] using hx
      linarith
    change θ x • g x = g x
    rw [hθx, one_smul]
  · intro x hx
    change θ x • g x = 0
    rw [hθzero x (fun h => hx (ball_subset_ball hrR.le h)), zero_smul]
end ARC
