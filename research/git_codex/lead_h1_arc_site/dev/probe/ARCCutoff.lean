import ARCFinal
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff NNReal
set_option linter.unusedSectionVars false
namespace ARC
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A cutoff only needs a Lipschitz and value bound for g where it is supported. -/
theorem cutoff_lipschitz {ψ : E → ℝ} {g : E → F} {S : Set E}
    {L C B : ℝ≥0} (hψ : LipschitzWith L ψ) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hsupp : ∀ x, x ∉ S → ψ x = 0) (hg : LipschitzOnWith C g S)
    (hB : ∀ x ∈ S, ‖g x‖ ≤ B) :
    LipschitzWith (C + L * B) (fun x => ψ x • g x) := by
  have hbound : ∀ x y, x ∈ S → y ∈ S →
      ‖ψ x • g x - ψ y • g y‖ ≤ (C + L * B : ℝ≥0) * ‖x-y‖ := by
    intro x y hx hy
    have heq : ψ x • g x - ψ y • g y =
        ψ x • (g x - g y) + (ψ x - ψ y) • g y := by
      rw [smul_sub, sub_smul]; abel
    rw [heq]
    calc
      _ ≤ ‖ψ x‖ * ‖g x - g y‖ + ‖ψ x - ψ y‖ * ‖g y‖ := by
        simpa only [norm_smul] using norm_add_le (ψ x • (g x-g y)) ((ψ x-ψ y) • g y)
      _ ≤ 1 * ((C : ℝ) * ‖x-y‖) + ((L : ℝ) * ‖x-y‖) * (B : ℝ) := by
        gcongr
        · exact hψ1 x
        · exact hg.norm_sub_le hx hy
        · exact hψ.norm_sub_le x y
        · exact hB y hy
      _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring
  have hout : ∀ x y, x ∉ S → y ∈ S →
      ‖ψ x • g x - ψ y • g y‖ ≤ (C + L * B : ℝ≥0) * ‖x-y‖ := by
    intro x y hx hy
    have hψxy := hψ.norm_sub_le x y
    rw [hsupp x hx, zero_sub, norm_neg] at hψxy
    rw [hsupp x hx, zero_smul, zero_sub, norm_neg, norm_smul]
    calc
      ‖ψ y‖ * ‖g y‖ ≤ ((L : ℝ) * ‖x-y‖) * (B : ℝ) := by gcongr; exact hB y hy
      _ ≤ (C + L * B : ℝ≥0) * ‖x-y‖ := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        nlinarith [C.coe_nonneg, norm_nonneg (x-y)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact hbound x y hx hy
  · simpa only [norm_sub_rev] using hout y x hy hx
  · exact hout x y hx hy
  · simp only [hsupp x hx, hsupp y hy, zero_smul, sub_self, norm_zero]
    positivity

/-- Smoothness of a cutoff product uses a neighbourhood of its closed support. -/
theorem cutoff_smooth {ψ : E → ℝ} {g : E → F} {S : Set E}
    (hψ : ContDiff ℝ ∞ ψ) (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hsupp : tsupport ψ ⊆ S) : ContDiff ℝ ∞ (fun x => ψ x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · exact hψ.contDiffAt.smul (hg.contDiffAt (hS.mem_nhds hx))
  · have hzero : (fun x => ψ x • g x) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      have hclosed : IsClosed (tsupport ψ) := isClosed_closure
      filter_upwards [hclosed.isOpen_compl.mem_nhds
        (show x ∉ tsupport ψ from fun h => hx (hsupp h))] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
end ARC
