import ARCStart
noncomputable section
open Set Function
open scoped ContDiff
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Direct sanity instance of the frozen conclusion for a straight segment.
The explicit map has b=c=d=1 and u=v=q-p; no dimension bound is needed. -/
theorem straight_segment_instance (p q : E) (hpq : p ≠ q) {O : Set E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ O) :
    ∃ (γ : ℝ → E) (b c d : ℝ),
      0 < b ∧ b ≤ 1 ∧ 0 < c ∧ 0 < d ∧ ContDiff ℝ ∞ γ ∧
      γ 0 = p ∧ γ 1 = q ∧ InjOn γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧ γ '' Icc 0 1 ⊆ O ∧
      (∀ t ∈ Icc (0 : ℝ) b, γ t = p + (c * t) • (q - p)) ∧
      deriv γ 1 = d • (q - p) := by
  let γ : ℝ → E := fun t => p + t • (q - p)
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hd : ∀ t, HasDerivAt γ (q - p) t := by
    intro t
    convert ((hasDerivAt_id t).smul_const (q - p)).const_add p using 1 <;> simp [γ]
  refine ⟨γ, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one,
    contDiff_const.add (contDiff_id.smul contDiff_const), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [γ]
  · dsimp [γ]; simp only [one_smul]; abel
  · intro s hs t ht heq
    exact smul_left_injective ℝ hqp (add_left_cancel heq)
  · intro t ht
    rw [(hd t).deriv]
    exact hqp
  · rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  · intro t ht
    simp only [γ, one_mul]
  · rw [(hd 1).deriv, one_smul]
end ARC
