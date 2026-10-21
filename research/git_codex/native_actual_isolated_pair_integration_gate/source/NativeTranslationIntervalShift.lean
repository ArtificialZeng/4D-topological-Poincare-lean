import NativeLoweringFlowTransport

/-! Bounded scalar interval-translation port of reference Isolate.lean:14–140.
No boundaryless manifold API or rescale construction is imported. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace DifferentialGeometry.Topology
namespace MonotoneShift

theorem exists_translationShift {c₀ c₁ lo hi d : ℝ} (hlo : c₀ < min lo (lo + d))
    (hhi : max hi (hi + d) < c₁) (hlohi : lo ≤ hi) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < deriv ρ t) ∧ StrictMono ρ ∧
      (∀ t, t ∉ Ioo c₀ c₁ → ρ t = t) ∧ MapsTo ρ (Ioo c₀ c₁) (Ioo c₀ c₁) ∧
      ∀ t ∈ Icc lo hi, ρ t = t + d := by
  set lo' := min lo (lo + d) with hlo'
  set hi' := max hi (hi + d) with hhi'
  have hlo'lo : lo' ≤ lo := min_le_left _ _
  have hlo'd : lo' ≤ lo + d := min_le_right _ _
  have hhihi' : hi ≤ hi' := le_max_left _ _
  have hdhi' : hi + d ≤ hi' := le_max_right _ _
  have hlohi' : lo' ≤ hi' := by linarith
  set δ := min (lo' - c₀) (c₁ - hi') / 3 with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    have : 0 < min (lo' - c₀) (c₁ - hi') := lt_min (by linarith) (by linarith)
    linarith
  have hδlo : 3 * δ ≤ lo' - c₀ := by
    rw [hδ]; have := min_le_left (lo' - c₀) (c₁ - hi'); linarith
  have hδhi : 3 * δ ≤ c₁ - hi' := by
    rw [hδ]; have := min_le_right (lo' - c₀) (c₁ - hi'); linarith
  set m := (lo' + hi') / 2 with hm
  set r := (hi' - lo') / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  let b : ContDiffBump m := ⟨r + δ, r + 2 * δ, by linarith, by linarith⟩
  have hb_one : ∀ t, lo' - δ ≤ t → t ≤ hi' + δ → b t = 1 := by
    intro t h1 h2
    apply b.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    constructor
    · change m - (r + δ) ≤ t
      rw [hm, hr]; linarith
    · change t ≤ m + (r + δ)
      rw [hm, hr]; linarith
  have hb_zero : ∀ t, t ∉ Ioo c₀ c₁ → b t = 0 := by
    intro t ht
    apply b.zero_of_le_dist
    change r + 2 * δ ≤ dist t m
    rw [Real.dist_eq]
    by_contra hcon
    rw [not_le, abs_lt] at hcon
    apply ht
    constructor
    · rw [hm, hr] at hcon; linarith [hcon.1]
    · rw [hm, hr] at hcon; linarith [hcon.2]
  have hb_smooth : ContDiff ℝ ∞ b := b.contDiff
  have hb_diff : ∀ t, HasDerivAt b (deriv b t) t := fun t =>
    ((hb_smooth.differentiable (by simp)) t).hasDerivAt
  obtain ⟨C, hC⟩ := (hb_smooth.continuous_deriv (by simp)).bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  obtain ⟨k, hk⟩ := exists_nat_gt (max (|d| * C) 0)
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hkC : |d| * C < k := lt_of_le_of_lt (le_max_left _ _) hk
  set s := d / k with hs
  have hks : (k : ℝ) * s = d := by rw [hs]; field_simp
  set T : ℝ → ℝ := fun t => t + s * b t with hT
  have hT_deriv : ∀ t, HasDerivAt T (1 + s * deriv b t) t := fun t =>
    (hasDerivAt_id t).add ((hb_diff t).const_mul s)
  have hT_pos : ∀ t, 0 < 1 + s * deriv b t := by
    intro t
    have h1 : |s * deriv b t| < 1 := by
      rw [abs_mul, hs, abs_div, abs_of_pos hkpos, div_mul_eq_mul_div, div_lt_one hkpos]
      calc |d| * |deriv b t| ≤ |d| * C :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC t) (abs_nonneg _)
        _ < k := hkC
    have := (abs_lt.1 h1).1
    linarith
  have hT_smooth : ContDiff ℝ ∞ T := contDiff_id.add (contDiff_const.mul hb_smooth)
  have hT_id : ∀ t, t ∉ Ioo c₀ c₁ → T t = t := by
    intro t ht
    simp [hT, hb_zero t ht]
  have hplateau : ∀ t ∈ Icc lo hi, ∀ j : ℕ, j ≤ k → lo' ≤ t + j * s ∧ t + j * s ≤ hi' := by
    intro t ht j hj
    have hθ0 : 0 ≤ (j : ℝ) / k := div_nonneg (Nat.cast_nonneg j) hkpos.le
    have hθ1 : (j : ℝ) / k ≤ 1 := by
      rw [div_le_one hkpos]; exact_mod_cast hj
    have hjs : (j : ℝ) * s = (j / k) * d := by rw [hs]; ring
    rw [hjs]
    rcases le_or_gt 0 d with hd | hd
    · constructor
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    · constructor
      · nlinarith [ht.1]
      · nlinarith [ht.2]
  have hstep : ∀ t ∈ Icc lo hi, ∀ j : ℕ, j ≤ k → T^[j] t = t + j * s := by
    intro t ht j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply', ih hj']
      have hb1 : b (t + j * s) = 1 := by
        obtain ⟨h1, h2⟩ := hplateau t ht j hj'
        exact hb_one _ (by linarith) (by linarith)
      simp only [hT, hb1, mul_one, Nat.cast_succ]
      ring
  have hderiv : ∀ t, ∃ d', 0 < d' ∧ HasDerivAt T^[k] d' t :=
    fun t => exists_pos_hasDerivAt_iterate hT_deriv hT_pos k t
  have hmono : StrictMono T^[k] := strictMono_of_deriv_pos (fun t => by
    obtain ⟨d', hd, hdiff⟩ := hderiv t
    rw [hdiff.deriv]; exact hd)
  refine ⟨T^[k], contDiff_iterate hT_smooth k, ?_, hmono, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨d', hd, hdiff⟩ := hderiv t
    rw [hdiff.deriv]; exact hd
  · intro t ht
    exact Function.iterate_fixed (hT_id t ht) k
  · intro t ht
    have h0 : T^[k] c₀ = c₀ := Function.iterate_fixed (hT_id c₀ (by simp)) k
    have h1 : T^[k] c₁ = c₁ := Function.iterate_fixed (hT_id c₁ (by simp)) k
    exact ⟨h0 ▸ hmono ht.1, h1 ▸ hmono ht.2⟩
  · intro t ht
    rw [hstep t ht k le_rfl, hks]

end MonotoneShift
end DifferentialGeometry.Topology
