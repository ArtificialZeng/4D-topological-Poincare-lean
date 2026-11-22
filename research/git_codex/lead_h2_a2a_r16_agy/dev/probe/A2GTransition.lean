import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth positive shrinking majorant on ℝ

Given any sequence `ε : ℕ → ℝ` of strictly positive numbers, constructs a smooth
(`ContDiff ℝ ∞`) strictly positive function `shrinkFn ε : ℝ → ℝ` satisfying:
* `0 < shrinkFn ε s` for all `s : ℝ`,
* `shrinkFn ε s ≤ ε 0` for all `s : ℝ`,
* `shrinkFn ε s ≤ ε (k + 1)` whenever `(k : ℝ) ≤ s`,
* `Filter.Tendsto (shrinkFn ε) Filter.atTop (nhds 0)`.

Because `Real.smoothTransition (n - s) = 1` for all `n ≥ s + 1`, the function is locally
a finite sum of smooth functions plus a constant, avoiding infinite-series differentiation.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace Poincare4D.A2G

/-- Monotone halving minorant of a positive sequence `ε : ℕ → ℝ`. -/
def shrinkSeq (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.rec (ε 0) (fun k prev => min (prev / 2) (ε (k + 1))) n

theorem shrinkSeq_pos {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) : ∀ n, 0 < shrinkSeq ε n
  | 0 => hε 0
  | n + 1 => lt_min (half_pos (shrinkSeq_pos hε n)) (hε (n + 1))

theorem shrinkSeq_le {ε : ℕ → ℝ} : ∀ n, shrinkSeq ε n ≤ ε n
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

theorem shrinkSeq_succ_le_half (ε : ℕ → ℝ) (n : ℕ) :
    shrinkSeq ε (n + 1) ≤ shrinkSeq ε n / 2 :=
  min_le_left _ _

theorem shrinkSeq_succ_lt {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) :
    shrinkSeq ε (n + 1) < shrinkSeq ε n := by
  have hpos := shrinkSeq_pos hε n
  linarith [shrinkSeq_succ_le_half ε n]

theorem shrinkSeq_le_pow {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∀ n, shrinkSeq ε n ≤ ε 0 / (2 : ℝ) ^ n
  | 0 => by simp [shrinkSeq]
  | n + 1 => by
      have ih := shrinkSeq_le_pow hε n
      have h1 := shrinkSeq_succ_le_half ε n
      have h2 : ε 0 / (2 : ℝ) ^ n / 2 = ε 0 / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ, div_div]
      linarith

theorem shrinkSeq_tendsto {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    Tendsto (shrinkSeq ε) atTop (nhds 0) := by
  have hupper : Tendsto (fun n : ℕ => ε 0 / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ => ε 0 * (1 / 2 : ℝ) ^ n) atTop (nhds (ε 0 * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  exact squeeze_zero (fun n => (shrinkSeq_pos hε n).le) (shrinkSeq_le_pow hε) hupper

/-- Finite smooth telescoping partial sum on `Finset.range N`. -/
def shrinkPartial (ε : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (∑ n ∈ Finset.range N,
    (shrinkSeq ε n - shrinkSeq ε (n + 1)) * Real.smoothTransition ((n : ℝ) - s)) +
  shrinkSeq ε N

theorem shrinkPartial_succ_of_le (ε : ℕ → ℝ) (N : ℕ) {s : ℝ} (hs : s ≤ (N : ℝ) - 1) :
    shrinkPartial ε (N + 1) s = shrinkPartial ε N s := by
  unfold shrinkPartial
  rw [Finset.sum_range_succ, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem shrinkPartial_eq_of_le (ε : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) {s : ℝ}
    (hs : s ≤ (N : ℝ) - 1) :
    shrinkPartial ε M s = shrinkPartial ε N s := by
  induction hNM with
  | refl => rfl
  | @step m hNm ih =>
      have hm : s ≤ (m : ℝ) - 1 := by
        have hcast : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hNm
        linarith
      rw [shrinkPartial_succ_of_le ε m hm, ih]

/-- Smooth strictly positive shrinking function associated to `ε`. -/
def shrinkFn (ε : ℕ → ℝ) (s : ℝ) : ℝ :=
  shrinkPartial ε (Nat.floor (max s 0) + 2) s

theorem shrinkFn_eq_partial (ε : ℕ → ℝ) (M : ℕ) {s : ℝ} (hs : s ≤ (M : ℝ) - 1) :
    shrinkFn ε s = shrinkPartial ε M s := by
  unfold shrinkFn
  set N := Nat.floor (max s 0) + 2
  have hN : s ≤ (N : ℝ) - 1 := by
    have hlt : max s 0 < (Nat.floor (max s 0) : ℝ) + 1 := Nat.lt_floor_add_one (max s 0)
    have hle : s ≤ max s 0 := le_max_left s 0
    have hcast : (N : ℝ) = (Nat.floor (max s 0) : ℝ) + 2 := by push_cast [N]; rfl
    linarith
  rcases le_total N M with h | h
  · exact (shrinkPartial_eq_of_le ε h hN).symm
  · exact shrinkPartial_eq_of_le ε h hs

theorem contDiff_shrinkPartial (ε : ℕ → ℝ) (N : ℕ) : ContDiff ℝ ∞ (shrinkPartial ε N) := by
  unfold shrinkPartial
  refine (ContDiff.sum fun n _ => ?_).add contDiff_const
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem contDiff_shrinkFn (ε : ℕ → ℝ) : ContDiff ℝ ∞ (shrinkFn ε) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  set M := Nat.floor (max s₀ 0) + 3
  have hs₀ : s₀ < (M : ℝ) - 1 := by
    have hlt : max s₀ 0 < (Nat.floor (max s₀ 0) : ℝ) + 1 := Nat.lt_floor_add_one (max s₀ 0)
    have hle : s₀ ≤ max s₀ 0 := le_max_left s₀ 0
    have hcast : (M : ℝ) = (Nat.floor (max s₀ 0) : ℝ) + 3 := by push_cast [M]; rfl
    linarith
  have hev : shrinkFn ε =ᶠ[nhds s₀] shrinkPartial ε M := by
    filter_upwards [Iio_mem_nhds hs₀] with s hs
    exact shrinkFn_eq_partial ε M (le_of_lt hs)
  exact (contDiff_shrinkPartial ε M).contDiffAt.congr_of_eventuallyEq hev

theorem shrinkFn_pos {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (s : ℝ) : 0 < shrinkFn ε s := by
  unfold shrinkFn shrinkPartial
  have hsum : 0 ≤ ∑ n ∈ Finset.range (Nat.floor (max s 0) + 2),
      (shrinkSeq ε n - shrinkSeq ε (n + 1)) * Real.smoothTransition ((n : ℝ) - s) := by
    refine Finset.sum_nonneg fun n _ => mul_nonneg ?_ (Real.smoothTransition.nonneg _)
    linarith [shrinkSeq_succ_lt hε n]
  linarith [shrinkSeq_pos hε (Nat.floor (max s 0) + 2)]

theorem shrinkPartial_succ_le {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (N : ℕ) (s : ℝ) :
    shrinkPartial ε (N + 1) s ≤ shrinkPartial ε N s := by
  unfold shrinkPartial
  rw [Finset.sum_range_succ]
  have hdiff : 0 ≤ shrinkSeq ε N - shrinkSeq ε (N + 1) := by linarith [shrinkSeq_succ_lt hε N]
  have hle : (shrinkSeq ε N - shrinkSeq ε (N + 1)) * Real.smoothTransition ((N : ℝ) - s) ≤
      shrinkSeq ε N - shrinkSeq ε (N + 1) :=
    mul_le_of_le_one_right hdiff (Real.smoothTransition.le_one _)
  linarith

theorem shrinkPartial_antitone {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {N M : ℕ} (hNM : N ≤ M) (s : ℝ) :
    shrinkPartial ε M s ≤ shrinkPartial ε N s := by
  induction hNM with
  | refl => exact le_rfl
  | @step m _ ih => exact (shrinkPartial_succ_le hε m s).trans ih

theorem shrinkFn_le_zero {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (s : ℝ) : shrinkFn ε s ≤ ε 0 := by
  unfold shrinkFn
  calc shrinkPartial ε (Nat.floor (max s 0) + 2) s
      ≤ shrinkPartial ε 0 s := shrinkPartial_antitone hε (Nat.zero_le _) s
    _ = ε 0 := by simp [shrinkPartial, shrinkSeq]

theorem shrinkPartial_eq_of_le_nat (ε : ℕ → ℝ) (k : ℕ) {s : ℝ} (hs : (k : ℝ) ≤ s) :
    shrinkPartial ε (k + 1) s = shrinkSeq ε (k + 1) := by
  unfold shrinkPartial
  have hzero : ∑ n ∈ Finset.range (k + 1),
      (shrinkSeq ε n - shrinkSeq ε (n + 1)) * Real.smoothTransition ((n : ℝ) - s) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hcast : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  rw [hzero, zero_add]

theorem shrinkFn_le_seq_of_nat_le {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (k : ℕ) {s : ℝ}
    (hs : (k : ℝ) ≤ s) : shrinkFn ε s ≤ shrinkSeq ε (k + 1) := by
  set M := max (k + 1) (Nat.floor (max s 0) + 2)
  have hM : s ≤ (M : ℝ) - 1 := by
    have h1 : Nat.floor (max s 0) + 2 ≤ M := le_max_right _ _
    have hlt : max s 0 < (Nat.floor (max s 0) : ℝ) + 1 := Nat.lt_floor_add_one (max s 0)
    have hle : s ≤ max s 0 := le_max_left s 0
    have hcast : ((Nat.floor (max s 0) + 2 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h1
    push_cast at hcast
    linarith
  rw [shrinkFn_eq_partial ε M hM]
  calc shrinkPartial ε M s
      ≤ shrinkPartial ε (k + 1) s := shrinkPartial_antitone hε (le_max_left _ _) s
    _ = shrinkSeq ε (k + 1) := shrinkPartial_eq_of_le_nat ε k hs

theorem shrinkFn_le_of_nat_le {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (k : ℕ) {s : ℝ}
    (hs : (k : ℝ) ≤ s) : shrinkFn ε s ≤ ε (k + 1) :=
  (shrinkFn_le_seq_of_nat_le hε k hs).trans (shrinkSeq_le (k + 1))

theorem tendsto_shrinkFn_atTop {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    Tendsto (shrinkFn ε) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hseq := Metric.tendsto_atTop.mp (shrinkSeq_tendsto hε) δ hδ
  obtain ⟨N, hN⟩ := hseq
  refine ⟨(N : ℝ), fun s hs => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (shrinkFn_pos hε s)]
  have hlt : shrinkSeq ε (N + 1) < δ := by
    have h := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_pos (shrinkSeq_pos hε (N + 1))] at h
    exact h
  exact lt_of_le_of_lt (shrinkFn_le_seq_of_nat_le hε N hs) hlt

end Poincare4D.A2G
