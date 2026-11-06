import TypeIIRelevelLimitSequence
import WhiteheadSpanningDiskReLevel

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: budget and limit (module Analysis)

* **The budget.** Half-scale induction gives `ε (n + j) ≤ ε j (1/2)^n`. `summable_geometric_two` and
  `tsum_geometric_two` then give summability and the tails `≤ 2 ε j`.
* **The limit.** The actual `exists_uniform_limit` (`WhiteheadSpanningDiskReLevel`) gives the continuous limit and the
  tail bound. Uniform convergence follows by `Metric.tendstoUniformly_iff` and `tendsto_sum_nat_add`, as in that
  supplier's own proof.
* **Fixedness.** Outside both hatch interiors every stage equals `θ₀`, by the real descendant hatch containment and the
  off-parent transition clause. So the limit equals `θ₀` there.
* **Gaps.** On a depth-`j` piece the limit is within `2 ε j < 4 ε j` of the stage value, so the SAME `StageInv` gap
  margin applies.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric Filter Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

variable {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {e : List Bool}

/-! ### Analysis -/

theorem seq_eps_pos (s0 : State T D w e 0) (j : ℕ) : 0 < (seqState s0 j).ε := (seqState s0 j).inv.2.2.2.1

theorem seq_eps_geom (s0 : State T D w e 0) (j : ℕ) :
    ∀ n : ℕ, (seqState s0 (n + j)).ε ≤ (seqState s0 j).ε * (1 / 2) ^ n := by
  intro n
  induction n with
  | zero => rw [Nat.zero_add, pow_zero, mul_one]
  | succ n ih =>
    have h := (seq_step s0 (n + j)).2.2.1
    have e1 : n + 1 + j = n + j + 1 := by ring
    rw [e1, pow_succ]
    calc (seqState s0 (n + j + 1)).ε ≤ (seqState s0 (n + j)).ε / 2 := h
      _ ≤ (seqState s0 j).ε * (1 / 2) ^ n / 2 := by linarith
      _ = (seqState s0 j).ε * ((1 / 2) ^ n * (1 / 2)) := by ring

theorem seq_summable (s0 : State T D w e 0) : Summable fun j => (seqState s0 j).ε := by
  refine Summable.of_nonneg_of_le (fun j => (seq_eps_pos s0 j).le) (fun j => ?_)
    (summable_geometric_two.mul_left (seqState s0 0).ε)
  have := seq_eps_geom s0 0 j
  simpa using this

theorem seq_tail (s0 : State T D w e 0) (j : ℕ) :
    ∑' n : ℕ, (seqState s0 (n + j)).ε ≤ 2 * (seqState s0 j).ε := by
  have hs : Summable fun n => (seqState s0 (n + j)).ε := (summable_nat_add_iff j).2 (seq_summable s0)
  calc ∑' n : ℕ, (seqState s0 (n + j)).ε ≤ ∑' n : ℕ, (seqState s0 j).ε * (1 / 2) ^ n :=
        hs.tsum_le_tsum (seq_eps_geom s0 j) (summable_geometric_two.mul_left _)
    _ = (seqState s0 j).ε * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ = 2 * (seqState s0 j).ε := by ring


theorem seq_fixed_off_hatches (s0 : State T D w e 0) {p : ℝ × ℝ} (hH : p ∉ interior (spanHatchHigh 2))
    (hL : p ∉ interior (spanHatchLow 2)) : ∀ j, (seqState s0 j).θ p = s0.θ p := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    refine (seq_step s0 j).2.2.2.2.2.1 p fun i hi => ?_
    have hint : p ∈ interior (Poincare4D.ActualTypeIIFirstHeight.hatch i.1) := interior_mono inter_subset_left hi
    cases hb : i.1
    · rw [hb] at hint; exact hL hint
    · rw [hb] at hint; exact hH hint

/-- **The SAME original relevel sequence, its summable tail and its continuous uniform limit** (frozen
`relevelLimitTarget`). -/
theorem relevelLimit_holds : relevelLimitTarget := by
  intro T D w e θ₀ b₀ ε₀ h0
  let s0 : State T D w e 0 := ⟨θ₀, b₀, ε₀, h0⟩
  let θ : ℕ → ℝ × ℝ → ℝ := fun j => (seqState s0 j).θ
  let ε : ℕ → ℝ := fun j => (seqState s0 j).ε
  have hθc : ∀ j, Continuous (θ j) := fun j => (seqState s0 j).inv.1
  have hsum : Summable ε := seq_summable s0
  have hstep : ∀ q x, |θ (q + 1) x - θ q x| ≤ ε q := fun q x => (seq_step s0 q).2.2.2.2.2.2.2 x
  obtain ⟨θInf, hcont, hbound⟩ := exists_uniform_limit θ hθc ε hsum hstep
  have htail : ∀ j, ∑' n : ℕ, ε (n + j) ≤ 2 * ε j := seq_tail s0
  have hbound' : ∀ (j : ℕ) (p : ℝ × ℝ), |θInf p - θ j p| ≤ 2 * ε j := fun j p => (hbound j p).trans (htail j)
  have hunif : TendstoUniformly θ θInf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [(tendsto_sum_nat_add ε).eventually (gt_mem_nhds hδ)] with q hq x
    rw [Real.dist_eq]
    exact (hbound q x).trans_lt hq
  refine ⟨θ, fun j => (seqState s0 j).b, ε, seqR s0, θInf, rfl, rfl, rfl, fun j => (seqState s0 j).inv,
    fun j => (seq_step s0 j).2, hsum, htail, hcont, hunif, hbound', ?_, ?_⟩
  · intro p hH hL
    have hfix := seq_fixed_off_hatches s0 hH hL
    by_contra hne
    have hd : 0 < |θInf p - θ₀ p| := abs_pos.2 (sub_ne_zero.2 hne)
    have hε0 : 0 < ε 0 := seq_eps_pos s0 0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd (by linarith : (0 : ℝ) < 2 * ε 0))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hbound' n p
    have h2 : θ n p = θ₀ p := hfix n
    rw [h2] at h1
    have h3 : ε n ≤ ε 0 * (1 / 2) ^ n := by simpa using seq_eps_geom s0 0 n
    have h4 : 2 * ε 0 * (1 / 2) ^ n < |θInf p - θ₀ p| := by
      rw [lt_div_iff₀ (by linarith)] at hn
      linarith
    linarith
  · intro j i p hp v hv
    have hc : θ j p = (seqState s0 j).b i := (seqState s0 j).inv.2.1 i p hp
    have hpos := seq_eps_pos s0 j
    have h1 := hbound' j p
    rw [hc] at h1
    exact (seqState s0 j).inv.2.2.2.2.2 i (θInf p) (by linarith) v hv

end Poincare4D.ActualTypeIIRelevelStep
