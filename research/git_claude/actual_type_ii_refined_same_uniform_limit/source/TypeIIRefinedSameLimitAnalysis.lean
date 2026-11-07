import TypeIIRefinedSameLimitTarget
import TypeIIRefinedAllDepthCore

/-!
# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: the analytic limit of the SAME refined sequence

`same_limit` takes the SAME frozen stage invariants, transitions and dyadic decay of the accepted sequence. It
returns:
- `Summable η` and the exact tails;
- ONE `exists_uniform_limit` limit, with uniform convergence and `|Θinf − Θ n| ≤ 2 η n`;
- exact fixedness off the stage-`n` interiors, via `interior_root_from` (strict nesting composed from stage `n`) and
  the per-step outside law;
- the finite gap clearance on every stage piece.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedSameLimit

open Set Metric Topology Filter
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIRefinedAllDepth (RefinedAt pieceAt parentAt)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels)

variable {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)}

/-- Strict nesting composed from stage `n`. -/
theorem interior_root_from (L : ℝ)
    (hnest : ∀ (n : ℕ) (q : RefinedAt T D w (n + 1)),
      pieceAt T D w L (n + 1) q ⊆ interior (pieceAt T D w L n (parentAt T D w n q))) (n : ℕ) :
    ∀ (m : ℕ) (q : RefinedAt T D w (n + m)),
      ∃ q₀ : RefinedAt T D w n, interior (pieceAt T D w L (n + m) q) ⊆ interior (pieceAt T D w L n q₀)
  | 0, q => ⟨q, subset_rfl⟩
  | m + 1, q => by
    obtain ⟨q₀, hq₀⟩ := interior_root_from L hnest n m (parentAt T D w (n + m) q)
    exact ⟨q₀, interior_subset.trans ((hnest (n + m) q).trans hq₀)⟩

/-- **The analytic limit of the SAME sequence.** -/
theorem same_limit (L : ℝ) (m₀ : ℕ) (Θ : ℕ → ℝ × ℝ → ℝ) (b : (n : ℕ) → RefinedAt T D w n → ℝ) (η : ℕ → ℝ)
    (hnest : ∀ (n : ℕ) (q : RefinedAt T D w (n + 1)),
      pieceAt T D w L (n + 1) q ⊆ interior (pieceAt T D w L n (parentAt T D w n q)))
    (hcont : ∀ n, Continuous (Θ n)) (hpos : ∀ n, 0 < η n)
    (hplat : ∀ n (q : RefinedAt T D w n), ∀ x ∈ pieceAt T D w L n q, Θ n x = b n q)
    (hgap : ∀ n (q : RefinedAt T D w n) (y : ℝ), |y - b n q| < 4 * η n →
      ∀ v : List Bool, v.length < m₀ + n + 4 → y ∉ closedGap v)
    (hout : ∀ n x, (∀ q : RefinedAt T D w n, x ∉ interior (pieceAt T D w L n q)) → Θ (n + 1) x = Θ n x)
    (hstep : ∀ n x, |Θ (n + 1) x - Θ n x| ≤ η n)
    (hdecay : ∀ n m, η (n + m) ≤ η n * (1 / 2 : ℝ) ^ m) :
    Summable η ∧ (∀ n : ℕ, ∑' j : ℕ, η (j + n) ≤ 2 * η n) ∧
    ∃ Θinf : ℝ × ℝ → ℝ, Continuous Θinf ∧ TendstoUniformly Θ Θinf Filter.atTop ∧
      (∀ (n : ℕ) (x : ℝ × ℝ), |Θinf x - Θ n x| ≤ 2 * η n) ∧
      (∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : RefinedAt T D w n, x ∉ interior (pieceAt T D w L n q)) → Θinf x = Θ n x) ∧
      (∀ (n : ℕ) (q : RefinedAt T D w n) (x : ℝ × ℝ), x ∈ pieceAt T D w L n q →
        ∀ u : List Bool, u.length < m₀ + n + 4 → Θinf x ∉ closedGap u) := by
  have hsum : Summable η := by
    refine Summable.of_nonneg_of_le (fun j => (hpos j).le) (fun j => ?_) (summable_geometric_two.mul_left (η 0))
    have := hdecay 0 j
    simpa using this
  have htail : ∀ n : ℕ, ∑' j : ℕ, η (j + n) ≤ 2 * η n := by
    intro n
    have hs : Summable fun j => η (j + n) := (summable_nat_add_iff n).2 hsum
    calc ∑' j : ℕ, η (j + n) ≤ ∑' j : ℕ, η n * (1 / 2) ^ j :=
          hs.tsum_le_tsum (fun j => by rw [add_comm]; exact hdecay n j) (summable_geometric_two.mul_left _)
      _ = η n * 2 := by rw [tsum_mul_left, tsum_geometric_two]
      _ = 2 * η n := by ring
  obtain ⟨Θinf, hΘc, hbound⟩ := Poincare4D.BingShrinking.Whitehead.exists_uniform_limit Θ hcont η hsum hstep
  have hbound' : ∀ (n : ℕ) (x : ℝ × ℝ), |Θinf x - Θ n x| ≤ 2 * η n := fun n x => (hbound n x).trans (htail n)
  have hunif : TendstoUniformly Θ Θinf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [(tendsto_sum_nat_add η).eventually (gt_mem_nhds hδ)] with q hq x
    rw [Real.dist_eq]
    exact (hbound q x).trans_lt hq
  refine ⟨hsum, htail, Θinf, hΘc, hunif, hbound', ?_, ?_⟩
  · intro n x hx
    have hfix : ∀ m : ℕ, Θ (n + m) x = Θ n x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih]
        exact hout (n + m) x fun q hq => by
          obtain ⟨q₀, hq₀⟩ := interior_root_from L hnest n m q
          exact hx q₀ (hq₀ hq)
    have hle : ∀ m : ℕ, |Θinf x - Θ n x| ≤ 2 * (η n * (1 / 2 : ℝ) ^ m) := by
      intro m
      have := hbound' (n + m) x
      rw [hfix m] at this
      have hd := hdecay n m
      linarith
    have hlim : Tendsto (fun m : ℕ => 2 * (η n * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (η n)).const_mul 2
      simpa using this
    have h0 : |Θinf x - Θ n x| ≤ 0 := ge_of_tendsto' hlim hle
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  · intro n q x hx u hu
    have h1 := hbound' n x
    rw [hplat n q x hx] at h1
    exact hgap n q (Θinf x) (by linarith [hpos n]) u hu

end Poincare4D.ActualTypeIIRefinedSameLimit
