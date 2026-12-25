import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 15–16 — Stage 3 Parabola-Lens Collar Chart, `S¹ → SO(2)` Winding, & Variable-Width Whitney Move

Provides the clean geometric & analytic primitives for the Stage 3 Whitney disc builder and
Stage 4 outer Whitney collars:

1. **Part 1 — Parabola-Lens Straightening, Smooth Inner Disc, & Variable-Width Whitney Move**:
   - `parabToHalfTransv`: polynomial straightening `(x₀, x₁, x₂, x₃) ↦ (((1 - x₁²) - x₂)/2, x₃, (x₂ - (x₁² - 1))/2, x₀)`
     mapping `parabSheetF (s, t) ↦ (1 - s², t, 0, 0)` and `parabSheetG (t, s) ↦ (0, 0, 1 - s², t)`.
   - `lensInnerMap ε`: explicit `C^∞` orientation-preserving diffeomorphism from `ClosedD2` into
     `int(W_lens)` whose outer annulus `{1 - ε² ≤ ‖u‖ ≤ 1}` lies within `15 ε` of `∂W_lens`.
   - `whitneyMovedHeightVar` & `whitneyMovedFramed4DVar`: variable-width `ε_fun(s) > 0` Whitney
     move matching `whitneyMovedHeight` locally wherever `ε_fun` is constant, with bijective
     `fderiv` everywhere and `100%` disjointness from `parabSheetF`.
2. **Part 2 — Smooth `S¹ → SO(2)` Angle Lifting & Winding Number `ℤ`**:
   - `exists_smooth_angle_lift_of_unit_loop`: explicit FTC integral lift
     `α(t) = α₀ + ∫ τ in 0..t, (c τ * s' τ - s τ * c' τ)` with exact integer winding number
     `k : ℤ` (`α(t + 2π) = α(t) + k · 2π`).
   - `exists_smooth_euc2_angle_of_zero_winding`: when `k = 0`, produces a globally `C^∞` angle
     function `θ : Euc 2 → ℝ` matching `α(arg z)` on `{‖z‖ ≥ 3/4}` and `0` near `0`.
3. **Part 3 — Compact Immersion Embedding Shrinking & `immersionOrientSign`**:
   - `exists_open_nhds_injOn_of_compact_immersion`: shrinks any `C^∞` immersion injective on a
     compact set `K` to an injective open thickening `Metric.thickening ρ K`.
   - `immersionOrientSign`: chart-invariant locally constant `±1` orientation sign of any `C^∞`
     4D immersion into `(M, orient)`.
4. **Part 4 — Smooth 4D Whitney Circle Collar Chart (`exists_whitney_circle_collar_chart_4d`)**:
   - Given two smooth framed strips `f_A, f_B : Euc4 → M` meeting transversely with opposite signs
     `+1` at `s = +1` and `-1` at `s = -1` along an embedded Whitney circle `α_A ∪ α_B ⊆ U_amb`,
     constructs a single smooth 4D embedding `Φ_col : U_col → U_amb` on an open neighborhood of
     `∂W_lens × {0} × {0}` matching `f_A(s, t, 0, 0)` on `parabSheetF` and `f_B(t, s, 0, 0)` on
     `parabSheetG` identically!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Parabola-Lens Straightening, Smooth Inner Disc, & Variable-Width Whitney Move -/

section ParabolaCollarAndVariableMove

/-- Compact boundary `∂W_lens × {0} × {0} ⊂ Euc 4` of the parabola Whitney lens. -/
def parabLensBdry4D : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧ x 3 = 0 ∧ |x 1| ≤ 1 ∧ (x 2 = x 1 ^ 2 - 1 ∨ x 2 = 1 - x 1 ^ 2)}

/-- Compact parabola Whitney lens `W_lens × {0} × {0} ⊂ Euc 4`. -/
def parabLens4D : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧ x 3 = 0 ∧ |x 1| ≤ 1 ∧ x 1 ^ 2 - 1 ≤ x 2 ∧ x 2 ≤ 1 - x 1 ^ 2}

/-- 2D parabola Whitney lens `W_lens ⊂ Euc 2`. -/
def parabLens2D : Set (Euc 2) :=
  {p : Euc 2 | |p 0| ≤ 1 ∧ p 0 ^ 2 - 1 ≤ p 1 ∧ p 1 ≤ 1 - p 0 ^ 2}

/-- 2D boundary `∂W_lens ⊂ Euc 2`. -/
def parabLensBdry2D : Set (Euc 2) :=
  {p : Euc 2 | |p 0| ≤ 1 ∧ (p 1 = p 0 ^ 2 - 1 ∨ p 1 = 1 - p 0 ^ 2)}

lemma isCompact_parabLensBdry4D : IsCompact parabLensBdry4D := by
  have hsub : parabLensBdry4D ⊆ Metric.closedBall (0 : Euc4) 2 := by
    intro x ⟨hx0, hx3, hx1, hx2⟩
    rw [mem_closedBall_zero_iff]
    have hx1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    have hx2sq : x 2 ^ 2 ≤ 1 := by
      rcases hx2 with h | h <;> rw [h] <;> nlinarith [sq_nonneg (x 1)]
    have hnsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hx0, hx3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, add_zero]
      nlinarith
    nlinarith [norm_nonneg x]
  have hcl : IsClosed parabLensBdry4D := by
    have hp : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have h1 : IsClosed {x : Euc4 | x 0 = (0 : ℝ)} := isClosed_eq (hp 0) continuous_const
    have h2 : IsClosed {x : Euc4 | x 3 = (0 : ℝ)} := isClosed_eq (hp 3) continuous_const
    have h3 : IsClosed {x : Euc4 | |x 1| ≤ (1 : ℝ)} := isClosed_le (hp 1).abs continuous_const
    have h4 : IsClosed {x : Euc4 | x 2 = x 1 ^ 2 - 1 ∨ x 2 = 1 - x 1 ^ 2} :=
      (isClosed_eq (hp 2) (((hp 1).pow 2).sub continuous_const)).union
        (isClosed_eq (hp 2) (continuous_const.sub ((hp 1).pow 2)))
    exact h1.inter (h2.inter (h3.inter h4))
  exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub

lemma isCompact_parabLens4D : IsCompact parabLens4D := by
  have hsub : parabLens4D ⊆ Metric.closedBall (0 : Euc4) 2 := by
    intro x ⟨hx0, hx3, hx1, hx2lo, hx2hi⟩
    rw [mem_closedBall_zero_iff]
    have hx1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    have hx2sq : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
    have hnsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hx0, hx3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, add_zero]
      nlinarith
    nlinarith [norm_nonneg x]
  have hcl : IsClosed parabLens4D := by
    have hp : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have h1 : IsClosed {x : Euc4 | x 0 = (0 : ℝ)} := isClosed_eq (hp 0) continuous_const
    have h2 : IsClosed {x : Euc4 | x 3 = (0 : ℝ)} := isClosed_eq (hp 3) continuous_const
    have h3 : IsClosed {x : Euc4 | |x 1| ≤ (1 : ℝ)} := isClosed_le (hp 1).abs continuous_const
    have h4 : IsClosed {x : Euc4 | x 1 ^ 2 - 1 ≤ x 2} := isClosed_le (((hp 1).pow 2).sub continuous_const) (hp 2)
    have h5 : IsClosed {x : Euc4 | x 2 ≤ 1 - x 1 ^ 2} := isClosed_le (hp 2) (continuous_const.sub ((hp 1).pow 2))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub

/-- Polynomial straightening map sending `parabSheetF (s, t) ↦ (1 - s², t, 0, 0)` and
`parabSheetG (t, s) ↦ (0, 0, 1 - s², t)`. -/
def parabToHalfTransv (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![((1 - x 1 ^ 2) - x 2) / 2, x 3, (x 2 - (x 1 ^ 2 - 1)) / 2, x 0]

lemma parabToHalfTransv_contDiff : ContDiff ℝ ∞ parabToHalfTransv := by
  have hp : ∀ k : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hpi : ContDiff ℝ ∞ (fun x : Euc4 => fun k : Fin 4 => parabToHalfTransv x k) := by
    refine contDiff_pi.mpr fun k => ?_
    fin_cases k
    · exact ((contDiff_const.sub ((hp 1).pow 2)).sub (hp 2)).div_const 2
    · exact hp 3
    · exact ((hp 2).sub (((hp 1).pow 2).sub contDiff_const)).div_const 2
    · exact hp 0
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma parabToHalfTransv_parabSheetF (s t : ℝ) :
    parabToHalfTransv (parabSheetF (WithLp.toLp 2 ![s, t])) =
      WithLp.toLp 2 ![1 - s ^ 2, t, (0 : ℝ), 0] := by
  ext i; fin_cases i
  · simp [parabToHalfTransv, parabSheetF]; ring
  · simp [parabToHalfTransv, parabSheetF]
  · simp [parabToHalfTransv, parabSheetF]
  · simp [parabToHalfTransv, parabSheetF]

lemma parabToHalfTransv_parabSheetG (t s : ℝ) :
    parabToHalfTransv (parabSheetG (WithLp.toLp 2 ![t, s])) =
      WithLp.toLp 2 ![(0 : ℝ), 0, 1 - s ^ 2, t] := by
  ext i; fin_cases i
  · simp [parabToHalfTransv, parabSheetG]
  · simp [parabToHalfTransv, parabSheetG]
  · simp [parabToHalfTransv, parabSheetG]; ring
  · simp [parabToHalfTransv, parabSheetG]

/-- Explicit `C^∞` orientation-preserving diffeomorphism from `ClosedD2` into `int(parabLens2D)`
whose outer annulus `{1 - ε² ≤ ‖u‖ ≤ 1}` lies within `15 ε` of `parabLensBdry2D`! -/
def lensInnerMap (ε : ℝ) (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![(1 - ε) * u 0,
    (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * u 1]

lemma lensInnerMap_contDiffOn {ε : ℝ} (_hε : 0 < ε) :
    ContDiffOn ℝ ∞ (lensInnerMap ε) {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2} := by
  let S : Set (Euc 2) := {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2}
  have hu0 : ContDiffOn ℝ ∞ (fun u : Euc 2 => u 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hu1 : ContDiffOn ℝ ∞ (fun u : Euc 2 => u 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hrad_pos : ∀ u ∈ S, 0 < 1 - u 0 ^ 2 + ε ^ 2 := fun u hu => by
    change u 0 ^ 2 < 1 + ε ^ 2 at hu; linarith
  have hrad : ContDiffOn ℝ ∞ (fun u : Euc 2 => 1 - u 0 ^ 2 + ε ^ 2) S :=
    (contDiffOn_const.sub (hu0.pow 2)).add contDiffOn_const
  have hsqrt : ContDiffOn ℝ ∞ (fun u : Euc 2 => Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) S :=
    hrad.sqrt fun u hu => (hrad_pos u hu).ne'
  have hnum : ContDiffOn ℝ ∞ (fun u : Euc 2 => (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2)) S :=
    contDiffOn_const.mul (contDiffOn_const.sub ((contDiffOn_const.mul hu0).pow 2))
  have hpi : ContDiffOn ℝ ∞ (fun u : Euc 2 => fun k : Fin 2 => lensInnerMap ε u k) S := by
    rw [contDiffOn_pi]; intro k; fin_cases k
    · exact contDiffOn_const.mul hu0
    · exact (hnum.div hsqrt fun u hu => (Real.sqrt_pos.mpr (hrad_pos u hu)).ne').mul hu1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma lensInnerMap_injOn {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1) :
    Set.InjOn (lensInnerMap ε) {u : Euc 2 | u 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * u 0) ^ 2 < 1} := by
  intro u hu v hv hEq
  have h0 : (1 - ε) * u 0 = (1 - ε) * v 0 := by
    have := congrArg (fun p : Euc 2 => p 0) hEq; simpa [lensInnerMap] using this
  have hu0_eq : u 0 = v 0 := mul_left_cancel₀ (by linarith : (1 - ε) ≠ 0) h0
  have h1 := congrArg (fun p : Euc 2 => p 1) hEq
  simp only [lensInnerMap, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hu0_eq] at h1
  have hc_pos : 0 < (1 - ε) * (1 - ((1 - ε) * v 0) ^ 2) / Real.sqrt (1 - v 0 ^ 2 + ε ^ 2) :=
    div_pos (mul_pos (by linarith) (by linarith [hv.2])) (Real.sqrt_pos.mpr (by linarith [hv.1]))
  have hu1_eq : u 1 = v 1 := mul_left_cancel₀ hc_pos.ne' h1
  ext i; fin_cases i <;> assumption

lemma lensInnerMap_mem_intLens {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {u : Euc 2} (hu : u ∈ Metric.closedBall (0 : Euc 2) 1) :
    let p := lensInnerMap ε u
    |p 0| < 1 ∧ p 0 ^ 2 - 1 < p 1 ∧ p 1 < 1 - p 0 ^ 2 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
    have h1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have h2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hu0_abs : |u 0| ≤ 1 := by
    have : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (u 0)]
  have hp0_abs : |(1 - ε) * u 0| < 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith
  have hs_lt1 : ((1 - ε) * u 0) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * u 0)]
  have hden_pos : 0 < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (u 1), sq_pos_of_pos hε0])
  have hu1_le : |u 1| < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) := by
    have h1 : u 1 ^ 2 < 1 - u 0 ^ 2 + ε ^ 2 := by nlinarith [sq_pos_of_pos hε0]
    have h2 : |u 1| ^ 2 < (Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg (u 1), sq_pos_of_pos hε0])]; exact h1
    nlinarith [abs_nonneg (u 1), hden_pos]
  have hfrac_lt1 : |u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) < 1 :=
    (div_lt_one hden_pos).mpr hu1_le
  have hp1_abs : |lensInnerMap ε u 1| < 1 - ((1 - ε) * u 0) ^ 2 := by
    change |(1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * u 1| < _
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε),
      abs_of_pos (by linarith : 0 < 1 - ((1 - ε) * u 0) ^ 2), abs_of_pos hden_pos]
    have hEq : (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * |u 1| =
        (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) * (|u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) := by ring
    rw [hEq]
    have hA : 0 < 1 - ((1 - ε) * u 0) ^ 2 := by linarith
    have h1me : 0 < 1 - ε := by linarith
    have hB : 0 < (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) := mul_pos h1me hA
    have h1 : (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) * (|u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) ≤
        (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) := by
      nlinarith only [hfrac_lt1, hB]
    nlinarith only [h1, hA, hε0]
  have hp0_eq : lensInnerMap ε u 0 = (1 - ε) * u 0 := rfl
  dsimp only
  rw [hp0_eq]
  exact ⟨hp0_abs, by linarith [(abs_lt.mp hp1_abs).1], by linarith [(abs_lt.mp hp1_abs).2]⟩

/-- Any point `p ∈ parabLens2D` outside `lensInnerMap ε '' Metric.ball 0 (1 - ε^2)` lies within
`15 * ε` of `parabLensBdry2D`! -/
lemma lensInnerMap_compl_close_bdry {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    {p : Euc 2} (hp : p ∈ parabLens2D)
    (hout : p ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2)) :
    ∃ q ∈ parabLensBdry2D, dist p q ≤ 15 * ε := by
  set s := p 0; set y := p 1
  have hs_abs : |s| ≤ 1 := hp.1
  have hy_lo : s ^ 2 - 1 ≤ y := hp.2.1
  have hy_hi : y ≤ 1 - s ^ 2 := hp.2.2
  by_cases hnear : 1 - 4 * ε ≤ |s|
  · -- Near one of the two corners `(±1, 0)`!
    let sgn : ℝ := if 0 ≤ s then 1 else -1
    let q : Euc 2 := WithLp.toLp 2 ![sgn, (0 : ℝ)]
    have hq_mem : q ∈ parabLensBdry2D := by
      refine ⟨?_, Or.inl ?_⟩
      · dsimp only [q, sgn]; split_ifs <;> simp
      · dsimp only [q, sgn]; split_ifs <;> norm_num
    refine ⟨q, hq_mem, ?_⟩
    have hds : |s - sgn| ≤ 4 * ε := by
      dsimp only [sgn]; split_ifs with hs0
      · rw [abs_of_nonneg hs0] at hnear
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hs_abs).2]
      · have hsneg : s < 0 := not_le.mp hs0
        rw [abs_of_neg hsneg] at hnear
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hs_abs).1]
    have hdy : |y| ≤ 8 * ε := by
      have h1 : 1 - s ^ 2 ≤ 8 * ε := by
        have hsq : (1 - 4 * ε) ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs s]; nlinarith [hnear, hε1]
        nlinarith [sq_nonneg ε]
      rw [abs_le]; constructor <;> linarith
    have hdist_sq : dist p q ^ 2 ≤ (15 * ε) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.norm_eq_abs, sq_abs]
      have h1 : (s - sgn) ^ 2 ≤ (4 * ε) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - sgn)]
      have h2 : y ^ 2 ≤ (8 * ε) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      nlinarith [sq_nonneg ε]
    nlinarith [dist_nonneg (x := p) (y := q), hε0]
  · -- Interior `s` (`|s| < 1 - 4 ε`): invert `lensInnerMap ε` explicitly!
    have hs_lt : |s| < 1 - 4 * ε := not_le.mp hnear
    let u0 : ℝ := s / (1 - ε)
    have hu0_abs : |u0| < 1 - 3 * ε := by
      dsimp only [u0]; rw [abs_div, abs_of_pos (by linarith : 0 < 1 - ε), div_lt_iff₀ (by linarith)]
      nlinarith [sq_nonneg ε]
    have h1mu0 : 3 * ε < 1 - u0 ^ 2 := by
      have hsq : u0 ^ 2 < (1 - 3 * ε) ^ 2 := by
        rw [← sq_abs u0]; nlinarith [abs_nonneg u0, hε1]
      nlinarith [sq_nonneg ε]
    have hden_pos : 0 < Real.sqrt (1 - u0 ^ 2 + ε ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ε])
    have hs_sq_lt : s ^ 2 < 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s, hε1]
    let u1 : ℝ := y * Real.sqrt (1 - u0 ^ 2 + ε ^ 2) / ((1 - ε) * (1 - s ^ 2))
    let u : Euc 2 := WithLp.toLp 2 ![u0, u1]
    have hmap : lensInnerMap ε u = p := by
      ext i; fin_cases i
      · change (1 - ε) * (s / (1 - ε)) = s
        exact mul_div_cancel₀ s (by linarith)
      · change (1 - ε) * (1 - ((1 - ε) * (s / (1 - ε))) ^ 2) / Real.sqrt (1 - u0 ^ 2 + ε ^ 2) *
          (y * Real.sqrt (1 - u0 ^ 2 + ε ^ 2) / ((1 - ε) * (1 - s ^ 2))) = y
        rw [mul_div_cancel₀ s (by linarith)]
        have hA : (1 - ε) * (1 - s ^ 2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
        have h1e : (1 - ε) ≠ 0 := by linarith
        field_simp [hden_pos.ne', hA, h1e]
    have hu_ge : 1 - ε ^ 2 ≤ ‖u‖ := by
      by_contra hlt
      exact hout ⟨u, mem_ball_zero_iff.mpr (not_le.mp hlt), hmap⟩
    have hu_sq : (1 - ε ^ 2) ^ 2 ≤ u0 ^ 2 + u1 ^ 2 := by
      have hnn : 0 ≤ 1 - ε ^ 2 := by nlinarith only [hε0, hε1]
      have h1 : (1 - ε ^ 2) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith only [hu_ge, norm_nonneg u, hnn]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [u, Real.norm_eq_abs, sq_abs] using h1
    have hu1_sq : (1 - u0 ^ 2) - 2 * ε ^ 2 ≤ u1 ^ 2 := by nlinarith only [hu_sq, sq_nonneg (ε ^ 2)]
    -- Now bound `(1 - s ^ 2) - |y|` directly!
    have hrat_sq : (1 - 2 * ε) ^ 2 * (1 - s ^ 2) ^ 2 ≤ y ^ 2 := by
      have hu1_eq : u1 ^ 2 * ((1 - ε) ^ 2 * (1 - s ^ 2) ^ 2) = y ^ 2 * (1 - u0 ^ 2 + ε ^ 2) := by
        dsimp only [u1]
        have hA : (1 - ε) * (1 - s ^ 2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
        have h1e : (1 - ε) ≠ 0 := by linarith
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith only [h1mu0, hε0, sq_nonneg ε])]
        field_simp [hA, h1e]
      have hnum_ge : (1 - 2 * ε) ^ 2 * (1 - u0 ^ 2 + ε ^ 2) ≤ ((1 - u0 ^ 2) - 2 * ε ^ 2) * (1 - ε) ^ 2 := by
        have hterm1 : 3 * ε ≤ 1 - u0 ^ 2 := h1mu0.le
        have h2e : 0 < 2 * ε - 3 * ε ^ 2 := by nlinarith only [hε0, hε1]
        have hmul : (2 * ε - 3 * ε ^ 2) * (3 * ε) ≤ (2 * ε - 3 * ε ^ 2) * (1 - u0 ^ 2) :=
          mul_le_mul_of_nonneg_left hterm1 h2e.le
        have hmul' : 6 * ε ^ 2 - 9 * ε ^ 3 ≤ (2 * ε - 3 * ε ^ 2) * (1 - u0 ^ 2) := by
          have : (2 * ε - 3 * ε ^ 2) * (3 * ε) = 6 * ε ^ 2 - 9 * ε ^ 3 := by ring
          linarith only [hmul, this]
        have hdiff : ((1 - u0 ^ 2) - 2 * ε ^ 2) * (1 - ε) ^ 2 - (1 - 2 * ε) ^ 2 * (1 - u0 ^ 2 + ε ^ 2) =
            (2 * ε - 3 * ε ^ 2) * (1 - u0 ^ 2) - 3 * ε ^ 2 + 8 * ε ^ 3 - 6 * ε ^ 4 := by ring
        have he3 : ε ^ 3 ≤ ε ^ 2 / 8 := by nlinarith only [sq_nonneg ε, hε0, hε1]
        have he4 : ε ^ 4 ≤ ε ^ 2 / 64 := by
          have : ε ^ 4 = ε * ε ^ 3 := by ring
          nlinarith only [this, he3, sq_nonneg ε, hε0, hε1]
        linarith only [hdiff, hmul', he3, he4, sq_nonneg ε]
      have hB : 0 < 1 - u0 ^ 2 + ε ^ 2 := by nlinarith only [h1mu0, hε0, sq_nonneg ε]
      have h1 : (1 - 2 * ε) ^ 2 * (1 - s ^ 2) ^ 2 * (1 - u0 ^ 2 + ε ^ 2) ≤
          y ^ 2 * (1 - u0 ^ 2 + ε ^ 2) := by
        rw [← hu1_eq]
        have hstep1 : ((1 - u0 ^ 2) - 2 * ε ^ 2) * (1 - ε) ^ 2 * (1 - s ^ 2) ^ 2 ≤
            u1 ^ 2 * ((1 - ε) ^ 2 * (1 - s ^ 2) ^ 2) := by
          have : 0 ≤ (1 - ε) ^ 2 * (1 - s ^ 2) ^ 2 := by positivity
          nlinarith only [hu1_sq, this]
        have hstep2 : (1 - 2 * ε) ^ 2 * (1 - u0 ^ 2 + ε ^ 2) * (1 - s ^ 2) ^ 2 ≤
            ((1 - u0 ^ 2) - 2 * ε ^ 2) * (1 - ε) ^ 2 * (1 - s ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hnum_ge (sq_nonneg _)
        linarith only [hstep1, hstep2]
      exact le_of_mul_le_mul_right h1 hB
    have hy_ge : (1 - 2 * ε) * (1 - s ^ 2) ≤ |y| := by
      have h1 : ((1 - 2 * ε) * (1 - s ^ 2)) ^ 2 ≤ |y| ^ 2 := by rw [sq_abs, mul_pow]; exact hrat_sq
      have hnn : 0 ≤ (1 - 2 * ε) * (1 - s ^ 2) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [h1, abs_nonneg y, hnn]
    let yq : ℝ := if 0 ≤ y then 1 - s ^ 2 else s ^ 2 - 1
    let q : Euc 2 := WithLp.toLp 2 ![s, yq]
    have hq_mem : q ∈ parabLensBdry2D := by
      refine ⟨hs_abs, ?_⟩
      dsimp only [q, yq]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    refine ⟨q, hq_mem, ?_⟩
    have hdy : |y - yq| ≤ 2 * ε := by
      dsimp only [yq]; split_ifs with hy0
      · rw [abs_of_nonneg hy0] at hy_ge
        rw [abs_le]; constructor <;> nlinarith only [hy_ge, hy_hi, sq_nonneg s, hε0]
      · have hyneg : y < 0 := not_le.mp hy0
        rw [abs_of_neg hyneg] at hy_ge
        rw [abs_le]; constructor <;> nlinarith only [hy_ge, hy_lo, sq_nonneg s, hε0]
    have hdist_eq : dist p q = |y - yq| := by
      rw [dist_eq_norm]
      have hsq : ‖p - q‖ ^ 2 = (y - yq) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [q, s, y, Real.norm_eq_abs, sq_abs]
      nlinarith only [norm_nonneg (p - q), abs_nonneg (y - yq), sq_abs (y - yq), hsq]
    rw [hdist_eq]; linarith only [hdy, hε0]

/-- Variable-width Whitney moved height `whitneyMovedHeightVar δ ε_fun t s` with smooth `ε_fun(s) > 0`.
Wherever `ε_fun` is locally constant `= ε_k`, this equals `whitneyMovedHeight δ ε_k t s` verbatim! -/
def whitneyMovedHeightVar (δ : ℝ) (ε_fun : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 - s ^ 2) - 2 * (1 + δ - s ^ 2) *
    Real.smoothTransition (1 - (t / ε_fun s) ^ 2) *
    Real.smoothTransition ((1 + δ - s ^ 2) / δ)

/-- Variable-width moved framed sheet `(t, s, v₀, v₁) ↦ (t, s, whitneyMovedHeightVar δ ε_fun t s + η v₀, η v₁)`. -/
def whitneyMovedFramed4DVar (δ : ℝ) (ε_fun : ℝ → ℝ) (η : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1, whitneyMovedHeightVar δ ε_fun (z 0) (z 1) + η * z 2, η * z 3]

/-- Core 2D surface of `whitneyMovedFramed4DVar`. -/
def whitneyMovedCoreVar (δ : ℝ) (ε_fun : ℝ → ℝ) (p : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![p 0, p 1, whitneyMovedHeightVar δ ε_fun (p 0) (p 1), (0 : ℝ)]

lemma whitneyMovedHeightVar_eq_const (δ : ℝ) (ε_fun : ℝ → ℝ) {ε_k : ℝ} (t s : ℝ)
    (hε : ε_fun s = ε_k) :
    whitneyMovedHeightVar δ ε_fun t s = whitneyMovedHeight δ ε_k t s := by
  simp [whitneyMovedHeightVar, whitneyMovedHeight, hε]

lemma whitneyMovedHeightVar_contDiff (δ : ℝ) {ε_fun : ℝ → ℝ}
    (hε_sm : ContDiff ℝ ∞ ε_fun) (hε_pos : ∀ s, 0 < ε_fun s) :
    ContDiff ℝ ∞ (fun p : Euc 2 => whitneyMovedHeightVar δ ε_fun (p 0) (p 1)) := by
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hεp : ContDiff ℝ ∞ (fun p : Euc 2 => ε_fun (p 1)) := hε_sm.comp hp1
  have hdiv : ContDiff ℝ ∞ (fun p : Euc 2 => p 0 / ε_fun (p 1)) :=
    hp0.div hεp fun p => (hε_pos (p 1)).ne'
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => Real.smoothTransition (1 - (p 0 / ε_fun (p 1)) ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (hdiv.pow 2))
  have h2 : ContDiff ℝ ∞ (fun p : Euc 2 => Real.smoothTransition ((1 + δ - p 1 ^ 2) / δ)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (hp1.pow 2)).div_const δ)
  exact (contDiff_const.sub (hp1.pow 2)).sub
    (((contDiff_const.mul (contDiff_const.sub (hp1.pow 2))).mul h1).mul h2)

lemma whitneyMovedFramed4DVar_contDiff (δ : ℝ) {ε_fun : ℝ → ℝ} (η : ℝ)
    (hε_sm : ContDiff ℝ ∞ ε_fun) (hε_pos : ∀ s, 0 < ε_fun s) :
    ContDiff ℝ ∞ (whitneyMovedFramed4DVar δ ε_fun η) := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hproj01 : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 0, z 1] : Euc 2)) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun k : Fin 2 => (![z 0, z 1] : Fin 2 → ℝ) k) := by
      refine contDiff_pi.mpr fun k => ?_; fin_cases k <;> [exact hz 0; exact hz 1]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hh : ContDiff ℝ ∞ (fun z : Euc4 => whitneyMovedHeightVar δ ε_fun (z 0) (z 1)) :=
    (whitneyMovedHeightVar_contDiff δ hε_sm hε_pos).comp hproj01
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun k : Fin 4 => whitneyMovedFramed4DVar δ ε_fun η z k) := by
    refine contDiff_pi.mpr fun k => ?_
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact hh.add (contDiff_const.mul (hz 2))
    · exact contDiff_const.mul (hz 3)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma whitneyMovedFramed4DVar_outside {δ : ℝ} (hδ : 0 < δ) {ε_fun : ℝ → ℝ}
    (hε_pos : ∀ s, 0 < ε_fun s) (η : ℝ) {z : Euc4}
    (hout : ε_fun (z 1) ≤ |z 0| ∨ 1 + δ ≤ z 1 ^ 2) :
    whitneyMovedFramed4DVar δ ε_fun η z = WithLp.toLp 2 ![z 0, z 1, 1 - z 1 ^ 2 + η * z 2, η * z 3] := by
  rw [show whitneyMovedFramed4DVar δ ε_fun η z =
      whitneyMovedFramed4D δ (ε_fun (z 1)) η z by rfl]
  exact whitneyMovedFramed4D_outside hδ (hε_pos (z 1)) hout

lemma whitneyMovedCoreVar_disjoint_parabSheetF {δ : ℝ} (hδ : 0 < δ) {ε_fun : ℝ → ℝ}
    (hε_pos : ∀ s, 0 < ε_fun s) (p q : Euc 2) :
    whitneyMovedCoreVar δ ε_fun p ≠ parabSheetF q := by
  intro hEq
  exact Set.disjoint_left.mp (whitneyMovedCore_disjoint_parabSheetF hδ (hε_pos (p 1)))
    ⟨p, rfl⟩ ⟨q, hEq.symm⟩

lemma whitneyMovedFramed4DVar_bijective_fderiv (δ : ℝ) {ε_fun : ℝ → ℝ} {η : ℝ}
    (hε_sm : ContDiff ℝ ∞ ε_fun) (hε_pos : ∀ s, 0 < ε_fun s) (hη : η ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z) := by
  have hdiff : DifferentiableAt ℝ (whitneyMovedFramed4DVar δ ε_fun η) z :=
    (whitneyMovedFramed4DVar_contDiff δ η hε_sm hε_pos).differentiable (by simp) z
  have hcol : ∀ (k : Fin 4) (v : Euc4),
      (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z v) k =
        fderiv ℝ (fun w => whitneyMovedFramed4DVar δ ε_fun η w k) z v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
  have h0 : ∀ v : Euc4, (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z v) 0 = v 0 := fun v => by
    rw [hcol 0 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have h1 : ∀ v : Euc4, (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z v) 1 = v 1 := fun v => by
    rw [hcol 1 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  have h3 : ∀ v : Euc4, (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z v) 3 = η * v 3 := fun v => by
    rw [hcol 3 v]
    change fderiv ℝ (fun w : Euc4 => η * w 3) z v = η * v 3
    have hd : HasFDerivAt (fun w : Euc4 => η * w 3) (η • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.const_mul η
    rw [hd.fderiv]; rfl
  have hinj : Function.Injective (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : v 0 = 0 := by have := congrArg (fun w : Euc4 => w 0) hv; simpa [h0 v] using this
    have hv1 : v 1 = 0 := by have := congrArg (fun w : Euc4 => w 1) hv; simpa [h1 v] using this
    have hv3 : v 3 = 0 := by
      have := congrArg (fun w : Euc4 => w 3) hv; rw [h3 v] at this
      exact (mul_eq_zero.mp this).resolve_left hη
    have h2 : (fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z v) 2 = η * v 2 := by
      have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hz0 : z + (0 : ℝ) • v = z := by simp
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt)
      rw [← hz0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [hz0] at hcomp
      have hcomp' : HasDerivAt (fun t : ℝ => whitneyMovedFramed4DVar δ ε_fun η (z + t • v) 2)
          ((fderiv ℝ (whitneyMovedFramed4DVar δ ε_fun η) z v) 2) 0 :=
        hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hEq : (fun t : ℝ => whitneyMovedFramed4DVar δ ε_fun η (z + t • v) 2) =
          fun t => whitneyMovedHeightVar δ ε_fun (z 0) (z 1) + η * (z 2 + t * v 2) := by
        funext t
        have ha : (z + t • v) 0 = z 0 := by simp [hv0]
        have hb : (z + t • v) 1 = z 1 := by simp [hv1]
        change whitneyMovedHeightVar δ ε_fun ((z + t • v) 0) ((z + t • v) 1) + η * (z + t • v) 2 = _
        rw [ha, hb]; simp
      have hlin : HasDerivAt (fun t : ℝ => whitneyMovedHeightVar δ ε_fun (z 0) (z 1) + η * (z 2 + t * v 2))
          (η * v 2) 0 := by
        have h' := (hasDerivAt_const (0 : ℝ) (whitneyMovedHeightVar δ ε_fun (z 0) (z 1))).fun_add
          (((hasDerivAt_const (0 : ℝ) (z 2)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v 2))).const_mul η)
        simpa using h'
      rw [hEq] at hcomp'
      exact hcomp'.unique hlin
    have hv2 : v 2 = 0 := by
      have := congrArg (fun w : Euc4 => w 2) hv; rw [h2] at this
      exact (mul_eq_zero.mp this).resolve_left hη
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end ParabolaCollarAndVariableMove

/-! ## Part 2 — Smooth `S¹ → SO(2)` Angle Lifting & Integer Winding Number `ℤ` -/

section SmoothAngleLiftAndWinding

private lemma real_cos_eq_one_exists_int {x : ℝ} (hx : Real.cos x = 1) :
    ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  have hsin : Real.sin x = 0 := by nlinarith [Real.cos_sq_add_sin_sq x, sq_nonneg (Real.sin x)]
  have hexp : Complex.exp ((x : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hx, hsin]; simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨k, ?_⟩
  have h1 : (x : ℂ) * Complex.I = Complex.ofReal ((k : ℝ) * (2 * Real.pi)) * Complex.I := by
    push_cast; simpa [mul_assoc] using hk
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h1)

/-- **Exact Smooth Angle Lift & Integer Winding Number `k : ℤ` (`exists_smooth_angle_lift_of_unit_loop`)**:
Given any `C^∞` `2π`-periodic unit-vector loop `(c, s) : ℝ → ℝ × ℝ` (`c t ^ 2 + s t ^ 2 = 1`),
constructs its exact `C^∞` angle lift `α : ℝ → ℝ` via
`α t = α₀ + ∫ τ in 0..t, (c τ * deriv s τ - s τ * deriv c τ)` and integer winding number `k : ℤ`
with `cos (α t) = c t`, `sin (α t) = s t`, and `α (t + 2π) = α t + k * (2π)` everywhere! -/
theorem exists_smooth_angle_lift_of_unit_loop
    {c s : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s)
    (hunit : ∀ t, c t ^ 2 + s t ^ 2 = 1)
    (hc_per : ∀ t, c (t + 2 * Real.pi) = c t)
    (hs_per : ∀ t, s (t + 2 * Real.pi) = s t) :
    ∃ (α : ℝ → ℝ) (k : ℤ),
      ContDiff ℝ ∞ α ∧
      (∀ t, Real.cos (α t) = c t ∧ Real.sin (α t) = s t) ∧
      (∀ t, deriv α t = c t * deriv s t - s t * deriv c t) ∧
      (∀ t, α (t + 2 * Real.pi) = α t + (k : ℝ) * (2 * Real.pi)) := by
  have hc_d : ContDiff ℝ ∞ (deriv c) :=
    contDiffOn_univ.mp (hc.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hs_d : ContDiff ℝ ∞ (deriv s) :=
    contDiffOn_univ.mp (hs.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  let dAng : ℝ → ℝ := fun t => c t * deriv s t - s t * deriv c t
  have hdAng_sm : ContDiff ℝ ∞ dAng := (hc.mul hs_d).sub (hs.mul hc_d)
  -- Initial angle `α₀` with `(cos α₀, sin α₀) = (c 0, s 0)`
  have hc0_le : |c 0| ≤ 1 := by
    have : c 0 ^ 2 ≤ 1 := by nlinarith [hunit 0, sq_nonneg (s 0)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (c 0)]
  let α₀ : ℝ := if 0 ≤ s 0 then Real.arccos (c 0) else -Real.arccos (c 0)
  have hcos0 : Real.cos α₀ = c 0 := by
    dsimp only [α₀]; split_ifs
    · exact Real.cos_arccos (abs_le.mp hc0_le).1 (abs_le.mp hc0_le).2
    · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hc0_le).1 (abs_le.mp hc0_le).2
  have hsin0 : Real.sin α₀ = s 0 := by
    have hsq : Real.sqrt (1 - c 0 ^ 2) = |s 0| := by
      have : 1 - c 0 ^ 2 = s 0 ^ 2 := by linarith [hunit 0]
      rw [this, Real.sqrt_sq_eq_abs]
    dsimp only [α₀]; split_ifs with hs0
    · rw [Real.sin_arccos, hsq, abs_of_nonneg hs0]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (not_le.mp hs0), neg_neg]
  let α : ℝ → ℝ := fun t => α₀ + ∫ τ in (0 : ℝ)..t, dAng τ
  have hα_hd : ∀ t, HasDerivAt α (dAng t) t := fun t => by
    have hcont : Continuous dAng := hdAng_sm.continuous
    have hint : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, dAng τ) (dAng t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have h1 := (hasDerivAt_const t α₀).fun_add hint
    rw [zero_add] at h1
    exact h1
  have hα_sm : ContDiff ℝ ∞ α := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hα_hd t).continuousAt
    | succ m =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hα_hd t).differentiableAt, by simp, ?_⟩
      have hEq : deriv α = dAng := funext fun t => (hα_hd t).deriv
      rw [hEq]; exact hdAng_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  -- Orthogonal velocity identity `c t * deriv c t + s t * deriv s t = 0`
  have horth : ∀ t, c t * deriv c t + s t * deriv s t = 0 := fun t => by
    have hdc := (hc.differentiable (by simp) t).hasDerivAt
    have hds := (hs.differentiable (by simp) t).hasDerivAt
    have hsum : HasDerivAt (fun τ => c τ ^ 2 + s τ ^ 2) (2 * c t * deriv c t + 2 * s t * deriv s t) t := by
      have h1 := (hdc.pow 2).fun_add (hds.pow 2)
      convert h1 using 1; ring
    have h0 : HasDerivAt (fun τ => c τ ^ 2 + s τ ^ 2) 0 t := by
      convert hasDerivAt_const t (1 : ℝ) using 1; funext τ; exact hunit τ
    linarith [hsum.unique h0]
  -- Prove `Φ(t) := c t * cos (α t) + s t * sin (α t) = 1` for all `t`!
  let Φ : ℝ → ℝ := fun t => c t * Real.cos (α t) + s t * Real.sin (α t)
  have hΦ_deriv : ∀ t, deriv Φ t = 0 := fun t => by
    have hdc := (hc.differentiable (by simp) t).hasDerivAt
    have hds := (hs.differentiable (by simp) t).hasDerivAt
    have hda := hα_hd t
    have h1 := hdc.fun_mul ((Real.hasDerivAt_cos (α t)).comp t hda)
    have h2 := hds.fun_mul ((Real.hasDerivAt_sin (α t)).comp t hda)
    have hΦ := h1.fun_add h2
    change deriv (fun i => c i * (Real.cos ∘ α) i + s i * (Real.sin ∘ α) i) t = 0
    rw [hΦ.deriv]
    simp only [Function.comp_apply]
    have hu := hunit t
    have ho := horth t
    dsimp only [dAng]
    linear_combination (Real.cos (α t) * deriv c t + Real.sin (α t) * deriv s t) * (-hu) +
      (c t * Real.cos (α t) + s t * Real.sin (α t)) * ho
  have hΦ_eq1 : ∀ t, Φ t = 1 := fun t => by
    have hconst := is_const_of_deriv_eq_zero
      (fun τ => (((hc.differentiable (by simp) τ).mul
          (Real.differentiable_cos.differentiableAt.comp τ (hα_hd τ).differentiableAt)).add
        ((hs.differentiable (by simp) τ).mul
          (Real.differentiable_sin.differentiableAt.comp τ (hα_hd τ).differentiableAt))))
      hΦ_deriv t 0
    have h0 : Φ 0 = 1 := by
      dsimp only [Φ, α]
      rw [intervalIntegral.integral_same, add_zero, hcos0, hsin0]
      linarith [hunit 0]
    exact hconst.trans h0
  have htrig : ∀ t, Real.cos (α t) = c t ∧ Real.sin (α t) = s t := fun t => by
    have hsq : (c t - Real.cos (α t)) ^ 2 + (s t - Real.sin (α t)) ^ 2 = 0 := by
      have h1 := hunit t
      have h2 := Real.cos_sq_add_sin_sq (α t)
      have h3 := hΦ_eq1 t
      dsimp only [Φ] at h3
      nlinarith
    have hcs : c t - Real.cos (α t) = 0 := by
      nlinarith [sq_nonneg (c t - Real.cos (α t)), sq_nonneg (s t - Real.sin (α t))]
    have hss : s t - Real.sin (α t) = 0 := by
      nlinarith [sq_nonneg (c t - Real.cos (α t)), sq_nonneg (s t - Real.sin (α t))]
    exact ⟨by linarith, by linarith⟩
  -- Periodicity of `α(t + 2π) - α(t)` and integer winding number `k : ℤ`!
  have hdAng_per : ∀ t, dAng (t + 2 * Real.pi) = dAng t := fun t => by
    have hdc_per : deriv c (t + 2 * Real.pi) = deriv c t := by
      have hshift : HasDerivAt (fun τ => c (τ + 2 * Real.pi)) (deriv c (t + 2 * Real.pi)) t := by
        have h1 := (hc.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp t
          ((hasDerivAt_id t).add_const (2 * Real.pi))
        rw [mul_one] at h1
        exact h1
      have hEq : (fun τ => c (τ + 2 * Real.pi)) = c := funext hc_per
      rw [hEq] at hshift
      exact hshift.unique (hc.differentiable (by simp) t).hasDerivAt
    have hds_per : deriv s (t + 2 * Real.pi) = deriv s t := by
      have hshift : HasDerivAt (fun τ => s (τ + 2 * Real.pi)) (deriv s (t + 2 * Real.pi)) t := by
        have h1 := (hs.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp t
          ((hasDerivAt_id t).add_const (2 * Real.pi))
        rw [mul_one] at h1
        exact h1
      have hEq : (fun τ => s (τ + 2 * Real.pi)) = s := funext hs_per
      rw [hEq] at hshift
      exact hshift.unique (hs.differentiable (by simp) t).hasDerivAt
    simp [dAng, hc_per t, hs_per t, hdc_per, hds_per]
  have hdiff_const : ∀ t, α (t + 2 * Real.pi) - α t = α (2 * Real.pi) - α 0 := fun t => by
    let ψ : ℝ → ℝ := fun τ => α (τ + 2 * Real.pi) - α τ
    have hψ_hd : ∀ τ, HasDerivAt ψ 0 τ := fun τ => by
      have h1 : HasDerivAt (fun u => α (u + 2 * Real.pi)) (dAng (τ + 2 * Real.pi)) τ := by
        have h := (hα_hd (τ + 2 * Real.pi)).comp τ ((hasDerivAt_id τ).add_const (2 * Real.pi))
        rw [mul_one] at h
        exact h
      have h2 := h1.fun_sub (hα_hd τ)
      rw [hdAng_per τ, sub_self] at h2; exact h2
    have := is_const_of_deriv_eq_zero (fun τ => (hψ_hd τ).differentiableAt)
      (fun τ => (hψ_hd τ).deriv) t 0
    simpa [ψ] using this
  have hcos_diff : Real.cos (α (2 * Real.pi) - α 0) = 1 := by
    rw [Real.cos_sub, (htrig (2 * Real.pi)).1, (htrig 0).1, (htrig (2 * Real.pi)).2, (htrig 0).2]
    have hc2 : c (2 * Real.pi) = c 0 := by simpa using hc_per 0
    have hs2 : s (2 * Real.pi) = s 0 := by simpa using hs_per 0
    rw [hc2, hs2]; linarith [hunit 0]
  obtain ⟨k, hk⟩ := real_cos_eq_one_exists_int hcos_diff
  refine ⟨α, k, hα_sm, htrig, fun t => (hα_hd t).deriv, fun t => ?_⟩
  linarith [hdiff_const t, hk]

/-- When a smooth `2π`-periodic angle function `α : ℝ → ℝ` has winding number `0`
(`∀ t, α (t + 2π) = α t`), produces a globally `C^∞` function `θ : Euc 2 → ℝ` equal to `0` near `0`
and equal to `α t` at every `r • (cos t, sin t)` with `r ≥ 3/4`! -/
theorem exists_smooth_euc2_angle_of_zero_winding
    {α : ℝ → ℝ} (hα_sm : ContDiff ℝ ∞ α) (hα_per : ∀ t, α (t + 2 * Real.pi) = α t) :
    ∃ θ : Euc 2 → ℝ,
      ContDiff ℝ ∞ θ ∧
      (∀ z : Euc 2, ‖z‖ ≤ 1 / 4 → θ z = 0) ∧
      (∀ (r t : ℝ), (3 / 4 : ℝ) ≤ r →
        θ (WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]) = α t) := by
  -- Use `Complex.arg`? Even better: ZERO `Complex.arg` branch-cut pain!
  -- On `Euc 2 \ {0}`, define `θ_ang z := α (arg z)` locally via `arctan (y / x)` on the 4 overlapping
  -- open half-planes `{x > 0}`, `{x < 0}`, `{y > 0}`, `{y < 0}` — wait: `Complex.arg` is ALREADY
  -- `Real.arctan (z.im / z.re)` on `{x > 0}` and `α` is `2π`-periodic!
  -- Let's define `θ_ang (z : Euc 2) := α (Complex.arg ⟨z 0, z 1⟩)` and prove `ContDiffAt` at every `z ≠ 0`
  -- by checking the 4 open half-planes `z 0 > 0`, `z 0 < 0`, `z 1 > 0`, `z 1 < 0`!
  let ang : Euc 2 → ℝ := fun z => Complex.arg (⟨z 0, z 1⟩ : ℂ)
  have hshift_int : ∀ (k : ℤ) (u : ℝ), α (u + (k : ℝ) * (2 * Real.pi)) = α u := fun k => by
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ m ih =>
      intro u
      have : u + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (u + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hα_per]; exact ih u
    | pred m ih =>
      intro u
      have h1 : (u + (((-(m : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          u + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← hα_per, h1]; exact ih u
  have hang_val : ∀ (r t : ℝ), 0 < r →
      α (ang (WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t])) = α t := by
    intro r t hr
    have hEq : (⟨r * Real.cos t, r * Real.sin t⟩ : ℂ) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have harg : ang (WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]) =
        Complex.arg ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      change Complex.arg (⟨r * Real.cos t, r * Real.sin t⟩ : ℂ) = _; rw [hEq]
    rw [harg, Complex.arg_real_mul _ hr]
    have hne : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hcos : Real.cos (Complex.arg (Complex.exp ((t : ℂ) * Complex.I))) = Real.cos t := by
      have h1 := Complex.cos_arg hne
      rw [hnorm, div_one] at h1
      simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h1
    have hsin : Real.sin (Complex.arg (Complex.exp ((t : ℂ) * Complex.I))) = Real.sin t := by
      have h1 := Complex.sin_arg (Complex.exp ((t : ℂ) * Complex.I))
      rw [hnorm, div_one] at h1
      simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h1
    have hcdiff : Real.cos (Complex.arg (Complex.exp ((t : ℂ) * Complex.I)) - t) = 1 := by
      rw [Real.cos_sub, hcos, hsin]; nlinarith [Real.cos_sq_add_sin_sq t]
    obtain ⟨k, hk⟩ := real_cos_eq_one_exists_int hcdiff
    have harg_eq : Complex.arg (Complex.exp ((t : ℂ) * Complex.I)) = t + (k : ℝ) * (2 * Real.pi) := by
      linarith
    rw [harg_eq]; exact hshift_int k t
  have hang_eq_of_trig : ∀ (z : Euc 2) (φ : ℝ), 0 < ‖z‖ →
      z 0 = ‖z‖ * Real.cos φ → z 1 = ‖z‖ * Real.sin φ → α (ang z) = α φ := by
    intro z φ hzn h0 h1
    have hzeq : z = WithLp.toLp 2 ![‖z‖ * Real.cos φ, ‖z‖ * Real.sin φ] := by
      ext i; fin_cases i <;> [exact h0; exact h1]
    rw [hzeq]; exact hang_val ‖z‖ φ hzn
  have hα_ang_sm : ContDiffOn ℝ ∞ (fun z : Euc 2 => α (ang z)) {z : Euc 2 | z ≠ 0} := by
    intro z₀ hz₀
    have hz₀_nz : z₀ 0 ≠ 0 ∨ z₀ 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hz₀ (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    have hp0 : ContDiff ℝ ∞ (fun z : Euc 2 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun z : Euc 2 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hatan_sm : ContDiff ℝ ∞ Real.arctan := Real.contDiff_arctan
    have hcase_pos_x : 0 < z₀ 0 → ContDiffWithinAt ℝ ∞ (fun z => α (ang z)) {z | z ≠ 0} z₀ := fun hx => by
      have hopen : IsOpen {z : Euc 2 | (0 : ℝ) < z 0} := isOpen_lt continuous_const hp0.continuous
      let g : Euc 2 → ℝ := fun z => α (Real.arctan (z 1 / z 0))
      have hg_sm : ContDiffAt ℝ ∞ g z₀ :=
        hα_sm.contDiffAt.comp z₀ (hatan_sm.contDiffAt.comp z₀
          ((hp1.contDiffAt).div (hp0.contDiffAt) hx.ne'))
      have hev : (fun z => α (ang z)) =ᶠ[𝓝 z₀] g :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
          have hz_ne : z 0 ≠ 0 := ne_of_gt hz
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hz; simp at hz
          have hrad_pos : 0 < 1 + (z 1 / z 0) ^ 2 := by positivity
          have hsq_pos : 0 < Real.sqrt (1 + (z 1 / z 0) ^ 2) := Real.sqrt_pos.mpr hrad_pos
          have hnorm_eq : ‖z‖ = z 0 * Real.sqrt (1 + (z 1 / z 0) ^ 2) := by
            have hsq : ‖z‖ ^ 2 = (z 0 * Real.sqrt (1 + (z 1 / z 0) ^ 2)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hrad_pos.le]
              simp only [Real.norm_eq_abs, sq_abs]; field_simp [hz_ne]
            nlinarith only [hsq, norm_nonneg z, mul_pos hz hsq_pos]
          refine hang_eq_of_trig z (Real.arctan (z 1 / z 0)) hz_pos ?_ ?_
          · rw [Real.cos_arctan, hnorm_eq]; field_simp [hsq_pos.ne']
          · rw [Real.sin_arctan, hnorm_eq]; field_simp [hz_ne, hsq_pos.ne']
      exact (hg_sm.congr_of_eventuallyEq hev).contDiffWithinAt
    have hcase_neg_x : z₀ 0 < 0 → ContDiffWithinAt ℝ ∞ (fun z => α (ang z)) {z | z ≠ 0} z₀ := fun hx => by
      have hopen : IsOpen {z : Euc 2 | z 0 < (0 : ℝ)} := isOpen_lt hp0.continuous continuous_const
      let g : Euc 2 → ℝ := fun z => α (Real.arctan (z 1 / z 0) + Real.pi)
      have hg_sm : ContDiffAt ℝ ∞ g z₀ :=
        hα_sm.contDiffAt.comp z₀ ((hatan_sm.contDiffAt.comp z₀
          ((hp1.contDiffAt).div (hp0.contDiffAt) hx.ne)).add contDiffAt_const)
      have hev : (fun z => α (ang z)) =ᶠ[𝓝 z₀] g :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
          have hz_ne : z 0 ≠ 0 := ne_of_lt hz
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hz; simp at hz
          have hrad_pos : 0 < 1 + (z 1 / z 0) ^ 2 := by positivity
          have hsq_pos : 0 < Real.sqrt (1 + (z 1 / z 0) ^ 2) := Real.sqrt_pos.mpr hrad_pos
          have hnorm_eq : ‖z‖ = (-z 0) * Real.sqrt (1 + (z 1 / z 0) ^ 2) := by
            have hsq : ‖z‖ ^ 2 = ((-z 0) * Real.sqrt (1 + (z 1 / z 0) ^ 2)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hrad_pos.le]
              simp only [Real.norm_eq_abs, sq_abs]; field_simp [hz_ne]
            nlinarith only [hsq, norm_nonneg z, mul_pos (neg_pos.mpr hz) hsq_pos]
          refine hang_eq_of_trig z (Real.arctan (z 1 / z 0) + Real.pi) hz_pos ?_ ?_
          · rw [Real.cos_add_pi, Real.cos_arctan, hnorm_eq]; field_simp [hsq_pos.ne']
          · rw [Real.sin_add_pi, Real.sin_arctan, hnorm_eq]; field_simp [hz_ne, hsq_pos.ne']
      exact (hg_sm.congr_of_eventuallyEq hev).contDiffWithinAt
    have hcase_pos_y : 0 < z₀ 1 → ContDiffWithinAt ℝ ∞ (fun z => α (ang z)) {z | z ≠ 0} z₀ := fun hy => by
      have hopen : IsOpen {z : Euc 2 | (0 : ℝ) < z 1} := isOpen_lt continuous_const hp1.continuous
      let g : Euc 2 → ℝ := fun z => α (Real.pi / 2 - Real.arctan (z 0 / z 1))
      have hg_sm : ContDiffAt ℝ ∞ g z₀ :=
        hα_sm.contDiffAt.comp z₀ (contDiffAt_const.sub (hatan_sm.contDiffAt.comp z₀
          ((hp0.contDiffAt).div (hp1.contDiffAt) hy.ne')))
      have hev : (fun z => α (ang z)) =ᶠ[𝓝 z₀] g :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => by
          have hz_ne : z 1 ≠ 0 := ne_of_gt hz
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hz; simp at hz
          have hrad_pos : 0 < 1 + (z 0 / z 1) ^ 2 := by positivity
          have hsq_pos : 0 < Real.sqrt (1 + (z 0 / z 1) ^ 2) := Real.sqrt_pos.mpr hrad_pos
          have hnorm_eq : ‖z‖ = z 1 * Real.sqrt (1 + (z 0 / z 1) ^ 2) := by
            have hsq : ‖z‖ ^ 2 = (z 1 * Real.sqrt (1 + (z 0 / z 1) ^ 2)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hrad_pos.le]
              simp only [Real.norm_eq_abs, sq_abs]; field_simp [hz_ne]; ring
            nlinarith only [hsq, norm_nonneg z, mul_pos hz hsq_pos]
          refine hang_eq_of_trig z (Real.pi / 2 - Real.arctan (z 0 / z 1)) hz_pos ?_ ?_
          · rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hnorm_eq]; field_simp [hz_ne, hsq_pos.ne']
          · rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hnorm_eq]; field_simp [hsq_pos.ne']
      exact (hg_sm.congr_of_eventuallyEq hev).contDiffWithinAt
    have hcase_neg_y : z₀ 1 < 0 → ContDiffWithinAt ℝ ∞ (fun z => α (ang z)) {z | z ≠ 0} z₀ := fun hy => by
      have hopen : IsOpen {z : Euc 2 | z 1 < (0 : ℝ)} := isOpen_lt hp1.continuous continuous_const
      let g : Euc 2 → ℝ := fun z => α (-(Real.arctan (z 0 / z 1) + Real.pi / 2))
      have hg_sm : ContDiffAt ℝ ∞ g z₀ :=
        hα_sm.contDiffAt.comp z₀ (((hatan_sm.contDiffAt.comp z₀
          ((hp0.contDiffAt).div (hp1.contDiffAt) hy.ne)).add contDiffAt_const).neg)
      have hev : (fun z => α (ang z)) =ᶠ[𝓝 z₀] g :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => by
          have hz_ne : z 1 ≠ 0 := ne_of_lt hz
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hz; simp at hz
          have hrad_pos : 0 < 1 + (z 0 / z 1) ^ 2 := by positivity
          have hsq_pos : 0 < Real.sqrt (1 + (z 0 / z 1) ^ 2) := Real.sqrt_pos.mpr hrad_pos
          have hnorm_eq : ‖z‖ = (-z 1) * Real.sqrt (1 + (z 0 / z 1) ^ 2) := by
            have hsq : ‖z‖ ^ 2 = ((-z 1) * Real.sqrt (1 + (z 0 / z 1) ^ 2)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hrad_pos.le]
              simp only [Real.norm_eq_abs, sq_abs]; field_simp [hz_ne]; ring
            nlinarith only [hsq, norm_nonneg z, mul_pos (neg_pos.mpr hz) hsq_pos]
          refine hang_eq_of_trig z (-(Real.arctan (z 0 / z 1) + Real.pi / 2)) hz_pos ?_ ?_
          · rw [Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_arctan, hnorm_eq]
            field_simp [hz_ne, hsq_pos.ne']
          · rw [Real.sin_neg, Real.sin_add_pi_div_two, Real.cos_arctan, hnorm_eq]
            field_simp [hsq_pos.ne']
      exact (hg_sm.congr_of_eventuallyEq hev).contDiffWithinAt
    rcases hz₀_nz with hx | hy
    · rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact hcase_neg_x hlt
      · exact hcase_pos_x hgt
    · rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact hcase_neg_y hlt
      · exact hcase_pos_y hgt
  -- Multiply by radial smoothTransition cutoff `= 0` on `‖z‖ ≤ 1/4` and `= 1` on `‖z‖ ≥ 3/4`!
  let cut : Euc 2 → ℝ := fun z => Real.smoothTransition ((‖z‖ ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  have hcut_sm : ContDiff ℝ ∞ cut := by
    have hnsq : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    exact Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)
  let θ : Euc 2 → ℝ := fun z => cut z * α (ang z)
  have hθ_sm : ContDiff ℝ ∞ θ := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖z‖ < 1 / 4
    · have hev : θ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)) fun w hw => by
          have hw1 : ‖w‖ < 1 / 4 := mem_ball_zero_iff.mp hw
          have hle : (‖w‖ ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) (by norm_num)
          dsimp only [θ, cut]; rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : z ≠ 0 := fun h0 => hlt (by simp [h0])
      exact hcut_sm.contDiffAt.mul (hα_ang_sm.contDiffAt (isOpen_ne.mem_nhds hne))
  refine ⟨θ, hθ_sm, ?_, ?_⟩
  · intro z hz
    have hle : (‖z‖ ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by norm_num)
    dsimp only [θ, cut]; rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
  · intro r t hr
    let z : Euc 2 := WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]
    have hnz : ‖z‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have := Real.cos_sq_add_sin_sq t; nlinarith [sq_nonneg r]
    have hge : 1 ≤ (‖z‖ ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) := by
      rw [hnz, one_le_div (by norm_num)]; nlinarith
    change cut z * α (ang z) = α t
    rw [show cut z = 1 from Real.smoothTransition.one_of_one_le hge, one_mul]
    exact hang_val r t (by linarith)

end SmoothAngleLiftAndWinding

/-! ## Part 3 — Compact Immersion Embedding Shrinking & `immersionOrientSign` -/

section ImmersionShrinkingAndOrientation

private lemma contDiffAt_chart_comp_of_contMDiffAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {k : ℕ} {f : Euc k → M} {z : Euc k}
    (hf : ContMDiffAt (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc4)) ∞ f z) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (f z) ∘ f) z := by
  have h := (contMDiffAt_iff.mp hf).2
  simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    contDiffWithinAt_univ] using h

private def cleOfBijective4D (L : Euc4 →L[ℝ] Euc4) (h : Function.Bijective L) : Euc4 ≃L[ℝ] Euc4 :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)

private lemma det_ne_zero_of_bijective4D {L : Euc4 →L[ℝ] Euc4} (h : Function.Bijective L) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let e : Euc4 ≃L[ℝ] Euc4 := cleOfBijective4D L h
  have hcomp : e.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro v; exact e.symm_apply_apply v
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

private lemma bijective_of_det_ne_zero4D {L : Euc4 →L[ℝ] Euc4}
    (h : LinearMap.det L.toLinearMap ≠ 0) : Function.Bijective L := by
  have hu : IsUnit (L.toLinearMap : Module.End ℝ Euc4) :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
  have hmul : invL.comp L.toLinearMap = LinearMap.id := hu.unit.inv_mul
  have hinj : Function.Injective L := fun a b hab => by
    have h1 := congrArg invL hab
    have ha : invL (L a) = a := LinearMap.congr_fun hmul a
    have hb : invL (L b) = b := LinearMap.congr_fun hmul b
    exact ha.symm.trans (h1.trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma continuousAt_fderiv4D {f : Euc4 → Euc4} {z : Euc4} (hf : ContDiffAt ℝ ∞ f z) :
    ContinuousAt (fderiv ℝ f) z :=
  (hf.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt

private lemma continuousAt_det_fderiv4D {f : Euc4 → Euc4} {z : Euc4} (hf : ContDiffAt ℝ ∞ f z) :
    ContinuousAt (fun w => LinearMap.det (fderiv ℝ f w).toLinearMap) z := by
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  have hfd_cont : ContinuousAt (fderiv ℝ f) z := continuousAt_fderiv4D hf
  let detCLM : (Euc4 →L[ℝ] Euc4) → ℝ := fun L => LinearMap.det L.toLinearMap
  have hdet_cont : Continuous detCLM := by
    have hEq : detCLM = fun L => ∑ perm : Equiv.Perm (Fin 4), ((Equiv.Perm.sign perm : ℤ) : ℝ) *
        ∏ i : Fin 4, (L (b4.toBasis i)) (perm i) := by
      funext L
      dsimp only [detCLM]
      rw [← LinearMap.det_toMatrix b4.toBasis, Matrix.det_apply]
      refine Finset.sum_congr rfl fun perm _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [LinearMap.toMatrix_apply]; rfl
    rw [hEq]
    refine continuous_finsetSum _ fun perm _ => continuous_const.mul ?_
    refine continuous_finsetProd _ fun i _ => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (perm i)).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc4 (b4.toBasis i)).continuous
  exact hdet_cont.continuousAt.comp hfd_cont

/-- **Compact Immersion Embedding Shrinking (`exists_open_nhds_injOn_of_compact_immersion`)**:
Any `C^∞` immersion `Φ : Euc4 → M` on an open `U ⊆ Euc4` that is injective on a compact subset
`K ⊆ U` is automatically globally injective on `Metric.thickening ρ K ⊆ U` for some `ρ > 0`! -/
theorem exists_open_nhds_injOn_of_compact_immersion
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set Euc4} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {Φ : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ K) :
    ∃ ρ > 0, Metric.thickening ρ K ⊆ U ∧ Set.InjOn Φ (Metric.thickening ρ K) := by
  classical
  by_cases hKne : K.Nonempty
  · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ : ∃ r₀ > 0, Metric.cthickening r₀ K ⊆ U := by
      have hdist : ∀ x : Euc4, ∃ r > 0, x ∈ K → Metric.ball x (2 * r) ⊆ U := fun x => by
        by_cases hx : x ∈ K
        · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
          exact ⟨ρ / 3, by linarith, fun _ => (Metric.ball_subset_ball (by linarith)).trans hsub⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
      choose rfun hrfun_pos hrfun_sub using hdist
      obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
        (fun x _ => Metric.isOpen_ball) (fun x hx =>
          mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hrfun_pos x)⟩)
      let sFin : Finset Euc4 := hs_fin.toFinset
      have hsFin_ne : sFin.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        rcases mem_iUnion₂.mp (hs_cov hx) with ⟨y, hy, _⟩
        exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
      let r₀ : ℝ := (sFin.inf' hsFin_ne rfun) / 2
      have hr₀_pos : 0 < r₀ := by
        have hinf : 0 < sFin.inf' hsFin_ne rfun :=
          (Finset.lt_inf'_iff hsFin_ne).mpr fun y _ => hrfun_pos y
        dsimp only [r₀]; linarith
      refine ⟨r₀, hr₀_pos, fun z hz => ?_⟩
      obtain ⟨x, hxK, hzx⟩ := hK.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
      have hle : dist z x ≤ r₀ := by
        have hinf_le : Metric.infDist z K ≤ r₀ :=
          ENNReal.toReal_le_of_le_ofReal hr₀_pos.le (Metric.mem_cthickening_iff.mp hz)
        have heq : Metric.infDist z K = dist z x :=
          le_antisymm (Metric.infDist_le_dist_of_mem hxK) ((Metric.le_infDist hKne).mpr fun y hy => hzx hy)
        linarith
      rcases mem_iUnion₂.mp (hs_cov hxK) with ⟨y, hys, hxy⟩
      have hyK : y ∈ K := hsK hys
      have hr₀_le : r₀ ≤ rfun y / 2 := by
        have h1 : sFin.inf' hsFin_ne rfun ≤ rfun y := Finset.inf'_le rfun (hs_fin.mem_toFinset.mpr hys)
        dsimp only [r₀]; linarith
      apply hrfun_sub y hyK
      rw [Metric.mem_ball] at hxy ⊢
      exact lt_of_le_of_lt (dist_triangle z x y) (by linarith)
    by_contra hno; push Not at hno
    have hbad : ∀ n : ℕ, ∃ x y : Euc4,
        x ∈ Metric.thickening (min (r₀ / 2) (1 / ((n : ℝ) + 1))) K ∧
        y ∈ Metric.thickening (min (r₀ / 2) (1 / ((n : ℝ) + 1))) K ∧
        Φ x = Φ y ∧ x ≠ y := fun n => by
      have hρ : 0 < min (r₀ / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hr₀_pos) (by positivity)
      have hsub : Metric.thickening (min (r₀ / 2) (1 / ((n : ℝ) + 1))) K ⊆ U :=
        (Metric.thickening_subset_cthickening _ _).trans
          ((Metric.cthickening_mono (le_trans (min_le_left _ _) (by linarith)) K).trans hr₀_sub)
      have hnot := hno _ hρ hsub
      unfold Set.InjOn at hnot; push Not at hnot
      rcases hnot with ⟨x, hx, y, hy, hEq, hne⟩
      exact ⟨x, y, hx, hy, hEq, hne⟩
    choose x y hx hy hΦeq hne using hbad
    have hcth_cpt : IsCompact (Metric.cthickening r₀ K) := hK.cthickening
    have hx_mem : ∀ n, x n ∈ Metric.cthickening r₀ K := fun n =>
      Metric.cthickening_mono (le_trans (min_le_left _ _) (by linarith)) K
        (Metric.thickening_subset_cthickening _ _ (hx n))
    have hy_mem : ∀ n, y n ∈ Metric.cthickening r₀ K := fun n =>
      Metric.cthickening_mono (le_trans (min_le_left _ _) (by linarith)) K
        (Metric.thickening_subset_cthickening _ _ (hy n))
    obtain ⟨x_star, hx_star_c, φ, hφ_mono, hx_tend⟩ := hcth_cpt.tendsto_subseq hx_mem
    obtain ⟨y_star, hy_star_c, ψ, hψ_mono, hy_tend⟩ := hcth_cpt.tendsto_subseq (fun n => hy_mem (φ n))
    have hx_tend2 : Tendsto (x ∘ φ ∘ ψ) atTop (𝓝 x_star) := hx_tend.comp hψ_mono.tendsto_atTop
    have hx_K : x_star ∈ K := by
      have hinf_zero : Tendsto (fun n => Metric.infDist (x (φ (ψ n))) K) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
        rcases Metric.mem_thickening_iff.mp (hx (φ (ψ n))) with ⟨q, hqK, hlt⟩
        exact le_trans (lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hqK) hlt).le (min_le_right _ _)
      have hinf_eq : Metric.infDist x_star K = 0 :=
        tendsto_nhds_unique ((Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hx_tend2) hinf_zero
      exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr hinf_eq
    have hy_K : y_star ∈ K := by
      have hinf_zero : Tendsto (fun n => Metric.infDist (y (φ (ψ n))) K) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
        rcases Metric.mem_thickening_iff.mp (hy (φ (ψ n))) with ⟨q, hqK, hlt⟩
        exact le_trans (lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hqK) hlt).le (min_le_right _ _)
      have hinf_eq : Metric.infDist y_star K = 0 :=
        tendsto_nhds_unique ((Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hy_tend) hinf_zero
      exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr hinf_eq
    have hΦ_eq_star : Φ x_star = Φ y_star := by
      have h1 : Tendsto (fun n => Φ (x (φ (ψ n)))) atTop (𝓝 (Φ x_star)) :=
        (hΦ_sm.continuousOn.continuousAt (hU.mem_nhds (hKU hx_K))).tendsto.comp hx_tend2
      have h2 : Tendsto (fun n => Φ (y (φ (ψ n)))) atTop (𝓝 (Φ y_star)) :=
        (hΦ_sm.continuousOn.continuousAt (hU.mem_nhds (hKU hy_K))).tendsto.comp hy_tend
      have h12 : (fun n => Φ (x (φ (ψ n)))) = fun n => Φ (y (φ (ψ n))) := funext fun n => hΦeq (φ (ψ n))
      rw [h12] at h1
      exact tendsto_nhds_unique h1 h2
    have hxy_eq : x_star = y_star := hΦ_inj hx_K hy_K hΦ_eq_star
    let e := chartAt Euc4 (Φ x_star)
    have hcomp_sm : ContDiffAt ℝ ∞ (e ∘ Φ) x_star :=
      contDiffAt_chart_comp_of_contMDiffAt (hΦ_sm.contMDiffAt (hU.mem_nhds (hKU hx_K)))
    let L : Euc4 ≃L[ℝ] Euc4 := cleOfBijective4D (fderiv ℝ (e ∘ Φ) x_star) (hΦ_bij x_star (hKU hx_K))
    have hstrict : HasStrictFDerivAt (e ∘ Φ) (L : Euc4 →L[ℝ] Euc4) x_star :=
      hcomp_sm.hasStrictFDerivAt_fderiv (by simp)
    let loc := hstrict.toOpenPartialHomeomorph (e ∘ Φ)
    have hx_loc : x_star ∈ loc.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hV_nhds : loc.source ∈ 𝓝 x_star := loc.open_source.mem_nhds hx_loc
    have hx_ev : ∀ᶠ n in atTop, x (φ (ψ n)) ∈ loc.source := hx_tend2.eventually hV_nhds
    have hy_ev : ∀ᶠ n in atTop, y (φ (ψ n)) ∈ loc.source := (hxy_eq ▸ hy_tend).eventually hV_nhds
    obtain ⟨N, hxN, hyN⟩ := (hx_ev.and hy_ev).exists
    have hloc_eq : loc (x (φ (ψ N))) = loc (y (φ (ψ N))) := by
      change e (Φ (x (φ (ψ N)))) = e (Φ (y (φ (ψ N))))
      rw [hΦeq (φ (ψ N))]
    exact hne (φ (ψ N)) (loc.injOn hxN hyN hloc_eq)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, ?_, ?_⟩ <;> simp [hKne, Metric.thickening_empty]

/-- Chart-invariant `±1` orientation sign of any `C^∞` immersion `Φ : Euc4 → M` into `(M, orient)`. -/
def immersionOrientSign
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (Φ : Euc4 → M) (z : Euc4) : ℤ :=
  let e := chartAt Euc4 (Φ z)
  orient.chartSign e (Φ z) *
    (if 0 < LinearMap.det (fderiv ℝ (e ∘ Φ) z).toLinearMap then 1 else -1)

lemma immersionOrientSign_eq_any_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U : Set Euc4} (hU : IsOpen U) {Φ : Euc4 → M}
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    {z : Euc4} (hz : z ∈ U)
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    {e : OpenPartialHomeomorph M Euc4} (he_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (he_src : Φ z ∈ e.source) :
    immersionOrientSign orient Φ z =
      orient.chartSign e (Φ z) *
        (if 0 < LinearMap.det (fderiv ℝ (e ∘ Φ) z).toLinearMap then 1 else -1) := by
  let e0 := chartAt Euc4 (Φ z)
  have he0_atlas : e0 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (Φ z)
  have he0_src : Φ z ∈ e0.source := mem_chart_source Euc4 (Φ z)
  have hcomp_ev : (e ∘ Φ) =ᶠ[𝓝 z] ((e ∘ e0.symm) ∘ (e0 ∘ Φ)) := by
    have hcont : ContinuousAt Φ z := hΦ.continuousOn.continuousAt (hU.mem_nhds hz)
    filter_upwards [hcont.preimage_mem_nhds (e0.open_source.mem_nhds he0_src)] with w hw
    simp [Function.comp_def, e0.left_inv hw]
  have hfd0 : DifferentiableAt ℝ (e0 ∘ Φ) z :=
    (contDiffAt_chart_comp_of_contMDiffAt (hΦ.contMDiffAt (hU.mem_nhds hz))).differentiableAt (by simp)
  have htr_sm : ContDiffAt ℝ ∞ (e ∘ e0.symm) (e0 (Φ z)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he_atlas).contMDiffAt
          (e.open_source.mem_nhds (by simpa [e0.left_inv he0_src] using he_src))).comp (e0 (Φ z))
        ((contMDiffOn_symm_of_mem_maximalAtlas he0_atlas).contMDiffAt
          (e0.open_target.mem_nhds (e0.map_source he0_src))))
  have hfd_tr : DifferentiableAt ℝ (e ∘ e0.symm) (e0 (Φ z)) := htr_sm.differentiableAt (by simp)
  have hchain : fderiv ℝ (e ∘ Φ) z = (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).comp (fderiv ℝ (e0 ∘ Φ) z) := by
    rw [hcomp_ev.fderiv_eq]
    exact (hfd_tr.hasFDerivAt.comp z hfd0.hasFDerivAt).fderiv
  have hdet_mul : LinearMap.det (fderiv ℝ (e ∘ Φ) z).toLinearMap =
      LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap *
      LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap := by
    rw [hchain]; exact LinearMap.det_comp _ _
  have hdet0_ne : LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap ≠ 0 := det_ne_zero_of_bijective4D hbij
  have hdettr_ne : LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap ≠ 0 := by
    have hinv_sm : ContDiffAt ℝ ∞ (e0 ∘ e.symm) (e (Φ z)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he0_atlas).contMDiffAt
            (e0.open_source.mem_nhds (by simpa [e.left_inv he_src] using he0_src))).comp (e (Φ z))
          ((contMDiffOn_symm_of_mem_maximalAtlas he_atlas).contMDiffAt
            (e.open_target.mem_nhds (e.map_source he_src))))
    have hinv_ev : ((e0 ∘ e.symm) ∘ (e ∘ e0.symm)) =ᶠ[𝓝 (e0 (Φ z))] id := by
      have hmem_src : e0 (Φ z) ∈ (e0.symm.trans e).source :=
        ⟨e0.map_source he0_src, by simpa [e0.left_inv he0_src] using he_src⟩
      filter_upwards [(e0.symm.trans e).open_source.mem_nhds hmem_src] with w hw
      have hw1 : w ∈ e0.target := hw.1
      have hw2 : e0.symm w ∈ e.source := hw.2
      change e0 (e.symm (e (e0.symm w))) = w
      rw [e.left_inv hw2, e0.right_inv hw1]
    have hfd_inv : DifferentiableAt ℝ (e0 ∘ e.symm) (e (Φ z)) := hinv_sm.differentiableAt (by simp)
    have hfd_inv' : HasFDerivAt (e0 ∘ e.symm) (fderiv ℝ (e0 ∘ e.symm) (e (Φ z))) ((e ∘ e0.symm) (e0 (Φ z))) := by
      simpa [Function.comp_def, e0.left_inv he0_src] using hfd_inv.hasFDerivAt
    have hcomp_id := (hfd_inv'.comp (e0 (Φ z)) hfd_tr.hasFDerivAt).fderiv
    have hEq_id : fderiv ℝ ((e0 ∘ e.symm) ∘ (e ∘ e0.symm)) (e0 (Φ z)) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [hinv_ev.fderiv_eq, fderiv_id]
    have hprod : LinearMap.det (fderiv ℝ (e0 ∘ e.symm) (e (Φ z))).toLinearMap *
        LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((fderiv ℝ (e0 ∘ e.symm) (e (Φ z))).comp (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z)))).toLinearMap = 1
      rw [← hcomp_id, hEq_id]; exact LinearMap.det_id
    exact right_ne_zero_of_mul_eq_one hprod
  have hcompat := orient.chartSign_compat e0 he0_atlas e he_atlas (Φ z) he0_src he_src
  unfold immersionOrientSign
  change orient.chartSign e0 (Φ z) * (if 0 < LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap then 1 else -1) = _
  rw [hcompat, hdet_mul]
  rcases lt_or_gt_of_ne hdettr_ne with htr_neg | htr_pos <;>
  rcases lt_or_gt_of_ne hdet0_ne with h0_neg | h0_pos
  · have hm : 0 < LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap *
        LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap := mul_pos_of_neg_of_neg htr_neg h0_neg
    simp [not_lt_of_gt htr_neg, not_lt_of_gt h0_neg, hm]
  · have hm : ¬ (0 < LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap *
        LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap) := not_lt_of_gt (mul_neg_of_neg_of_pos htr_neg h0_pos)
    simp [not_lt_of_gt htr_neg, h0_pos, hm]
  · have hm : ¬ (0 < LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap *
        LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap) := not_lt_of_gt (mul_neg_of_pos_of_neg htr_pos h0_neg)
    simp [htr_pos, not_lt_of_gt h0_neg, hm]
  · have hm : 0 < LinearMap.det (fderiv ℝ (e ∘ e0.symm) (e0 (Φ z))).toLinearMap *
        LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap := mul_pos htr_pos h0_pos
    simp [htr_pos, h0_pos, hm]

lemma immersionOrientSign_locallyConstant
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U : Set Euc4} (hU : IsOpen U) {Φ : Euc4 → M}
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) :
    IsLocallyConstant (U.domRestrict (immersionOrientSign orient Φ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro ⟨z₀, hz₀⟩
  let e0 := chartAt Euc4 (Φ z₀)
  have he0_atlas : e0 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (Φ z₀)
  have hcont : ContinuousAt Φ z₀ := hΦ.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hsrc_ev : ∀ᶠ z in 𝓝 z₀, Φ z ∈ e0.source :=
    hcont.preimage_mem_nhds (e0.open_source.mem_nhds (mem_chart_source Euc4 (Φ z₀)))
  have hsign_ev : ∀ᶠ z in 𝓝 z₀, orient.chartSign e0 (Φ z) = orient.chartSign e0 (Φ z₀) :=
    hcont.eventually (orient.chartSign_locallyConstant e0 he0_atlas (Φ z₀) (mem_chart_source Euc4 (Φ z₀)))
  have hcomp_sm : ContDiffAt ℝ ∞ (e0 ∘ Φ) z₀ :=
    contDiffAt_chart_comp_of_contMDiffAt (hΦ.contMDiffAt (hU.mem_nhds hz₀))
  have hdet_cont : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap) z₀ :=
    continuousAt_det_fderiv4D hcomp_sm
  have hdet0_ne : LinearMap.det (fderiv ℝ (e0 ∘ Φ) z₀).toLinearMap ≠ 0 :=
    det_ne_zero_of_bijective4D (hbij z₀ hz₀)
  have hdet_ev : ∀ᶠ z in 𝓝 z₀,
      (if 0 < LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap then (1 : ℤ) else -1) =
      (if 0 < LinearMap.det (fderiv ℝ (e0 ∘ Φ) z₀).toLinearMap then 1 else -1) := by
    rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
    · filter_upwards [hdet_cont.eventually (gt_mem_nhds hneg)] with z hz
      simp [not_lt_of_gt hneg, not_lt_of_gt hz]
    · filter_upwards [hdet_cont.eventually (lt_mem_nhds hpos)] with z hz
      simp [hpos, hz]
  have hall : ∀ᶠ z in 𝓝 z₀, Φ z ∈ e0.source ∧
      orient.chartSign e0 (Φ z) = orient.chartSign e0 (Φ z₀) ∧
      (if 0 < LinearMap.det (fderiv ℝ (e0 ∘ Φ) z).toLinearMap then (1 : ℤ) else -1) =
      (if 0 < LinearMap.det (fderiv ℝ (e0 ∘ Φ) z₀).toLinearMap then 1 else -1) :=
    hsrc_ev.and (hsign_ev.and hdet_ev)
  rw [nhds_subtype_eq_comap]
  filter_upwards [Filter.eventually_comap.mpr (hall.mono fun z hz a ha => ha.symm ▸ hz)] with ⟨z, hz⟩ h
  rcases h with ⟨hsrc, hsgn, hdt⟩
  change immersionOrientSign orient Φ z = immersionOrientSign orient Φ z₀
  rw [immersionOrientSign_eq_any_chart orient hU hΦ hz (hbij z hz) he0_atlas hsrc, hsgn, hdt]
  rfl

lemma immersionOrientSign_comp
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U V : Set Euc4} (hU : IsOpen U) (hV : IsOpen V)
    {Φ : Euc4 → M} {g : Euc4 → Euc4}
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hg : ContDiffOn ℝ ∞ g V) (hgU : Set.MapsTo g V U)
    {z : Euc4} (hz : z ∈ V)
    (hΦ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ Φ) (g z)))
    (hg_bij : Function.Bijective (fderiv ℝ g z)) :
    immersionOrientSign orient (Φ ∘ g) z =
      immersionOrientSign orient Φ (g z) *
        (if 0 < LinearMap.det (fderiv ℝ g z).toLinearMap then 1 else -1) := by
  let e := chartAt Euc4 (Φ (g z))
  have hΦ_da : DifferentiableAt ℝ (e ∘ Φ) (g z) :=
    (contDiffAt_chart_comp_of_contMDiffAt (hΦ.contMDiffAt (hU.mem_nhds (hgU hz)))).differentiableAt (by simp)
  have hg_da : DifferentiableAt ℝ g z := (hg.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have hchain : fderiv ℝ (e ∘ (Φ ∘ g)) z = (fderiv ℝ (e ∘ Φ) (g z)).comp (fderiv ℝ g z) :=
    (hΦ_da.hasFDerivAt.comp z hg_da.hasFDerivAt).fderiv
  have hdet_mul : LinearMap.det (fderiv ℝ (e ∘ (Φ ∘ g)) z).toLinearMap =
      LinearMap.det (fderiv ℝ (e ∘ Φ) (g z)).toLinearMap *
      LinearMap.det (fderiv ℝ g z).toLinearMap := by
    rw [hchain]; exact LinearMap.det_comp _ _
  have hdΦ : LinearMap.det (fderiv ℝ (e ∘ Φ) (g z)).toLinearMap ≠ 0 := det_ne_zero_of_bijective4D hΦ_bij
  have hdg : LinearMap.det (fderiv ℝ g z).toLinearMap ≠ 0 := det_ne_zero_of_bijective4D hg_bij
  unfold immersionOrientSign
  change orient.chartSign e (Φ (g z)) *
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ (Φ ∘ g)) z).toLinearMap then 1 else -1) =
    (orient.chartSign e (Φ (g z)) *
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ Φ) (g z)).toLinearMap then 1 else -1)) *
      (if 0 < LinearMap.det (fderiv ℝ g z).toLinearMap then 1 else -1)
  rw [hdet_mul, mul_assoc]
  congr 1
  rcases lt_or_gt_of_ne hdΦ with h1 | h1 <;> rcases lt_or_gt_of_ne hdg with h2 | h2
  · simp [not_lt_of_gt h1, not_lt_of_gt h2, mul_pos_of_neg_of_neg h1 h2]
  · simp [not_lt_of_gt h1, h2, not_lt_of_gt (mul_neg_of_neg_of_pos h1 h2)]
  · simp [h1, not_lt_of_gt h2, not_lt_of_gt (mul_neg_of_pos_of_neg h1 h2)]
  · simp [h1, h2, mul_pos h1 h2]

end ImmersionShrinkingAndOrientation

/-! ## Part 4 — Smooth 4D Whitney Circle Collar Chart (`exists_whitney_circle_collar_chart_4d`) -/

section WhitneyCircleCollarChart

set_option maxHeartbeats 400000 in
/-- Strip bridging helper: given two local `C^∞` maps `Q_neg, Q_pos : Euc4 → Euc4` defined near
`[-1 + r₁, -1 + r₂] × {0}³` and `[1 - r₂, 1 - r₁] × {0}³` fixing `(s, t, 0, 0) ↦ (s, t, 0, 0)`
whose normal 2×2 Jacobians at `s_neg, s_pos` both have strictly positive determinant (`det > 0`),
bridges them smoothly into a SINGLE `C^∞` map `Q_br : Euc4 → Euc4` on an open neighborhood of
`[-1 + r₁, 1 - r₁] × {0}³` that:
- fixes `(s, t, 0, 0) ↦ (s, t, 0, 0)` identically,
- agrees with `Q_neg` near `s = -1 + r₁` and with `Q_pos` near `s = 1 - r₁`,
- has bijective `fderiv` everywhere on `[-1 + r₁, 1 - r₁] × {0}³`! -/
theorem bridge_strip_normal_maps_4d
    {r₁ r₂ ρ₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1 / 2) (hρ₀ : 0 < ρ₀)
    {Q_neg Q_pos : Euc4 → Euc4}
    (hQ_neg_sm : ContDiffOn ℝ ∞ Q_neg {z : Euc4 | z 0 ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀})
    (hQ_pos_sm : ContDiffOn ℝ ∞ Q_pos {z : Euc4 | z 0 ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀})
    (hQ_neg_core : ∀ s t, s ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) → |t| < ρ₀ →
      Q_neg (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0])
    (hQ_pos_core : ∀ s t, s ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) → |t| < ρ₀ →
      Q_pos (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0])
    (hQ_neg_pos : ∀ s ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂),
      0 < LinearMap.det (fderiv ℝ Q_neg (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])).toLinearMap)
    (hQ_pos_pos : ∀ s ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2),
      0 < LinearMap.det (fderiv ℝ Q_pos (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])).toLinearMap) :
    ∃ (δ_s ρ_out : ℝ) (Q_br : Euc4 → Euc4),
      0 < δ_s ∧ δ_s < (r₂ - r₁) / 4 ∧ 0 < ρ_out ∧ ρ_out < ρ₀ ∧
      ContDiffOn ℝ ∞ Q_br {z : Euc4 | z 0 ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) ∧ |z 1| < ρ_out ∧ |z 2| < ρ_out ∧ |z 3| < ρ_out} ∧
      (∀ s t, s ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) → |t| < ρ_out →
        Q_br (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) ∧
      (∀ z, z 0 ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₁ + δ_s) → |z 1| < ρ_out → |z 2| < ρ_out → |z 3| < ρ_out →
        Q_br z = Q_neg z) ∧
      (∀ z, z 0 ∈ Set.Ioo (1 - r₁ - δ_s) (1 - r₁ / 2) → |z 1| < ρ_out → |z 2| < ρ_out → |z 3| < ρ_out →
        Q_br z = Q_pos z) ∧
      (∀ z, z 0 ∈ Set.Icc (-1 + r₁) (1 - r₁) → |z 1| < ρ_out → |z 2| < ρ_out → |z 3| < ρ_out →
        Function.Bijective (fderiv ℝ Q_br z)) := by
  classical
  -- Choose anchor points `s_neg := -1 + (r₁ + r₂)/2` and `s_pos := 1 - (r₁ + r₂)/2`!
  let s_neg : ℝ := -1 + (r₁ + r₂) / 2
  let s_pos : ℝ := 1 - (r₁ + r₂) / 2
  let U_neg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀}
  let U_pos : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀}
  have hU_open : ∀ a b : ℝ, IsOpen {z : Euc4 | z 0 ∈ Set.Ioo a b ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀} := fun a b => by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_Ioo.preimage (hp 0)).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  have hs_neg_mem : s_neg ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) := ⟨by dsimp [s_neg]; linarith, by dsimp [s_neg]; linarith⟩
  have hs_pos_mem : s_pos ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) := ⟨by dsimp [s_pos]; linarith, by dsimp [s_pos]; linarith⟩
  -- Helper: compute the normal 2×2 block `(a, b, c, d)` of `fderiv ℝ Q (s, 0, 0, 0)` and show `det(fderiv Q) = a d - b c`!
  let e : Fin 4 → Euc4 := fun k => EuclideanSpace.single k (1 : ℝ)
  have hblock_det : ∀ {Q : Euc4 → Euc4} {a₀ b₀ : ℝ}
      (hQ_sm : ContDiffOn ℝ ∞ Q {z : Euc4 | z 0 ∈ Set.Ioo a₀ b₀ ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀})
      (hQ_core : ∀ s t, s ∈ Set.Ioo a₀ b₀ → |t| < ρ₀ →
        Q (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0])
      (s : ℝ) (hs : s ∈ Set.Ioo a₀ b₀),
      let z := (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4)
      let L := fderiv ℝ Q z
      L (e 0) = e 0 ∧ L (e 1) = e 1 ∧
      LinearMap.det L.toLinearMap = (L (e 2)) 2 * (L (e 3)) 3 - (L (e 3)) 2 * (L (e 2)) 3 := by
    intro Q a₀ b₀ hQ_sm hQ_core s hs
    let z : Euc4 := WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]
    have hz_U : z ∈ {z : Euc4 | z 0 ∈ Set.Ioo a₀ b₀ ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀} :=
      ⟨hs, by simp [z, hρ₀], by simp [z, hρ₀], by simp [z, hρ₀]⟩
    have hdiff : DifferentiableAt ℝ Q z := (hQ_sm.contDiffAt ((hU_open a₀ b₀).mem_nhds hz_U)).differentiableAt (by simp)
    have hL0 : fderiv ℝ Q z (e 0) = e 0 := by
      have hline : HasDerivAt (fun τ : ℝ => z + τ • e 0) (e 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (e 0))
      have hz0 : z + (0 : ℝ) • e 0 = z := by simp
      have hfd := hdiff.hasFDerivAt; rw [← hz0] at hfd
      have hcomp := (hfd.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hz0] at hcomp
      have hev : (fun τ : ℝ => Q (z + τ • e 0)) =ᶠ[𝓝 (0 : ℝ)] (fun τ : ℝ => z + τ • e 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show s + (0 : ℝ) ∈ Set.Ioo a₀ b₀ by simpa using hs) |>
          fun h => (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds h] with τ hτ
        have harg : z + τ • e 0 = WithLp.toLp 2 ![s + τ, (0 : ℝ), 0, 0] := by
          ext i; fin_cases i <;> simp [z, e, EuclideanSpace.single]
        rw [harg, hQ_core (s + τ) 0 hτ (by simpa using hρ₀)]
      exact (hcomp.congr_of_eventuallyEq hev.symm).unique hline
    have hL1 : fderiv ℝ Q z (e 1) = e 1 := by
      have hline : HasDerivAt (fun τ : ℝ => z + τ • e 1) (e 1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (e 1))
      have hz0 : z + (0 : ℝ) • e 1 = z := by simp
      have hfd := hdiff.hasFDerivAt; rw [← hz0] at hfd
      have hcomp := (hfd.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hz0] at hcomp
      have hev : (fun τ : ℝ => Q (z + τ • e 1)) =ᶠ[𝓝 (0 : ℝ)] (fun τ : ℝ => z + τ • e 1) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hρ₀ : |(0 : ℝ)| < ρ₀)] with τ hτ
        have harg : z + τ • e 1 = WithLp.toLp 2 ![s, τ, (0 : ℝ), 0] := by
          ext i; fin_cases i <;> simp [z, e, EuclideanSpace.single]
        rw [harg, hQ_core s τ hs hτ]
      exact (hcomp.congr_of_eventuallyEq hev.symm).unique hline
    refine ⟨hL0, hL1, ?_⟩
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    rw [← LinearMap.det_toMatrix b4.toBasis (fderiv ℝ Q z).toLinearMap]
    let L := fderiv ℝ Q z
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![1, 0, (L (e 2)) 0, (L (e 3)) 0],
        ![0, 1, (L (e 2)) 1, (L (e 3)) 1],
        ![0, 0, (L (e 2)) 2, (L (e 3)) 2],
        ![0, 0, (L (e 2)) 3, (L (e 3)) 3]]
    have hM : LinearMap.toMatrix b4.toBasis b4.toBasis L.toLinearMap = M4 := by
      ext i j; rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun _ => rfl
      have hbj : b4.toBasis j = e j := by ext m; simp [b4, e, EuclideanSpace.single]
      rw [hrepr, hbj]
      fin_cases i <;> fin_cases j <;> simp [M4, L, hL0, hL1, e, EuclideanSpace.single]
    rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  -- Extract constant normal 2×2 blocks at `s_neg` and `s_pos`!
  let z_neg : Euc4 := WithLp.toLp 2 ![s_neg, (0 : ℝ), 0, 0]
  let z_pos : Euc4 := WithLp.toLp 2 ![s_pos, (0 : ℝ), 0, 0]
  let a_neg := (fderiv ℝ Q_neg z_neg (e 2)) 2; let b_neg := (fderiv ℝ Q_neg z_neg (e 3)) 2
  let c_neg := (fderiv ℝ Q_neg z_neg (e 2)) 3; let d_neg := (fderiv ℝ Q_neg z_neg (e 3)) 3
  let a_pos := (fderiv ℝ Q_pos z_pos (e 2)) 2; let b_pos := (fderiv ℝ Q_pos z_pos (e 3)) 2
  let c_pos := (fderiv ℝ Q_pos z_pos (e 2)) 3; let d_pos := (fderiv ℝ Q_pos z_pos (e 3)) 3
  have hdet_neg : 0 < a_neg * d_neg - b_neg * c_neg := by
    have h := (hblock_det hQ_neg_sm hQ_neg_core s_neg hs_neg_mem).2.2
    have hp := hQ_neg_pos s_neg hs_neg_mem
    dsimp only [a_neg, b_neg, c_neg, d_neg, z_neg]; linarith
  have hdet_pos : 0 < a_pos * d_pos - b_pos * c_pos := by
    have h := (hblock_det hQ_pos_sm hQ_pos_core s_pos hs_pos_mem).2.2
    have hp := hQ_pos_pos s_pos hs_pos_mem
    dsimp only [a_pos, b_pos, c_pos, d_pos, z_pos]; linarith
  -- Choose tiny `δ_b > 0` around `s_neg` and `s_pos` so convex combinations of normal 2×2 blocks stay `det > 0`!
  have hblend_margin : ∀ {Q : Euc4 → Euc4} {a₀ b₀ s₀ : ℝ}
      (hQ_sm : ContDiffOn ℝ ∞ Q {z : Euc4 | z 0 ∈ Set.Ioo a₀ b₀ ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀})
      (hs₀ : s₀ ∈ Set.Ioo a₀ b₀)
      (hdet₀ : 0 < ((fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 2)) 2) *
          ((fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 3)) 3) -
        ((fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 3)) 2) *
          ((fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 2)) 3)),
      ∃ δ > 0, Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo a₀ b₀ ∧
        ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let A0 := (fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 2)) 2
          let B0 := (fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 3)) 2
          let C0 := (fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 2)) 3
          let D0 := (fderiv ℝ Q (WithLp.toLp 2 ![s₀, (0 : ℝ), 0, 0]) (e 3)) 3
          let As := (fderiv ℝ Q (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) (e 2)) 2
          let Bs := (fderiv ℝ Q (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) (e 3)) 2
          let Cs := (fderiv ℝ Q (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) (e 2)) 3
          let Ds := (fderiv ℝ Q (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) (e 3)) 3
          0 < ((1 - lam) * A0 + lam * As) * ((1 - lam) * D0 + lam * Ds) -
              ((1 - lam) * B0 + lam * Bs) * ((1 - lam) * C0 + lam * Cs) := by
    intro Q a₀ b₀ s₀ hQ_sm hs₀ hdet₀
    let pt : ℝ → Euc4 := fun s => WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]
    have hpt_cont : Continuous pt := by
      have hpi : Continuous (fun s : ℝ => fun k : Fin 4 => (![s, (0 : ℝ), 0, 0] : Fin 4 → ℝ) k) :=
        continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi
    have hU₀ : pt s₀ ∈ {z : Euc4 | z 0 ∈ Set.Ioo a₀ b₀ ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀} :=
      ⟨hs₀, by simp [pt, hρ₀], by simp [pt, hρ₀], by simp [pt, hρ₀]⟩
    have hfd_cont : ContinuousAt (fun s => fderiv ℝ Q (pt s)) s₀ :=
      (continuousAt_fderiv4D (hQ_sm.contDiffAt ((hU_open a₀ b₀).mem_nhds hU₀))).comp hpt_cont.continuousAt
    have hent : ∀ k j : Fin 4, ContinuousAt (fun s => (fderiv ℝ Q (pt s) (e k)) j) s₀ := fun k j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ Euc4 (e k)).continuous.continuousAt.comp hfd_cont)
    -- At `s = s₀`, for every `lam ∈ [0, 1]`, `(1 - lam) X₀ + lam X₀ = X₀`, so det is `det₀ > 0`!
    -- By continuity of the 4 entries at `s₀`, choose `δ > 0` so all 4 entries are close enough!
    set A0 := (fderiv ℝ Q (pt s₀) (e 2)) 2; set B0 := (fderiv ℝ Q (pt s₀) (e 3)) 2
    set C0 := (fderiv ℝ Q (pt s₀) (e 2)) 3; set D0 := (fderiv ℝ Q (pt s₀) (e 3)) 3
    let det₀ : ℝ := A0 * D0 - B0 * C0
    have hdet₀_pos : 0 < det₀ := hdet₀
    let M : ℝ := |A0| + |B0| + |C0| + |D0| + 1
    let η : ℝ := min 1 (det₀ / (8 * M))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hdet₀_pos (by positivity))
    have hev : ∀ᶠ s in 𝓝 s₀,
        s ∈ Set.Ioo a₀ b₀ ∧
        |(fderiv ℝ Q (pt s) (e 2)) 2 - A0| < η ∧
        |(fderiv ℝ Q (pt s) (e 3)) 2 - B0| < η ∧
        |(fderiv ℝ Q (pt s) (e 2)) 3 - C0| < η ∧
        |(fderiv ℝ Q (pt s) (e 3)) 3 - D0| < η :=
      Filter.Eventually.and (isOpen_Ioo.mem_nhds hs₀) <|
        ((Metric.tendsto_nhds.mp (hent 2 2) η hη_pos).and <|
         (Metric.tendsto_nhds.mp (hent 3 2) η hη_pos).and <|
         (Metric.tendsto_nhds.mp (hent 2 3) η hη_pos).and
         (Metric.tendsto_nhds.mp (hent 3 3) η hη_pos)).mono fun s h => by
          simpa [Real.dist_eq] using h
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ' / 2, half_pos hδ'_pos, fun s hs => (hδ' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hδ'_pos])).1,
      fun s hs lam hlam => ?_⟩
    have hhs := hδ' (show dist s s₀ < δ' by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hδ'_pos])
    rcases hhs with ⟨_, hA, hB, hC, hD⟩
    set dA := lam * ((fderiv ℝ Q (pt s) (e 2)) 2 - A0)
    set dB := lam * ((fderiv ℝ Q (pt s) (e 3)) 2 - B0)
    set dC := lam * ((fderiv ℝ Q (pt s) (e 2)) 3 - C0)
    set dD := lam * ((fderiv ℝ Q (pt s) (e 3)) 3 - D0)
    have hdA : |dA| ≤ η := by
      rw [abs_mul, abs_of_nonneg hlam.1]; nlinarith [hlam.2, abs_nonneg ((fderiv ℝ Q (pt s) (e 2)) 2 - A0)]
    have hdB : |dB| ≤ η := by
      rw [abs_mul, abs_of_nonneg hlam.1]; nlinarith [hlam.2, abs_nonneg ((fderiv ℝ Q (pt s) (e 3)) 2 - B0)]
    have hdC : |dC| ≤ η := by
      rw [abs_mul, abs_of_nonneg hlam.1]; nlinarith [hlam.2, abs_nonneg ((fderiv ℝ Q (pt s) (e 2)) 3 - C0)]
    have hdD : |dD| ≤ η := by
      rw [abs_mul, abs_of_nonneg hlam.1]; nlinarith [hlam.2, abs_nonneg ((fderiv ℝ Q (pt s) (e 3)) 3 - D0)]
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηM : 8 * M * η ≤ det₀ := by
      have hle : η ≤ det₀ / (8 * M) := min_le_right _ _
      have hMpos : (0 : ℝ) < 8 * M := by positivity
      have := (le_div_iff₀ hMpos).mp hle
      linarith
    have hEq : ((1 - lam) * A0 + lam * (fderiv ℝ Q (pt s) (e 2)) 2) * ((1 - lam) * D0 + lam * (fderiv ℝ Q (pt s) (e 3)) 3) -
        ((1 - lam) * B0 + lam * (fderiv ℝ Q (pt s) (e 3)) 2) * ((1 - lam) * C0 + lam * (fderiv ℝ Q (pt s) (e 2)) 3) =
        (A0 * D0 - B0 * C0) + (A0 * dD + D0 * dA - B0 * dC - C0 * dB + dA * dD - dB * dC) := by
      dsimp only [dA, dB, dC, dD]; ring
    dsimp only; change 0 < ((1 - lam) * A0 + lam * (fderiv ℝ Q (pt s) (e 2)) 2) * ((1 - lam) * D0 + lam * (fderiv ℝ Q (pt s) (e 3)) 3) -
        ((1 - lam) * B0 + lam * (fderiv ℝ Q (pt s) (e 3)) 2) * ((1 - lam) * C0 + lam * (fderiv ℝ Q (pt s) (e 2)) 3)
    rw [hEq]
    have h1 : |A0 * dD| ≤ |A0| * η := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdD (abs_nonneg _)
    have h2 : |D0 * dA| ≤ |D0| * η := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdA (abs_nonneg _)
    have h3 : |B0 * dC| ≤ |B0| * η := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdC (abs_nonneg _)
    have h4 : |C0 * dB| ≤ |C0| * η := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdB (abs_nonneg _)
    have h5 : |dA * dD| ≤ η := by
      rw [abs_mul]
      calc |dA| * |dD| ≤ 1 * η := mul_le_mul (hdA.trans hη1) hdD (abs_nonneg _) zero_le_one
        _ = η := one_mul η
    have h6 : |dB * dC| ≤ η := by
      rw [abs_mul]
      calc |dB| * |dC| ≤ 1 * η := mul_le_mul (hdB.trans hη1) hdC (abs_nonneg _) zero_le_one
        _ = η := one_mul η
    have hM_def : M = |A0| + |B0| + |C0| + |D0| + 1 := rfl
    have hdet₀_def : det₀ = A0 * D0 - B0 * C0 := rfl
    have hsum_bound : |A0| * η + |B0| * η + |C0| * η + |D0| * η + η + η < det₀ := by
      have hM1 : |A0| + |B0| + |C0| + |D0| + 2 ≤ 2 * M := by
        linarith only [abs_nonneg A0, abs_nonneg B0, abs_nonneg C0, abs_nonneg D0, hM_def]
      have hprod : (|A0| + |B0| + |C0| + |D0| + 2) * η < det₀ := by
        nlinarith only [hM1, hηM, hη_pos, hdet₀_pos]
      have hexp : |A0| * η + |B0| * η + |C0| * η + |D0| * η + η + η =
          (|A0| + |B0| + |C0| + |D0| + 2) * η := by ring
      rw [hexp]; exact hprod
    have h1' : -(|A0| * η) ≤ A0 * dD := (abs_le.mp h1).1
    have h2' : -(|D0| * η) ≤ D0 * dA := (abs_le.mp h2).1
    have h3' : B0 * dC ≤ |B0| * η := (abs_le.mp h3).2
    have h4' : C0 * dB ≤ |C0| * η := (abs_le.mp h4).2
    have h5' : -η ≤ dA * dD := (abs_le.mp h5).1
    have h6' : dB * dC ≤ η := (abs_le.mp h6).2
    linarith only [h1', h2', h3', h4', h5', h6', hsum_bound, hdet₀_def]
  obtain ⟨δ_neg, hδ_neg_pos, hδ_neg_sub, hδ_neg_det⟩ := hblend_margin hQ_neg_sm hs_neg_mem hdet_neg
  obtain ⟨δ_pos, hδ_pos_pos, hδ_pos_sub, hδ_pos_det⟩ := hblend_margin hQ_pos_sm hs_pos_mem hdet_pos
  let δ : ℝ := min (min δ_neg δ_pos) ((r₂ - r₁) / 8)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ_neg_pos hδ_pos_pos) (by linarith)
  have hδ_le_m : δ ≤ δ_neg := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_p : δ ≤ δ_pos := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_gap : δ < (r₂ - r₁) / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Middle linear map `M_mid(s) : Euc 2 → Euc 2` via `gl2PosPath`:
  -- `= L⁻` for `s ≤ s_neg + δ`, `= I₂` near `s = 0`, `= L⁺` for `s ≥ s_pos - δ`!
  have hs_neg_hi_neg : s_neg + δ < 0 := by
    have h1 : δ ≤ (r₂ - r₁) / 8 := min_le_right _ _
    dsimp only [s_neg]; linarith
  have hs_pos_lo_pos : 0 < s_pos - δ := by
    have h1 : δ ≤ (r₂ - r₁) / 8 := min_le_right _ _
    dsimp only [s_pos]; linarith
  let c_mid : ℝ := (s_pos - δ) / 4
  have hc_mid_pos : 0 < c_mid := by dsimp only [c_mid]; linarith
  have hs_symm : -(s_neg + δ) = s_pos - δ := by dsimp only [s_neg, s_pos]; ring
  have hden_pos : 0 < (s_pos - δ) - c_mid := by dsimp only [c_mid]; linarith
  let M_mid : ℝ → Euc 2 → Euc 2 := fun s v =>
    if s ≤ 0 then
      gl2PosPath a_neg b_neg c_neg d_neg ((-s - c_mid) / ((s_pos - δ) - c_mid)) v
    else
      gl2PosPath a_pos b_pos c_pos d_pos ((s - c_mid) / ((s_pos - δ) - c_mid)) v
  have hM_mid_sm : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => M_mid p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]; intro ⟨s, v⟩
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · have hev : (fun p : ℝ × Euc 2 => M_mid p.1 p.2) =ᶠ[𝓝 (s, v)]
          (fun p : ℝ × Euc 2 => gl2PosPath a_neg b_neg c_neg d_neg ((-p.1 - c_mid) / ((s_pos - δ) - c_mid)) p.2) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hneg) fun p hp => by
          dsimp only [M_mid]; rw [ite_eq_left (le_of_lt hp)]
      exact ((gl2PosPath_contDiff a_neg b_neg c_neg d_neg).comp
        (((contDiff_fst.neg.sub contDiff_const).div_const _).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq hev
    · have hev : (fun p : ℝ × Euc 2 => M_mid p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), v)] (fun p => p.2) := by
        have hopen : IsOpen {p : ℝ × Euc 2 | |p.1| < c_mid} :=
          isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
        filter_upwards [hopen.mem_nhds (by simpa using hc_mid_pos)] with p hp
        dsimp only [M_mid]; split_ifs with hle
        · exact gl2PosPath_zero_of_nonpos _ _ _ _ (div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_lt.mp hp).1]) hden_pos.le) _
        · exact gl2PosPath_zero_of_nonpos _ _ _ _ (div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_lt.mp hp).2]) hden_pos.le) _
      exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev
    · have hev : (fun p : ℝ × Euc 2 => M_mid p.1 p.2) =ᶠ[𝓝 (s, v)]
          (fun p : ℝ × Euc 2 => gl2PosPath a_pos b_pos c_pos d_pos ((p.1 - c_mid) / ((s_pos - δ) - c_mid)) p.2) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hpos) fun p hp => by
          dsimp only [M_mid]; rw [ite_eq_right (not_le_of_gt hp)]
      exact ((gl2PosPath_contDiff a_pos b_pos c_pos d_pos).comp
        (((contDiff_fst.sub contDiff_const).div_const _).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq hev
  have hM_mid_zero : ∀ s, M_mid s 0 = 0 := fun s => by
    dsimp only [M_mid]; split_ifs <;> (unfold gl2PosPath rot2Euc; ext i; fin_cases i <;> simp)
  have hM_mid_neg_end : ∀ {s} (hs : s ≤ s_neg + δ) (v : Euc 2),
      M_mid s v = WithLp.toLp 2 ![a_neg * v 0 + b_neg * v 1, c_neg * v 0 + d_neg * v 1] := fun {s} hs v => by
    dsimp only [M_mid]; rw [ite_eq_left (by linarith [hs_neg_hi_neg])]
    exact gl2PosPath_one_of_one_le hdet_neg (by rw [one_le_div hden_pos]; linarith [hs_symm]) v
  have hM_mid_pos_end : ∀ {s} (hs : s_pos - δ ≤ s) (v : Euc 2),
      M_mid s v = WithLp.toLp 2 ![a_pos * v 0 + b_pos * v 1, c_pos * v 0 + d_pos * v 1] := fun {s} hs v => by
    dsimp only [M_mid]; rw [ite_eq_right (by linarith [hs_pos_lo_pos])]
    exact gl2PosPath_one_of_one_le hdet_pos (by rw [one_le_div hden_pos]; linarith) v
  have hM_mid_bij : ∀ s, Function.Bijective (M_mid s) := fun s => by
    dsimp only [M_mid]; split_ifs
    · exact gl2PosPath_bijective hdet_neg _
    · exact gl2PosPath_bijective hdet_pos _
  -- Smooth linear-in-normal map `Q_lin(s, t, v₀, v₁) = (s, t, M_mid s (v₀, v₁))`!
  let Q_lin : Euc4 → Euc4 := fun z =>
    let w := M_mid (z 0) (WithLp.toLp 2 ![z 2, z 3])
    WithLp.toLp 2 ![z 0, z 1, w 0, w 1]
  have hQ_lin_sm : ContDiff ℝ ∞ Q_lin := by
    have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 2, z 3] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by fin_cases k <;> [exact hz 2; exact hz 3])
    have hw : ContDiff ℝ ∞ (fun z : Euc4 => M_mid (z 0) (WithLp.toLp 2 ![z 2, z 3])) :=
      hM_mid_sm.comp ((hz 0).prodMk hv)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hw
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hw
  -- Cutoffs `χ_neg(s)` (`= 1` for `s ≤ s_neg - δ/2`, `= 0` for `s ≥ s_neg + δ/2`) and `χ_pos(s)` (`= 1` for `s ≥ s_pos + δ/2`, `= 0` for `s ≤ s_pos - δ/2`)!
  let χ_neg : ℝ → ℝ := fun s => Real.smoothTransition ((s_neg + δ / 2 - s) / δ)
  let χ_pos : ℝ → ℝ := fun s => Real.smoothTransition ((s - (s_pos - δ / 2)) / δ)
  have hχ_neg_sm : ContDiff ℝ ∞ χ_neg := Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχ_pos_sm : ContDiff ℝ ∞ χ_pos := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let Q_br : Euc4 → Euc4 := fun z =>
    if z 0 ≤ s_neg + δ then
      (1 - χ_neg (z 0)) • Q_lin z + χ_neg (z 0) • Q_neg z
    else if s_pos - δ ≤ z 0 then
      (1 - χ_pos (z 0)) • Q_lin z + χ_pos (z 0) • Q_pos z
    else
      Q_lin z
  let U_br : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀}
  have hQ_br_eq_lin_mid : ∀ z : Euc4, s_neg + δ / 2 < z 0 → z 0 < s_pos - δ / 2 → Q_br z = Q_lin z := fun z h1 h2 => by
    dsimp only [Q_br]
    split_ifs with ha hb
    · have h0 : χ_neg (z 0) = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      simp [h0]
    · have h0 : χ_pos (z 0) = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      simp [h0]
    · rfl
  have hQ_br_sm : ContDiffOn ℝ ∞ Q_br U_br := by
    intro z hz
    have hlt_sep : s_neg + δ < s_pos - δ := by linarith [hs_neg_hi_neg, hs_pos_lo_pos]
    by_cases h1 : z 0 < s_neg + δ
    · have hsneg_lt : s_neg + δ < -1 + r₂ := by dsimp [s_neg]; linarith [hδ_lt_gap]
      have hzU_neg : z ∈ U_neg := ⟨⟨hz.1.1, by linarith⟩, hz.2⟩
      have hopen : IsOpen {w : Euc4 | w 0 < s_neg + δ} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const
      have hev : Q_br =ᶠ[𝓝 z] fun w => (1 - χ_neg (w 0)) • Q_lin w + χ_neg (w 0) • Q_neg w :=
        Filter.eventually_of_mem (hopen.mem_nhds h1) fun w hw => by
          have hw' : w 0 < s_neg + δ := hw
          dsimp only [Q_br]; rw [ite_eq_left hw'.le]
      have hsm : ContDiffAt ℝ ∞ (fun w : Euc4 => (1 - χ_neg (w 0)) • Q_lin w + χ_neg (w 0) • Q_neg w) z := by
        have hχa : ContDiffAt ℝ ∞ (fun w : Euc4 => χ_neg (w 0)) z :=
          (hχ_neg_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffAt
        exact ((contDiffAt_const.sub hχa).smul hQ_lin_sm.contDiffAt).add
          (hχa.smul (hQ_neg_sm.contDiffAt ((hU_open _ _).mem_nhds hzU_neg)))
      exact (hsm.congr_of_eventuallyEq hev).contDiffWithinAt
    · by_cases h2 : s_pos - δ < z 0
      · have hspos_gt : 1 - r₂ < s_pos - δ := by dsimp [s_pos]; linarith [hδ_lt_gap]
        have hzU_pos : z ∈ U_pos := ⟨⟨by linarith, hz.1.2⟩, hz.2⟩
        have hopen : IsOpen {w : Euc4 | s_pos - δ < w 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
        have hev : Q_br =ᶠ[𝓝 z] fun w => (1 - χ_pos (w 0)) • Q_lin w + χ_pos (w 0) • Q_pos w :=
          Filter.eventually_of_mem (hopen.mem_nhds h2) fun w hw => by
            have hw' : s_pos - δ < w 0 := hw
            dsimp only [Q_br]; rw [ite_eq_right (by linarith), ite_eq_left hw'.le]
        have hsm : ContDiffAt ℝ ∞ (fun w : Euc4 => (1 - χ_pos (w 0)) • Q_lin w + χ_pos (w 0) • Q_pos w) z := by
          have hχa : ContDiffAt ℝ ∞ (fun w : Euc4 => χ_pos (w 0)) z :=
            (hχ_pos_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffAt
          exact ((contDiffAt_const.sub hχa).smul hQ_lin_sm.contDiffAt).add
            (hχa.smul (hQ_pos_sm.contDiffAt ((hU_open _ _).mem_nhds hzU_pos)))
        exact (hsm.congr_of_eventuallyEq hev).contDiffWithinAt
      · have hmid : s_neg + δ / 2 < z 0 ∧ z 0 < s_pos - δ / 2 := ⟨by linarith, by linarith⟩
        have hopen : IsOpen {w : Euc4 | s_neg + δ / 2 < w 0 ∧ w 0 < s_pos - δ / 2} :=
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const)
        have hev : Q_br =ᶠ[𝓝 z] Q_lin :=
          Filter.eventually_of_mem (hopen.mem_nhds hmid) fun w hw => hQ_br_eq_lin_mid w hw.1 hw.2
        exact (hQ_lin_sm.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hQ_br_core : ∀ s t, s ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) → |t| < ρ₀ →
      Q_br (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0] := by
    intro s t hs ht
    have hlin0 : Q_lin (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0] := by
      dsimp only [Q_lin]
      have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
      ext i; fin_cases i <;> simp [h0, hM_mid_zero s]
    dsimp only [Q_br]
    change (if s ≤ s_neg + δ then _ else if s_pos - δ ≤ s then _ else _) = _
    split_ifs with h1 h2
    · have hsU_neg : s ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) := ⟨hs.1, by dsimp [s_neg] at h1; linarith [hδ_lt_gap]⟩
      rw [hlin0, hQ_neg_core s t hsU_neg ht, ← add_smul, sub_add_cancel, one_smul]
    · have hsU_pos : s ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) := ⟨by dsimp [s_pos] at h2; linarith [hδ_lt_gap], hs.2⟩
      rw [hlin0, hQ_pos_core s t hsU_pos ht, ← add_smul, sub_add_cancel, one_smul]
    · exact hlin0
  let δ_s : ℝ := (r₂ - r₁) / 8
  have hδs_pos : 0 < δ_s := by dsimp only [δ_s]; linarith
  have hδs_lt : δ_s < (r₂ - r₁) / 4 := by dsimp only [δ_s]; linarith
  have hQ_br_eq_neg : ∀ z : Euc4, z 0 ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₁ + δ_s) → Q_br z = Q_neg z := fun z hz => by
    have hle1 : z 0 ≤ s_neg - δ / 2 := by
      have : δ ≤ (r₂ - r₁) / 8 := min_le_right _ _
      dsimp only [s_neg, δ_s] at hz ⊢; linarith [hz.2]
    have hχ1 : χ_neg (z 0) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [one_le_div hδ_pos]; linarith)
    dsimp only [Q_br]; rw [ite_eq_left (by linarith), hχ1]; simp
  have hQ_br_eq_pos : ∀ z : Euc4, z 0 ∈ Set.Ioo (1 - r₁ - δ_s) (1 - r₁ / 2) → Q_br z = Q_pos z := fun z hz => by
    have hge1 : s_pos + δ / 2 ≤ z 0 := by
      have : δ ≤ (r₂ - r₁) / 8 := min_le_right _ _
      dsimp only [s_pos, δ_s] at hz ⊢; linarith [hz.1]
    have hχ1 : χ_pos (z 0) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [one_le_div hδ_pos]; linarith)
    dsimp only [Q_br]; rw [ite_eq_right (by linarith [hs_neg_hi_neg, hs_pos_lo_pos]), ite_eq_left (by linarith), hχ1]; simp
  have hQ_br_bij_core : ∀ s ∈ Set.Icc (-1 + r₁) (1 - r₁),
      Function.Bijective (fderiv ℝ Q_br (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])) := by
    intro s hs
    let z : Euc4 := WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]
    have hs_Ioo : s ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hzU_br : z ∈ U_br := ⟨hs_Ioo, by simp [z, hρ₀], by simp [z, hρ₀], by simp [z, hρ₀]⟩
    have hbr_d : DifferentiableAt ℝ Q_br z :=
      (hQ_br_sm.contDiffAt ((hU_open (-1 + r₁ / 2) (1 - r₁ / 2)).mem_nhds hzU_br)).differentiableAt (by simp)
    have hlin_d : DifferentiableAt ℝ Q_lin z := hQ_lin_sm.differentiable (by simp) z
    have hlin_e : ∀ (v : Euc 2),
        fderiv ℝ Q_lin z (WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1]) =
          WithLp.toLp 2 ![(0 : ℝ), 0, (M_mid s v) 0, (M_mid s v) 1] := fun v => by
      let vv : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1]
      have hline : HasDerivAt (fun τ : ℝ => z + τ • vv) vv 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const vv)
      have hz0 : z + (0 : ℝ) • vv = z := by simp
      have hfd := hlin_d.hasFDerivAt; rw [← hz0] at hfd
      have hcomp : HasDerivAt (fun τ : ℝ => Q_lin (z + τ • vv)) (fderiv ℝ Q_lin z vv) 0 := by
        have h := (hfd.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        rwa [hz0] at h
      have hM_smul : ∀ (τ : ℝ), M_mid s (τ • v) = τ • M_mid s v := fun τ => by
        dsimp only [M_mid]; split_ifs <;>
          (unfold gl2PosPath rot2Euc; ext i; fin_cases i <;> simp <;> ring)
      have hEq : (fun τ : ℝ => Q_lin (z + τ • vv)) =
          fun τ => z + τ • WithLp.toLp 2 ![(0 : ℝ), 0, (M_mid s v) 0, (M_mid s v) 1] := by
        funext τ
        have harg : (WithLp.toLp 2 ![(z + τ • vv) 2, (z + τ • vv) 3] : Euc 2) = τ • v := by
          ext i; fin_cases i <;> simp [z, vv]
        have h0 : (z + τ • vv) 0 = s := by simp [z, vv]
        have h1 : (z + τ • vv) 1 = 0 := by simp [z, vv]
        dsimp only [Q_lin]; rw [h0, h1, harg, hM_smul τ]
        ext i; fin_cases i <;> simp [z]
      rw [hEq] at hcomp
      have h2 : HasDerivAt (fun τ : ℝ => z + τ • WithLp.toLp 2 ![(0 : ℝ), 0, (M_mid s v) 0, (M_mid s v) 1])
          (WithLp.toLp 2 ![(0 : ℝ), 0, (M_mid s v) 0, (M_mid s v) 1]) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      exact hcomp.unique h2
    have hdet_eq := (hblock_det hQ_br_sm hQ_br_core s hs_Ioo).2.2
    have hdet_ne : LinearMap.det (fderiv ℝ Q_br z).toLinearMap ≠ 0 := by
      by_cases h1 : s < s_neg - δ / 2
      · have hopen : IsOpen {w : Euc4 | w 0 < s_neg - δ / 2} :=
          isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const
        have hev : Q_br =ᶠ[𝓝 z] Q_neg := Filter.eventually_of_mem (hopen.mem_nhds h1) fun w hw => by
          have hw' : w 0 < s_neg - δ / 2 := hw
          have hχ1 : χ_neg (w 0) = 1 :=
            Real.smoothTransition.one_of_one_le (by rw [one_le_div hδ_pos]; linarith)
          dsimp only [Q_br]; rw [ite_eq_left (by linarith), hχ1]; simp
        rw [hev.fderiv_eq]
        exact (hQ_neg_pos s ⟨hs_Ioo.1, by dsimp [s_neg] at h1; linarith [hδ_lt_gap]⟩).ne'
      · by_cases h2 : s_pos + δ / 2 < s
        · have hopen : IsOpen {w : Euc4 | s_pos + δ / 2 < w 0} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
          have hev : Q_br =ᶠ[𝓝 z] Q_pos := Filter.eventually_of_mem (hopen.mem_nhds h2) fun w hw => by
            have hw' : s_pos + δ / 2 < w 0 := hw
            have hχ1 : χ_pos (w 0) = 1 :=
              Real.smoothTransition.one_of_one_le (by rw [one_le_div hδ_pos]; linarith)
            dsimp only [Q_br]; rw [ite_eq_right (by linarith [hs_neg_hi_neg, hs_pos_lo_pos]), ite_eq_left (by linarith), hχ1]; simp
          rw [hev.fderiv_eq]
          exact (hQ_pos_pos s ⟨by dsimp [s_pos] at h2; linarith [hδ_lt_gap], hs_Ioo.2⟩).ne'
        · by_cases h3 : s ≤ s_neg + δ / 2
          · have hs_Icc : s ∈ Set.Icc (s_neg - δ_neg) (s_neg + δ_neg) := ⟨by linarith [hδ_le_m], by linarith [hδ_le_m]⟩
            have hopen : IsOpen {w : Euc4 | w 0 < s_neg + δ} :=
              isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const
            have hzU_neg : z ∈ U_neg := ⟨hδ_neg_sub hs_Icc, by simp [z, hρ₀], by simp [z, hρ₀], by simp [z, hρ₀]⟩
            have hev : Q_br =ᶠ[𝓝 z] fun w => (1 - χ_neg (w 0)) • Q_lin w + χ_neg (w 0) • Q_neg w :=
              Filter.eventually_of_mem (hopen.mem_nhds (by change s < s_neg + δ; linarith)) fun w hw => by
                have hw' : w 0 < s_neg + δ := hw
                dsimp only [Q_br]; rw [ite_eq_left hw'.le]
            have hdir_norm : ∀ k : Fin 4, k = 2 ∨ k = 3 →
                fderiv ℝ Q_br z (e k) = (1 - χ_neg s) • fderiv ℝ Q_lin z (e k) + χ_neg s • fderiv ℝ Q_neg z (e k) := by
              intro k hk
              have hline : HasDerivAt (fun τ : ℝ => z + τ • e k) (e k) 0 := by
                simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (e k))
              have hz0 : z + (0 : ℝ) • e k = z := by simp
              have hQ_neg_d := (hQ_neg_sm.contDiffAt ((hU_open _ _).mem_nhds hzU_neg)).differentiableAt (by simp)
              have h1 := ((hlin_d.hasFDerivAt.const_smul (1 - χ_neg s)).add (hQ_neg_d.hasFDerivAt.const_smul (χ_neg s)))
              have hEq_line : (fun τ : ℝ => (1 - χ_neg ((z + τ • e k) 0)) • Q_lin (z + τ • e k) +
                  χ_neg ((z + τ • e k) 0) • Q_neg (z + τ • e k)) =
                  fun τ => (1 - χ_neg s) • Q_lin (z + τ • e k) + χ_neg s • Q_neg (z + τ • e k) := by
                funext τ
                have h0 : (z + τ • e k) 0 = s := by
                  rcases hk with rfl | rfl <;> simp [z, e, EuclideanSpace.single]
                rw [h0]
              have hd_L : HasDerivAt (fun τ : ℝ => Q_br (z + τ • e k)) (fderiv ℝ Q_br z (e k)) 0 := by
                have hfd := hbr_d.hasFDerivAt; rw [← hz0] at hfd
                have hcomp := hfd.comp_hasDerivAt 0 hline; rw [hz0] at hcomp
                exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
              have hd_R : HasDerivAt (fun τ : ℝ => (1 - χ_neg s) • Q_lin (z + τ • e k) + χ_neg s • Q_neg (z + τ • e k))
                  ((1 - χ_neg s) • fderiv ℝ Q_lin z (e k) + χ_neg s • fderiv ℝ Q_neg z (e k)) 0 := by
                have hfd := h1; rw [← hz0] at hfd
                have hcomp := hfd.comp_hasDerivAt 0 hline; rw [hz0] at hcomp
                exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
              have hev_line : (fun τ : ℝ => Q_br (z + τ • e k)) =ᶠ[𝓝 (0 : ℝ)]
                  fun τ : ℝ => (1 - χ_neg s) • Q_lin (z + τ • e k) + χ_neg s • Q_neg (z + τ • e k) := by
                rw [← hEq_line]
                have hc : ContinuousAt (fun τ : ℝ => z + τ • e k) 0 := hline.continuousAt
                have ht : Filter.Tendsto (fun τ : ℝ => z + τ • e k) (𝓝 (0 : ℝ)) (𝓝 z) := by
                  simpa [hz0] using hc.tendsto
                exact ht.eventually hev
              exact (hd_R.congr_of_eventuallyEq hev_line).unique hd_L |>.symm
            have hlin_e2 : fderiv ℝ Q_lin z (e 2) = WithLp.toLp 2 ![(0 : ℝ), 0, a_neg, c_neg] := by
              have he2_eq : e 2 = WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] := by ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
              rw [he2_eq]; simpa [hM_mid_neg_end (by linarith)] using hlin_e (WithLp.toLp 2 ![(1 : ℝ), 0])
            have hlin_e3 : fderiv ℝ Q_lin z (e 3) = WithLp.toLp 2 ![(0 : ℝ), 0, b_neg, d_neg] := by
              have he3_eq : e 3 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
              rw [he3_eq]; simpa [hM_mid_neg_end (by linarith)] using hlin_e (WithLp.toLp 2 ![(0 : ℝ), 1])
            rw [hdet_eq, hdir_norm 2 (Or.inl rfl), hdir_norm 3 (Or.inr rfl), hlin_e2, hlin_e3]
            have hχ_Icc : χ_neg s ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
            have hpos := hδ_neg_det s hs_Icc (χ_neg s) hχ_Icc
            simpa [a_neg, b_neg, c_neg, d_neg, z_neg, z] using hpos.ne'
          · by_cases h4 : s_pos - δ / 2 ≤ s
            · have hs_Icc : s ∈ Set.Icc (s_pos - δ_pos) (s_pos + δ_pos) := ⟨by linarith [hδ_le_p], by linarith [hδ_le_p]⟩
              have hopen : IsOpen {w : Euc4 | s_pos - δ < w 0} :=
                isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
              have hzU_pos : z ∈ U_pos := ⟨hδ_pos_sub hs_Icc, by simp [z, hρ₀], by simp [z, hρ₀], by simp [z, hρ₀]⟩
              have hev : Q_br =ᶠ[𝓝 z] fun w => (1 - χ_pos (w 0)) • Q_lin w + χ_pos (w 0) • Q_pos w :=
                Filter.eventually_of_mem (hopen.mem_nhds (by change s_pos - δ < s; linarith)) fun w hw => by
                  have hw' : s_pos - δ < w 0 := hw
                  dsimp only [Q_br]; rw [ite_eq_right (by linarith [hs_neg_hi_neg, hs_pos_lo_pos]), ite_eq_left hw'.le]
              have hdir_norm : ∀ k : Fin 4, k = 2 ∨ k = 3 →
                  fderiv ℝ Q_br z (e k) = (1 - χ_pos s) • fderiv ℝ Q_lin z (e k) + χ_pos s • fderiv ℝ Q_pos z (e k) := by
                intro k hk
                have hline : HasDerivAt (fun τ : ℝ => z + τ • e k) (e k) 0 := by
                  simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (e k))
                have hz0 : z + (0 : ℝ) • e k = z := by simp
                have hQ_pos_d := (hQ_pos_sm.contDiffAt ((hU_open _ _).mem_nhds hzU_pos)).differentiableAt (by simp)
                have h1 := ((hlin_d.hasFDerivAt.const_smul (1 - χ_pos s)).add (hQ_pos_d.hasFDerivAt.const_smul (χ_pos s)))
                have hEq_line : (fun τ : ℝ => (1 - χ_pos ((z + τ • e k) 0)) • Q_lin (z + τ • e k) +
                    χ_pos ((z + τ • e k) 0) • Q_pos (z + τ • e k)) =
                    fun τ => (1 - χ_pos s) • Q_lin (z + τ • e k) + χ_pos s • Q_pos (z + τ • e k) := by
                  funext τ
                  have h0 : (z + τ • e k) 0 = s := by
                    rcases hk with rfl | rfl <;> simp [z, e, EuclideanSpace.single]
                  rw [h0]
                have hd_L : HasDerivAt (fun τ : ℝ => Q_br (z + τ • e k)) (fderiv ℝ Q_br z (e k)) 0 := by
                  have hfd := hbr_d.hasFDerivAt; rw [← hz0] at hfd
                  have hcomp := hfd.comp_hasDerivAt 0 hline; rw [hz0] at hcomp
                  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
                have hd_R : HasDerivAt (fun τ : ℝ => (1 - χ_pos s) • Q_lin (z + τ • e k) + χ_pos s • Q_pos (z + τ • e k))
                    ((1 - χ_pos s) • fderiv ℝ Q_lin z (e k) + χ_pos s • fderiv ℝ Q_pos z (e k)) 0 := by
                  have hfd := h1; rw [← hz0] at hfd
                  have hcomp := hfd.comp_hasDerivAt 0 hline; rw [hz0] at hcomp
                  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
                have hev_line : (fun τ : ℝ => Q_br (z + τ • e k)) =ᶠ[𝓝 (0 : ℝ)]
                    fun τ : ℝ => (1 - χ_pos s) • Q_lin (z + τ • e k) + χ_pos s • Q_pos (z + τ • e k) := by
                  rw [← hEq_line]
                  have hc : ContinuousAt (fun τ : ℝ => z + τ • e k) 0 := hline.continuousAt
                  have ht : Filter.Tendsto (fun τ : ℝ => z + τ • e k) (𝓝 (0 : ℝ)) (𝓝 z) := by
                    simpa [hz0] using hc.tendsto
                  exact ht.eventually hev
                exact (hd_R.congr_of_eventuallyEq hev_line).unique hd_L |>.symm
              have hlin_e2 : fderiv ℝ Q_lin z (e 2) = WithLp.toLp 2 ![(0 : ℝ), 0, a_pos, c_pos] := by
                have he2_eq : e 2 = WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] := by ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
                rw [he2_eq]; simpa [hM_mid_pos_end (by linarith)] using hlin_e (WithLp.toLp 2 ![(1 : ℝ), 0])
              have hlin_e3 : fderiv ℝ Q_lin z (e 3) = WithLp.toLp 2 ![(0 : ℝ), 0, b_pos, d_pos] := by
                have he3_eq : e 3 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
                rw [he3_eq]; simpa [hM_mid_pos_end (by linarith)] using hlin_e (WithLp.toLp 2 ![(0 : ℝ), 1])
              rw [hdet_eq, hdir_norm 2 (Or.inl rfl), hdir_norm 3 (Or.inr rfl), hlin_e2, hlin_e3]
              have hχ_Icc : χ_pos s ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
              have hpos := hδ_pos_det s hs_Icc (χ_pos s) hχ_Icc
              simpa [a_pos, b_pos, c_pos, d_pos, z_pos, z] using hpos.ne'
            · have hopen : IsOpen {w : Euc4 | s_neg + δ / 2 < w 0 ∧ w 0 < s_pos - δ / 2} :=
                (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
                  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const)
              have hev : Q_br =ᶠ[𝓝 z] Q_lin :=
                Filter.eventually_of_mem (hopen.mem_nhds ⟨not_le.mp h3, not_le.mp h4⟩) fun w hw =>
                  hQ_br_eq_lin_mid w hw.1 hw.2
              rw [hev.fderiv_eq]
              have hlin_bij : Function.Bijective (fderiv ℝ Q_lin z) := by
                have hL01 := hblock_det hQ_br_sm hQ_br_core s hs_Ioo
                dsimp only at hL01
                change fderiv ℝ Q_br z (e 0) = e 0 ∧ fderiv ℝ Q_br z (e 1) = e 1 ∧
                  LinearMap.det (fderiv ℝ Q_br z).toLinearMap =
                    (fderiv ℝ Q_br z (e 2)) 2 * (fderiv ℝ Q_br z (e 3)) 3 -
                    (fderiv ℝ Q_br z (e 3)) 2 * (fderiv ℝ Q_br z (e 2)) 3 at hL01
                rw [hev.fderiv_eq] at hL01
                have hinj : Function.Injective (fderiv ℝ Q_lin z) := by
                  rw [injective_iff_map_eq_zero]; intro w hw
                  let v : Euc 2 := WithLp.toLp 2 ![w 2, w 3]
                  have hw_dec : w = w 0 • e 0 + w 1 • e 1 + WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1] := by
                    ext i; fin_cases i <;> simp [e, v, EuclideanSpace.single]
                  rw [hw_dec, map_add, map_add, map_smul, map_smul, hL01.1, hL01.2.1, hlin_e v] at hw
                  have hw0 : w 0 = 0 := by have := congrArg (fun a : Euc4 => a 0) hw; simpa [e, EuclideanSpace.single] using this
                  have hw1 : w 1 = 0 := by have := congrArg (fun a : Euc4 => a 1) hw; simpa [e, EuclideanSpace.single] using this
                  have hMv : M_mid s v = 0 := by
                    ext i; fin_cases i
                    · have := congrArg (fun a : Euc4 => a 2) hw; simpa [e, EuclideanSpace.single] using this
                    · have := congrArg (fun a : Euc4 => a 3) hw; simpa [e, EuclideanSpace.single] using this
                  have hv0 : v = 0 := (hM_mid_bij s).1 (hMv.trans (hM_mid_zero s).symm)
                  have hw2 : w 2 = 0 := congrArg (fun a : Euc 2 => a 0) hv0
                  have hw3 : w 3 = 0 := congrArg (fun a : Euc 2 => a 1) hv0
                  ext i; fin_cases i <;> assumption
                exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
              exact det_ne_zero_of_bijective4D hlin_bij
    exact bijective_of_det_ne_zero4D hdet_ne
  let K_core : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (-1 + r₁) (1 - r₁) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hK_cpt : IsCompact K_core := by
    have hEq : K_core = (fun s : ℝ => (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4)) '' Set.Icc (-1 + r₁) (1 - r₁) := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩; exact ⟨z 0, h0, by ext i; fin_cases i <;> simp [h1, h2, h3]⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
    rw [hEq]
    refine isCompact_Icc.image ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
  have hdet_open : IsOpen {z ∈ U_br | LinearMap.det (fderiv ℝ Q_br z).toLinearMap ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hdz⟩
    have hdet_cont : ContinuousAt (fun w => LinearMap.det (fderiv ℝ Q_br w).toLinearMap) z :=
      continuousAt_det_fderiv4D (hQ_br_sm.contDiffAt ((hU_open _ _).mem_nhds hzU))
    exact Filter.inter_mem ((hU_open _ _).mem_nhds hzU) (hdet_cont.eventually (isOpen_ne.mem_nhds hdz))
  have hK_sub : K_core ⊆ {z ∈ U_br | LinearMap.det (fderiv ℝ Q_br z).toLinearMap ≠ 0} := by
    rintro z ⟨h0, h1, h2, h3⟩
    have hz_eq : z = WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [h1, h2, h3]
    refine ⟨⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by simp [h1, hρ₀], by simp [h2, hρ₀], by simp [h3, hρ₀]⟩, ?_⟩
    rw [hz_eq]
    exact det_ne_zero_of_bijective4D (hQ_br_bij_core (z 0) h0)
  obtain ⟨r_nb, hr_nb_pos, hr_nb_sub⟩ := hK_cpt.exists_thickening_subset_open hdet_open hK_sub
  let ρ_out : ℝ := min (ρ₀ / 2) (r_nb / 4)
  have hρ_out_pos : 0 < ρ_out := lt_min (half_pos hρ₀) (by linarith)
  have hρ_out_lt : ρ_out < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
  refine ⟨δ_s, ρ_out, Q_br, hδs_pos, hδs_lt, hρ_out_pos, hρ_out_lt,
    hQ_br_sm.mono (by exact fun z hz => ⟨hz.1, lt_trans hz.2.1 hρ_out_lt, lt_trans hz.2.2.1 hρ_out_lt, lt_trans hz.2.2.2 hρ_out_lt⟩),
    fun s t hs ht => hQ_br_core s t hs (lt_trans ht hρ_out_lt),
    fun z hz _ _ _ => hQ_br_eq_neg z hz,
    fun z hz _ _ _ => hQ_br_eq_pos z hz, ?_⟩
  intro z h0 h1 h2 h3
  have hz_th : z ∈ Metric.thickening r_nb K_core := by
    rw [Metric.mem_thickening_iff]
    refine ⟨WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0], ⟨h0, rfl, rfl, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]‖ ^ 2 < r_nb ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        sub_self, sub_zero, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      have hρ_r : ρ_out ≤ r_nb / 4 := min_le_right _ _
      have a1 : z 1 ^ 2 < ρ_out ^ 2 := by rw [← sq_abs]; nlinarith only [h1, abs_nonneg (z 1), hρ_out_pos]
      have a2 : z 2 ^ 2 < ρ_out ^ 2 := by rw [← sq_abs]; nlinarith only [h2, abs_nonneg (z 2), hρ_out_pos]
      have a3 : z 3 ^ 2 < ρ_out ^ 2 := by rw [← sq_abs]; nlinarith only [h3, abs_nonneg (z 3), hρ_out_pos]
      have hρsq : ρ_out ^ 2 ≤ (r_nb / 4) ^ 2 := by nlinarith only [hρ_r, hρ_out_pos]
      nlinarith only [a1, a2, a3, hρsq, hr_nb_pos]
    nlinarith only [hsq, norm_nonneg (z - WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]), hr_nb_pos]
  exact bijective_of_det_ne_zero4D (hr_nb_sub hz_th).2

/-- Any globally injective `C^∞` immersion `Φ : Euc4 → M` on an open set `W ⊆ Euc4` has an open
image `Φ '' W` and a `C^∞` inverse `Φ_inv : M → Euc4` on `Φ '' W`! -/
theorem exists_smooth_inverse_of_injOn_immersion
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set Euc4} (hW : IsOpen W) {Φ : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ W) :
    ∃ Φ_inv : M → Euc4,
      IsOpen (Φ '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv (Φ '' W) ∧
      (∀ z ∈ W, Φ_inv (Φ z) = z) ∧
      (∀ y ∈ Φ '' W, Φ (Φ_inv y) = y) ∧
      (∀ y ∈ Φ '' W, Φ_inv y ∈ W) := by
  classical
  let Φ_inv : M → Euc4 := Function.invFunOn Φ W
  have hleft : ∀ z ∈ W, Φ_inv (Φ z) = z := fun z hz =>
    hΦ_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  have hright : ∀ y ∈ Φ '' W, Φ (Φ_inv y) = y := fun y hy => Function.invFunOn_eq hy
  have hmemW : ∀ y ∈ Φ '' W, Φ_inv y ∈ W := fun y hy => Function.invFunOn_mem hy
  have hloc : ∀ z ∈ W, ∃ (V_euc : Set Euc4) (W_M : Set M) (invM : M → Euc4),
      IsOpen V_euc ∧ z ∈ V_euc ∧ V_euc ⊆ W ∧
      IsOpen W_M ∧ Φ z ∈ W_M ∧ W_M = Φ '' V_euc ∧
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ invM (Φ z) ∧
      (∀ x ∈ V_euc, invM (Φ x) = x) := by
    intro z hzW
    let c := chartAt Euc4 (Φ z)
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (Φ z)
    have hsrc : Φ z ∈ c.source := mem_chart_source Euc4 (Φ z)
    let Ω : Set Euc4 := W ∩ Φ ⁻¹' c.source
    have hΩ_open : IsOpen Ω := hΦ_sm.continuousOn.isOpen_inter_preimage hW c.open_source
    have hzΩ : z ∈ Ω := ⟨hzW, hsrc⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (c ∘ Φ) Ω :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hc_max).comp (hΦ_sm.mono Set.inter_subset_left) (fun _ hx => hx.2))
    have hcomp_at : ContDiffAt ℝ ∞ (c ∘ Φ) z := hcomp_cd.contDiffAt (hΩ_open.mem_nhds hzΩ)
    let L : Euc4 ≃L[ℝ] Euc4 := cleOfBijective4D (fderiv ℝ (c ∘ Φ) z) (hΦ_bij z hzW)
    have hfd : HasFDerivAt (c ∘ Φ) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (c ∘ Φ) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_at.toOpenPartialHomeomorph (c ∘ Φ) hfd (by simp)
    have hz_ph : z ∈ ph.source := hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
    let V_euc : Set Euc4 := ph.source ∩ Ω
    have hV_open : IsOpen V_euc := ph.open_source.inter hΩ_open
    have hzV : z ∈ V_euc := ⟨hz_ph, hzΩ⟩
    have hV_sub : V_euc ⊆ W := fun _ hx => hx.2.1
    have hphV_open : IsOpen (ph '' V_euc) := ph.isOpen_image_of_subset_source hV_open Set.inter_subset_left
    let W_M : Set M := c.source ∩ c ⁻¹' (ph '' V_euc)
    have hWM_open : IsOpen W_M := c.continuousOn.isOpen_inter_preimage c.open_source hphV_open
    have hph_coe : ∀ x, ph x = c (Φ x) := fun x => congrFun (hcomp_at.toOpenPartialHomeomorph_coe hfd (by simp)) x
    have hWM_eq : W_M = Φ '' V_euc := by
      ext y; constructor
      · rintro ⟨hy_src, x, hxV, hx_eq⟩
        rw [hph_coe x] at hx_eq
        exact ⟨x, hxV, c.injOn hxV.2.2 hy_src hx_eq⟩
      · rintro ⟨x, hxV, rfl⟩
        exact ⟨hxV.2.2, x, hxV, hph_coe x⟩
    have hsymm_at : ContDiffAt ℝ ∞ ph.symm (c (Φ z)) := by
      rw [← hph_coe z]
      exact hcomp_at.to_localInverse hfd (by simp)
    have hinvM_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ph.symm ∘ c) (Φ z) :=
      hsymm_at.contMDiffAt.comp (Φ z) ((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hsrc))
    exact ⟨V_euc, W_M, ph.symm ∘ c, hV_open, hzV, hV_sub, hWM_open, hWM_eq ▸ ⟨z, hzV, rfl⟩, hWM_eq,
      hinvM_at, fun x hxV => by change ph.symm (c (Φ x)) = x; rw [← hph_coe x]; exact ph.left_inv hxV.1⟩
  have hopen : IsOpen (Φ '' W) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨V_euc, W_M, _, _, _, hVW, hWM_open, hΦzW, hWM_eq, _, _⟩ := hloc z hz
    exact Filter.mem_of_superset (hWM_open.mem_nhds hΦzW) (hWM_eq ▸ Set.image_mono hVW)
  have hinv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv (Φ '' W) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨V_euc, W_M, invM, _, _, hVW, hWM_open, hΦzW, hWM_eq, hinvM_at, hinvM_eq⟩ := hloc z hz
    have hev : Φ_inv =ᶠ[𝓝 (Φ z)] invM := by
      filter_upwards [hWM_open.mem_nhds hΦzW] with w hw
      rw [hWM_eq] at hw
      rcases hw with ⟨x, hxV, rfl⟩
      rw [hleft x (hVW hxV), hinvM_eq x hxV]
    exact (hinvM_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  exact ⟨Φ_inv, hopen, hinv_sm, hleft, hright, hmemW⟩

private lemma whitney_corner_collar_chart_4d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f_A f_B : Euc4 → M}
    (hfA_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_A
      {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀})
    (hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B
      {z : Euc4 | |z 0| < δ₀ ∧ |z 1| < 1 + δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀})
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (p₀ : M)
    (hpA : f_A (WithLp.toLp 2 ![sgn, (0 : ℝ), 0, 0]) = p₀)
    (hpB : f_B (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]) = p₀)
    (htr_sign : manifoldTransverseSign4D orient
      (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]))
      (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]))
      (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn]) =
      if 0 < sgn then 1 else -1) :
    let cA : Euc 2 → M := fun p => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
    let cB : Euc 2 → M := fun q => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])
    let e₀ := chartAt Euc4 p₀
    let H₀ : Euc4 → Euc4 := fun u =>
      e₀ (cA (WithLp.toLp 2 ![sgn * Real.sqrt (1 - u 0), u 1])) +
      e₀ (cB (WithLp.toLp 2 ![u 3, sgn * Real.sqrt (1 - u 2)])) -
      e₀ p₀
    let Φ₀ : Euc4 → M := fun x => e₀.symm (H₀ (parabToHalfTransv x))
    let q₀ : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]
    ∃ r > 0, r < δ₀ / 2 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ (Metric.ball q₀ r) ∧
      (∀ x ∈ Metric.ball q₀ r, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ x) ∘ Φ₀) x)) ∧
      (∀ x ∈ Metric.ball q₀ r, immersionOrientSign orient Φ₀ x = 1) ∧
      (∀ s t : ℝ, parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.ball q₀ r →
        Φ₀ (parabSheetF (WithLp.toLp 2 ![s, t])) = cA (WithLp.toLp 2 ![s, t])) ∧
      (∀ t s : ℝ, parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.ball q₀ r →
        Φ₀ (parabSheetG (WithLp.toLp 2 ![t, s])) = cB (WithLp.toLp 2 ![t, s])) := by
  let V_A : Set Euc4 := {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
  let V_B : Set Euc4 := {z : Euc4 | |z 0| < δ₀ ∧ |z 1| < 1 + δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
  have hVA_open : IsOpen V_A := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt (hp 0).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  have hVB_open : IsOpen V_B := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt (hp 0).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  let cA : Euc 2 → M := fun p => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
  let cB : Euc 2 → M := fun q => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])
  let e₀ := chartAt Euc4 p₀
  let H₀ : Euc4 → Euc4 := fun u =>
    e₀ (cA (WithLp.toLp 2 ![sgn * Real.sqrt (1 - u 0), u 1])) +
    e₀ (cB (WithLp.toLp 2 ![u 3, sgn * Real.sqrt (1 - u 2)])) -
    e₀ p₀
  let Φ₀ : Euc4 → M := fun x => e₀.symm (H₀ (parabToHalfTransv x))
  let q₀ : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hpth0 : parabToHalfTransv q₀ = 0 := by
    ext i; fin_cases i <;> simp [parabToHalfTransv, q₀, hsgn_sq]
  have hH₀_0 : H₀ 0 = e₀ p₀ := by
    dsimp only [H₀]; simp only [PiLp.zero_apply, sub_zero, Real.sqrt_one, mul_one]
    change e₀ (f_A (WithLp.toLp 2 ![sgn, (0 : ℝ), 0, 0])) +
      e₀ (f_B (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0])) - e₀ p₀ = e₀ p₀
    rw [hpA, hpB, add_sub_cancel_right]
  let inc24 : Euc 2 → Euc4 := fun p => WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]
  have hinc24 : ContDiff ℝ ∞ inc24 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff;
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const; exact contDiff_const])
  let U_A2 : Set (Euc 2) := inc24 ⁻¹' V_A
  let U_B2 : Set (Euc 2) := inc24 ⁻¹' V_B
  have hUA2_open : IsOpen U_A2 := hVA_open.preimage hinc24.continuous
  have hUB2_open : IsOpen U_B2 := hVB_open.preimage hinc24.continuous
  have hcA_on : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cA U_A2 :=
    hfA_sm.comp hinc24.contMDiff.contMDiffOn (fun _ hp => hp)
  have hcB_on : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cB U_B2 :=
    hfB_sm.comp hinc24.contMDiff.contMDiffOn (fun _ hq => hq)
  let U_Asrc : Set (Euc 2) := U_A2 ∩ cA ⁻¹' e₀.source
  let U_Bsrc : Set (Euc 2) := U_B2 ∩ cB ⁻¹' e₀.source
  have hUAsrc_open : IsOpen U_Asrc := hcA_on.continuousOn.isOpen_inter_preimage hUA2_open e₀.open_source
  have hUBsrc_open : IsOpen U_Bsrc := hcB_on.continuousOn.isOpen_inter_preimage hUB2_open e₀.open_source
  have heA_on : ContDiffOn ℝ ∞ (e₀ ∘ cA) U_Asrc :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀)).comp
        (hcA_on.mono Set.inter_subset_left) Set.inter_subset_right)
  have heB_on : ContDiffOn ℝ ∞ (e₀ ∘ cB) U_Bsrc :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀)).comp
        (hcB_on.mono Set.inter_subset_left) Set.inter_subset_right)
  have hptA_mem : (WithLp.toLp 2 ![sgn, (0 : ℝ)] : Euc 2) ∈ U_Asrc :=
    ⟨by simp [U_A2, inc24, V_A, hsgn_abs, hδ₀], by change f_A (WithLp.toLp 2 ![sgn, (0 : ℝ), 0, 0]) ∈ e₀.source; rw [hpA]; exact mem_chart_source Euc4 p₀⟩
  have hptB_mem : (WithLp.toLp 2 ![(0 : ℝ), sgn] : Euc 2) ∈ U_Bsrc :=
    ⟨by simp [U_B2, inc24, V_B, hsgn_abs, hδ₀], by change f_B (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]) ∈ e₀.source; rw [hpB]; exact mem_chart_source Euc4 p₀⟩
  have hcA_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cA (WithLp.toLp 2 ![sgn, (0 : ℝ)]) :=
    hcA_on.contMDiffAt (hUA2_open.mem_nhds hptA_mem.1)
  have hcB_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cB (WithLp.toLp 2 ![(0 : ℝ), sgn]) :=
    hcB_on.contMDiffAt (hUB2_open.mem_nhds hptB_mem.1)
  let gA_map : Euc4 → Euc 2 := fun u => WithLp.toLp 2 ![sgn * Real.sqrt (1 - u 0), u 1]
  let gB_map : Euc4 → Euc 2 := fun u => WithLp.toLp 2 ![u 3, sgn * Real.sqrt (1 - u 2)]
  let W_dom : Set Euc4 := {u : Euc4 | u 0 < 1 ∧ u 2 < 1}
  have hWdom_open : IsOpen W_dom :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)
  have hgA_on : ContDiffOn ℝ ∞ gA_map W_dom := by
    have hp : ∀ k : Fin 4, ContDiffOn ℝ ∞ (fun u : Euc4 => u k) W_dom :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    have hsq0 : ContDiffOn ℝ ∞ (fun u : Euc4 => Real.sqrt (1 - u 0)) W_dom :=
      (contDiffOn_const.sub (hp 0)).sqrt fun u hu => by linarith [hu.1]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k <;> [exact contDiffOn_const.mul hsq0; exact hp 1])
  have hgB_on : ContDiffOn ℝ ∞ gB_map W_dom := by
    have hp : ∀ k : Fin 4, ContDiffOn ℝ ∞ (fun u : Euc4 => u k) W_dom :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    have hsq2 : ContDiffOn ℝ ∞ (fun u : Euc4 => Real.sqrt (1 - u 2)) W_dom :=
      (contDiffOn_const.sub (hp 2)).sqrt fun u hu => by linarith [hu.2]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k <;> [exact hp 3; exact contDiffOn_const.mul hsq2])
  let W_H : Set Euc4 := (W_dom ∩ gA_map ⁻¹' U_Asrc) ∩ gB_map ⁻¹' U_Bsrc
  have hWH_open : IsOpen W_H := by
    have h1 : IsOpen (W_dom ∩ gA_map ⁻¹' U_Asrc) := hgA_on.continuousOn.isOpen_inter_preimage hWdom_open hUAsrc_open
    exact (hgB_on.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage h1 hUBsrc_open
  have h0_WH : (0 : Euc4) ∈ W_H := by
    refine ⟨⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩
    · have : gA_map 0 = WithLp.toLp 2 ![sgn, (0 : ℝ)] := by ext i; fin_cases i <;> simp [gA_map]
      simpa [this] using hptA_mem
    · have : gB_map 0 = WithLp.toLp 2 ![(0 : ℝ), sgn] := by ext i; fin_cases i <;> simp [gB_map]
      simpa [this] using hptB_mem
  have hH₀_on : ContDiffOn ℝ ∞ H₀ W_H :=
    ((heA_on.comp (hgA_on.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        (fun _ hu => hu.1.2)).add
      (heB_on.comp (hgB_on.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        (fun _ hu => hu.2))).sub contDiffOn_const
  let Ψ₀ : Euc4 → Euc4 := fun x => H₀ (parabToHalfTransv x)
  let W_Ψ : Set Euc4 := parabToHalfTransv ⁻¹' W_H
  have hWΨ_open : IsOpen W_Ψ := hWH_open.preimage parabToHalfTransv_contDiff.continuous
  have hq₀_WΨ : q₀ ∈ W_Ψ := by change parabToHalfTransv q₀ ∈ W_H; rw [hpth0]; exact h0_WH
  have hΨ₀_on : ContDiffOn ℝ ∞ Ψ₀ W_Ψ := hH₀_on.comp parabToHalfTransv_contDiff.contDiffOn (fun _ hx => hx)
  have hΨ₀_sm : ContDiffAt ℝ ∞ Ψ₀ q₀ := hΨ₀_on.contDiffAt (hWΨ_open.mem_nhds hq₀_WΨ)
  have hΨ_F : ∀ s t : ℝ, 0 < sgn * s → Ψ₀ (parabSheetF (WithLp.toLp 2 ![s, t])) = e₀ (cA (WithLp.toLp 2 ![s, t])) := by
    intro s t hs_pos
    dsimp only [Ψ₀, H₀]; rw [parabToHalfTransv_parabSheetF]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_sub_cancel, sub_zero,
      Real.sqrt_one, mul_one]
    have hsq : sgn * Real.sqrt (s ^ 2) = s := by
      rw [Real.sqrt_sq_eq_abs]
      rcases hsgn with rfl | rfl
      · rw [one_mul] at hs_pos ⊢; exact abs_of_pos hs_pos
      · have hs_neg : s < 0 := by linarith
        rw [abs_of_neg hs_neg]; ring
    rw [hsq]
    change e₀ (cA (WithLp.toLp 2 ![s, t])) + e₀ (f_B (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0])) - e₀ p₀ = _
    rw [hpB, add_sub_cancel_right]
  have hΨ_G : ∀ t s : ℝ, 0 < sgn * s → Ψ₀ (parabSheetG (WithLp.toLp 2 ![t, s])) = e₀ (cB (WithLp.toLp 2 ![t, s])) := by
    intro t s hs_pos
    dsimp only [Ψ₀, H₀]; rw [parabToHalfTransv_parabSheetG]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_sub_cancel, sub_zero,
      Real.sqrt_one, mul_one]
    have hsq : sgn * Real.sqrt (s ^ 2) = s := by
      rw [Real.sqrt_sq_eq_abs]
      rcases hsgn with rfl | rfl
      · rw [one_mul] at hs_pos ⊢; exact abs_of_pos hs_pos
      · have hs_neg : s < 0 := by linarith
        rw [abs_of_neg hs_neg]; ring
    rw [hsq]
    change e₀ (f_A (WithLp.toLp 2 ![sgn, (0 : ℝ), 0, 0])) + e₀ (cB (WithLp.toLp 2 ![t, s])) - e₀ p₀ = _
    rw [hpA, add_sub_cancel_left]
  have hΨ_chain : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₀ ∘ cA) (e₀ ∘ cB)
      (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn]) =
      (fderiv ℝ Ψ₀ q₀).comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) parabSheetF parabSheetG
        (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn])) := by
    have hF0 : parabSheetF (WithLp.toLp 2 ![sgn, (0 : ℝ)]) = q₀ := by
      ext i; fin_cases i <;> simp [parabSheetF, q₀, hsgn_sq]
    have hG0 : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), sgn]) = q₀ := by
      ext i; fin_cases i <;> simp [parabSheetG, q₀, hsgn_sq]
    have hF_ev : (e₀ ∘ cA) =ᶠ[𝓝 (WithLp.toLp 2 ![sgn, (0 : ℝ)])] (Ψ₀ ∘ parabSheetF) := by
      have hopen : IsOpen {p : Euc 2 | 0 < sgn * p 0} :=
        isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      filter_upwards [hopen.mem_nhds (by change 0 < sgn * sgn; nlinarith [hsgn_sq])] with p hp
      exact (hΨ_F (p 0) (p 1) hp).symm
    have hG_ev : (e₀ ∘ cB) =ᶠ[𝓝 (WithLp.toLp 2 ![(0 : ℝ), sgn])] (Ψ₀ ∘ parabSheetG) := by
      have hopen : IsOpen {q : Euc 2 | 0 < sgn * q 1} :=
        isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      filter_upwards [hopen.mem_nhds (by change 0 < sgn * sgn; nlinarith [hsgn_sq])] with q hq
      exact (hΨ_G (q 0) (q 1) hq).symm
    have hfdF : fderiv ℝ (e₀ ∘ cA) (WithLp.toLp 2 ![sgn, (0 : ℝ)]) =
        (fderiv ℝ Ψ₀ q₀).comp (fderiv ℝ parabSheetF (WithLp.toLp 2 ![sgn, (0 : ℝ)])) := by
      rw [hF_ev.fderiv_eq]
      have hd1 := hΨ₀_sm.differentiableAt (by simp); rw [← hF0] at hd1
      have hd2 := parabSheetF_contDiff.differentiable (by simp) (WithLp.toLp 2 ![sgn, (0 : ℝ)])
      have hc := (hd1.hasFDerivAt.comp _ hd2.hasFDerivAt).fderiv
      rwa [hF0] at hc
    have hfdG : fderiv ℝ (e₀ ∘ cB) (WithLp.toLp 2 ![(0 : ℝ), sgn]) =
        (fderiv ℝ Ψ₀ q₀).comp (fderiv ℝ parabSheetG (WithLp.toLp 2 ![(0 : ℝ), sgn])) := by
      rw [hG_ev.fderiv_eq]
      have hd1 := hΨ₀_sm.differentiableAt (by simp); rw [← hG0] at hd1
      have hd2 := parabSheetG_contDiff.differentiable (by simp) (WithLp.toLp 2 ![(0 : ℝ), sgn])
      have hc := (hd1.hasFDerivAt.comp _ hd2.hasFDerivAt).fderiv
      rwa [hG0] at hc
    apply ContinuousLinearMap.ext; intro w
    simp [transverseDiffMap, hfdF, hfdG]
  have hdet_mul := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hΨ_chain
  rw [show ((fderiv ℝ Ψ₀ q₀).comp _).toLinearMap =
    (fderiv ℝ Ψ₀ q₀).toLinearMap.comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) parabSheetF parabSheetG
      (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn])).toLinearMap from rfl,
    LinearMap.det_comp] at hdet_mul
  have hparab_sign := transverseSign_parabSheetF_parabSheetG sgn
  have hAB_sign : orient.chartSign e₀ p₀ *
      transverseSign (show 2 + 2 = 4 by norm_num) (e₀ ∘ cA) (e₀ ∘ cB)
        (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn]) =
      if 0 < sgn then 1 else -1 := by
    unfold manifoldTransverseSign4D at htr_sign; simpa [e₀, cA, cB, hpA] using htr_sign
  have hcs_pm := orient.chartSign_eq_pm_one e₀ (IsManifold.chart_mem_maximalAtlas p₀) p₀ (mem_chart_source Euc4 p₀)
  have hdetΨ_sign : orient.chartSign e₀ p₀ *
      (if 0 < LinearMap.det (fderiv ℝ Ψ₀ q₀).toLinearMap then 1 else -1) = 1 ∧
      LinearMap.det (fderiv ℝ Ψ₀ q₀).toLinearMap ≠ 0 := by
    have hts_AB : transverseSign (show 2 + 2 = 4 by norm_num) (e₀ ∘ cA) (e₀ ∘ cB)
        (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn]) =
        orient.chartSign e₀ p₀ * (if 0 < sgn then 1 else -1) := by
      rcases hcs_pm with h | h <;> rw [h] at hAB_sign ⊢ <;> omega
    have hts_P : transverseSign (show 2 + 2 = 4 by norm_num) parabSheetF parabSheetG
        (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn]) =
        if 0 < sgn then 1 else -1 := by
      rw [hparab_sign]; rcases hsgn with rfl | rfl <;> norm_num
    set dAB := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₀ ∘ cA) (e₀ ∘ cB)
      (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn])).toLinearMap
    set dΨ := LinearMap.det (fderiv ℝ Ψ₀ q₀).toLinearMap
    set dP := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) parabSheetF parabSheetG
      (WithLp.toLp 2 ![sgn, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), sgn])).toLinearMap
    have hts_pos : ∀ {d : ℝ}, (if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) = 1 → 0 < d := fun {d} h => by
      by_contra hle; rw [ite_eq_right hle] at h
      by_cases hlt : d < 0
      · rw [ite_eq_left hlt] at h; omega
      · rw [ite_eq_right hlt] at h; omega
    have hts_neg : ∀ {d : ℝ}, (if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) = -1 → d < 0 := fun {d} h => by
      by_contra hge
      by_cases hgt : 0 < d
      · rw [ite_eq_left hgt] at h; omega
      · rw [ite_eq_right hgt, ite_eq_right hge] at h; omega
    have hts_P' : (if 0 < dP then (1 : ℤ) else if dP < 0 then -1 else 0) = if 0 < sgn then 1 else -1 := hts_P
    have hts_AB' : (if 0 < dAB then (1 : ℤ) else if dAB < 0 then -1 else 0) =
        orient.chartSign e₀ p₀ * (if 0 < sgn then 1 else -1) := hts_AB
    have hite1 : (if (0 : ℝ) < 1 then (1 : ℤ) else -1) = 1 := by norm_num
    have hitem1 : (if (0 : ℝ) < -1 then (1 : ℤ) else -1) = -1 := by norm_num
    rcases hcs_pm with hc1 | hcm1 <;> rcases hsgn with rfl | rfl
    · rw [hite1] at hts_P' hts_AB'; rw [hc1, one_mul] at hts_AB'
      have hP : 0 < dP := hts_pos hts_P'
      have hAB : 0 < dAB := hts_pos hts_AB'
      have hΨp : 0 < dΨ := by nlinarith only [hdet_mul, hP, hAB]
      exact ⟨by simp [hc1, hΨp], hΨp.ne'⟩
    · rw [hitem1] at hts_P' hts_AB'; rw [hc1, one_mul] at hts_AB'
      have hP : dP < 0 := hts_neg hts_P'
      have hAB : dAB < 0 := hts_neg hts_AB'
      have hΨp : 0 < dΨ := by nlinarith only [hdet_mul, hP, hAB]
      exact ⟨by simp [hc1, hΨp], hΨp.ne'⟩
    · rw [hite1] at hts_P' hts_AB'; rw [hcm1, mul_one] at hts_AB'
      have hP : 0 < dP := hts_pos hts_P'
      have hAB : dAB < 0 := hts_neg hts_AB'
      have hΨn : dΨ < 0 := by nlinarith only [hdet_mul, hP, hAB]
      exact ⟨by simp [hcm1, not_lt_of_gt hΨn], hΨn.ne⟩
    · rw [hitem1] at hts_P' hts_AB'; rw [hcm1, neg_one_mul, neg_neg] at hts_AB'
      have hP : dP < 0 := hts_neg hts_P'
      have hAB : 0 < dAB := hts_pos hts_AB'
      have hΨn : dΨ < 0 := by nlinarith only [hdet_mul, hP, hAB]
      exact ⟨by simp [hcm1, not_lt_of_gt hΨn], hΨn.ne⟩
  have hev_all : ∀ᶠ x in 𝓝 q₀,
      x ∈ W_Ψ ∧
      Ψ₀ x ∈ e₀.target ∧
      LinearMap.det (fderiv ℝ Ψ₀ x).toLinearMap ≠ 0 ∧
      0 < sgn * x 1 ∧
      cA (WithLp.toLp 2 ![x 1, x 3]) ∈ e₀.source ∧
      cB (WithLp.toLp 2 ![x 0, x 1]) ∈ e₀.source := by
    have h1 : ∀ᶠ x in 𝓝 q₀, x ∈ W_Ψ := hWΨ_open.mem_nhds hq₀_WΨ
    have h2 : ∀ᶠ x in 𝓝 q₀, Ψ₀ x ∈ e₀.target :=
      hΨ₀_sm.continuousAt.preimage_mem_nhds (e₀.open_target.mem_nhds (by
        change H₀ (parabToHalfTransv q₀) ∈ e₀.target
        rw [hpth0, hH₀_0]; exact e₀.map_source (mem_chart_source Euc4 p₀)))
    have h3 : ∀ᶠ x in 𝓝 q₀, LinearMap.det (fderiv ℝ Ψ₀ x).toLinearMap ≠ 0 :=
      (continuousAt_det_fderiv4D hΨ₀_sm).eventually (isOpen_ne.mem_nhds hdetΨ_sign.2)
    have h4 : ∀ᶠ x in 𝓝 q₀, 0 < sgn * x 1 :=
      (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)).mem_nhds
        (by change 0 < sgn * sgn; nlinarith [hsgn_sq])
    have h5 : ∀ᶠ x in 𝓝 q₀, cA (WithLp.toLp 2 ![x 1, x 3]) ∈ e₀.source := by
      have hproj : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 1, x 3] : Euc 2)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous;
            exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous])
      have hq : (WithLp.toLp 2 ![q₀ 1, q₀ 3] : Euc 2) = WithLp.toLp 2 ![sgn, (0 : ℝ)] := by
        ext i; fin_cases i <;> simp [q₀]
      have hca_cont : ContinuousAt (fun x : Euc4 => cA (WithLp.toLp 2 ![x 1, x 3])) q₀ :=
        ContinuousAt.comp (g := cA) (f := fun x : Euc4 => (WithLp.toLp 2 ![x 1, x 3] : Euc 2))
          (hq.symm ▸ hcA_md.continuousAt) hproj.continuousAt
      exact hca_cont.preimage_mem_nhds (e₀.open_source.mem_nhds (by
        rw [hq]; change f_A (WithLp.toLp 2 ![sgn, (0 : ℝ), 0, 0]) ∈ e₀.source; rw [hpA]; exact mem_chart_source Euc4 p₀))
    have h6 : ∀ᶠ x in 𝓝 q₀, cB (WithLp.toLp 2 ![x 0, x 1]) ∈ e₀.source := by
      have hproj : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 0, x 1] : Euc 2)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous;
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous])
      have hq : (WithLp.toLp 2 ![q₀ 0, q₀ 1] : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), sgn] := by
        ext i; fin_cases i <;> simp [q₀]
      have hcb_cont : ContinuousAt (fun x : Euc4 => cB (WithLp.toLp 2 ![x 0, x 1])) q₀ :=
        ContinuousAt.comp (g := cB) (f := fun x : Euc4 => (WithLp.toLp 2 ![x 0, x 1] : Euc 2))
          (hq.symm ▸ hcB_md.continuousAt) hproj.continuousAt
      exact hcb_cont.preimage_mem_nhds (e₀.open_source.mem_nhds (by
        rw [hq]; change f_B (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]) ∈ e₀.source; rw [hpB]; exact mem_chart_source Euc4 p₀))
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev_all
  let r : ℝ := min (r₁ / 2) (δ₀ / 4)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (by linarith)
  have hr_lt : r < δ₀ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hball_prop : ∀ x ∈ Metric.ball q₀ r,
      x ∈ W_Ψ ∧ Ψ₀ x ∈ e₀.target ∧ LinearMap.det (fderiv ℝ Ψ₀ x).toLinearMap ≠ 0 ∧
      0 < sgn * x 1 ∧ cA (WithLp.toLp 2 ![x 1, x 3]) ∈ e₀.source ∧ cB (WithLp.toLp 2 ![x 0, x 1]) ∈ e₀.source :=
    fun x hx => hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp hx) (le_trans (min_le_left _ _) (half_le_self hr₁_pos.le)))
  have hΦ₀_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ (Metric.ball q₀ r) := fun x hx => by
    have hsym : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (Ψ₀ x) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀)).contMDiffAt
        (e₀.open_target.mem_nhds (hball_prop x hx).2.1)
    exact (hsym.comp x (hΨ₀_on.contDiffAt (hWΨ_open.mem_nhds (hball_prop x hx).1)).contMDiffAt).contMDiffWithinAt
  have hΦ₀_bij : ∀ x ∈ Metric.ball q₀ r, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ x) ∘ Φ₀) x) := fun x hx => by
    have hev_e : (e₀ ∘ Φ₀) =ᶠ[𝓝 x] Ψ₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun w hw => e₀.right_inv (hball_prop w hw).2.1
    have hbij_e₀ : Function.Bijective (fderiv ℝ (e₀ ∘ Φ₀) x) := by
      rw [hev_e.fderiv_eq]
      exact bijective_of_det_ne_zero4D (hball_prop x hx).2.2.1
    exact (bijective_fderiv_iff_chart_4d (hΦ₀_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hx))
      (IsManifold.chart_mem_maximalAtlas p₀) (e₀.map_target (hball_prop x hx).2.1)).mpr hbij_e₀
  have hΦ₀_sign : ∀ x ∈ Metric.ball q₀ r, immersionOrientSign orient Φ₀ x = 1 := by
    have hlc := immersionOrientSign_locallyConstant orient Metric.isOpen_ball hΦ₀_sm hΦ₀_bij
    have : PreconnectedSpace (Metric.ball q₀ r) := Subtype.preconnectedSpace (convex_ball q₀ r).isPreconnected
    intro x hx
    have hEq : immersionOrientSign orient Φ₀ x = immersionOrientSign orient Φ₀ q₀ :=
      congrFun (hlc.eq_const ⟨q₀, Metric.mem_ball_self hr_pos⟩) ⟨x, hx⟩
    rw [hEq]
    have hΦ₀_q₀ : Φ₀ q₀ = p₀ := by
      change e₀.symm (H₀ (parabToHalfTransv q₀)) = p₀
      rw [hpth0, hH₀_0]; exact e₀.left_inv (mem_chart_source Euc4 p₀)
    have hev_e : (e₀ ∘ Φ₀) =ᶠ[𝓝 q₀] Ψ₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)) fun w hw =>
        e₀.right_inv (hball_prop w hw).2.1
    rw [immersionOrientSign_eq_any_chart orient Metric.isOpen_ball hΦ₀_sm (Metric.mem_ball_self hr_pos)
      (hΦ₀_bij q₀ (Metric.mem_ball_self hr_pos)) (IsManifold.chart_mem_maximalAtlas p₀)
      (hΦ₀_q₀.symm ▸ mem_chart_source Euc4 p₀), hΦ₀_q₀, hev_e.fderiv_eq]
    exact hdetΨ_sign.1
  refine ⟨r, hr_pos, hr_lt, hΦ₀_sm, hΦ₀_bij, hΦ₀_sign, ?_, ?_⟩
  · intro s t hmem
    have hp := hball_prop _ hmem
    change e₀.symm (Ψ₀ (parabSheetF (WithLp.toLp 2 ![s, t]))) = cA (WithLp.toLp 2 ![s, t])
    rw [hΨ_F s t hp.2.2.2.1]
    have hsrc : cA (WithLp.toLp 2 ![s, t]) ∈ e₀.source := by simpa [parabSheetF] using hp.2.2.2.2.1
    exact e₀.left_inv hsrc
  · intro t s hmem
    have hp := hball_prop _ hmem
    change e₀.symm (Ψ₀ (parabSheetG (WithLp.toLp 2 ![t, s]))) = cB (WithLp.toLp 2 ![t, s])
    rw [hΨ_G t s hp.2.2.2.1]
    have hsrc : cB (WithLp.toLp 2 ![t, s]) ∈ e₀.source := by simpa [parabSheetG] using hp.2.2.2.2.2
    exact e₀.left_inv hsrc

private lemma whitney_strip_bridge_collar_chart_4d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {δ₀ r₀ : ℝ} (hδ₀ : 0 < δ₀) (hr₀_pos : 0 < r₀) (hr₀_le_8 : r₀ ≤ 1 / 8)
    {Φ_pos Φ_neg : Euc4 → M}
    (hΦpos_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pos (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀))
    (hΦpos_bij : ∀ x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pos x) ∘ Φ_pos) x))
    (hΦpos_sign : ∀ x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀, immersionOrientSign orient Φ_pos x = 1)
    (hΦneg_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_neg (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀))
    (hΦneg_bij : ∀ x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_neg x) ∘ Φ_neg) x))
    (hΦneg_sign : ∀ x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀, immersionOrientSign orient Φ_neg x = 1)
    (g : Euc4 → M) (toP fromP : Euc4 → Euc4)
    (hg_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g
      {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀})
    (hg_bij : ∀ z ∈ {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (g z) ∘ g) z))
    (hg_inj_seg : Set.InjOn g {z : Euc4 | z 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0})
    (hg_sign : ∀ z ∈ {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀},
      immersionOrientSign orient g z = 1)
    (htoP_sm : ContDiff ℝ ∞ toP) (hfromP_sm : ContDiff ℝ ∞ fromP)
    (hinv1 : ∀ z, fromP (toP z) = z) (hinv2 : ∀ x, toP (fromP x) = x)
    (htoP_det : ∀ z, 0 < LinearMap.det (fderiv ℝ toP z).toLinearMap)
    (hcore_pos : ∀ s t : ℝ, s ∈ Set.Icc (1 - r₀ / 4) (1 - (r₀ / 16) / 2) → |t| < r₀ / 16 →
      toP (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀ ∧
      Φ_pos (toP (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) = g (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hcore_neg : ∀ s t : ℝ, s ∈ Set.Icc (-1 + (r₀ / 16) / 2) (-1 + r₀ / 4) → |t| < r₀ / 16 →
      toP (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀ ∧
      Φ_neg (toP (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) = g (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) :
    let r₁ : ℝ := r₀ / 16
    let r₂ : ℝ := r₀ / 4
    ∃ (δ_s ρ_s : ℝ) (Φ_strip : Euc4 → M),
      0 < δ_s ∧ δ_s < (r₂ - r₁) / 4 ∧ 0 < ρ_s ∧ ρ_s < r₀ / 16 ∧
      let W_s : Set Euc4 := {x : Euc4 | (fromP x) 0 ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) ∧
        |(fromP x) 1| < ρ_s ∧ |(fromP x) 2| < ρ_s ∧ |(fromP x) 3| < ρ_s}
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_strip W_s ∧
      (∀ s t : ℝ, s ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) → |t| < ρ_s →
        Φ_strip (toP (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) = g (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ x ∈ W_s, (fromP x) 0 < -1 + r₁ + δ_s → Φ_strip x = Φ_neg x) ∧
      (∀ x ∈ W_s, 1 - r₁ - δ_s < (fromP x) 0 → Φ_strip x = Φ_pos x) ∧
      (∀ x ∈ W_s, (fromP x) 0 ∈ Set.Icc (-1 + r₁) (1 - r₁) →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_strip x) ∘ Φ_strip) x)) := by
  classical
  let V_A : Set Euc4 := {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
  have hVA_open : IsOpen V_A := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt (hp 0).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hK_seg_cpt : IsCompact K_seg := by
    have hEq : K_seg = (fun s : ℝ => (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4)) '' Set.Icc (-1 : ℝ) 1 := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩; exact ⟨z 0, h0, by ext i; fin_cases i <;> simp [h1, h2, h3]⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
    rw [hEq]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
  let r₁ : ℝ := r₀ / 16
  let r₂ : ℝ := r₀ / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < 1 / 2 := by dsimp [r₂]; linarith [hr₀_le_8]
  have hK_sub_VA : K_seg ⊆ V_A := by
    rintro z ⟨h0, h1, h2, h3⟩
    refine ⟨?_, by simp [h1, hδ₀], by simp [h2, hδ₀], by simp [h3, hδ₀]⟩
    have : |z 0| ≤ 1 := abs_le.mpr h0; linarith
  obtain ⟨ρ_g, hρg_pos, hρg_sub, hρg_inj⟩ :=
    exists_open_nhds_injOn_of_compact_immersion hK_seg_cpt hVA_open hK_sub_VA hg_sm hg_bij hg_inj_seg
  let W_g : Set Euc4 := Metric.thickening ρ_g K_seg
  obtain ⟨g_inv, hg_open_img, hginv_sm, hginv_left, hginv_right, hginv_mem⟩ :=
    exists_smooth_inverse_of_injOn_immersion Metric.isOpen_thickening (hg_sm.mono hρg_sub)
      (fun z hz => hg_bij z (hρg_sub hz)) hρg_inj
  have hrad_side : ∀ (a₀ b₀ : ℝ) (ha1 : -1 ≤ a₀) (hb1 : b₀ ≤ 1)
      (q₀ : Euc4) (Φ₀ : Euc4 → M)
      (hΦ₀_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ (Metric.ball q₀ r₀))
      (hcore : ∀ s ∈ Set.Icc a₀ b₀,
        toP (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) ∈ Metric.ball q₀ r₀ ∧
        Φ₀ (toP (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])) = g (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])),
      ∃ ρ > 0, ρ < min (r₀ / 16) (ρ_g / 2) ∧
        ∀ z : Euc4, z 0 ∈ Set.Ioo a₀ b₀ → |z 1| < ρ → |z 2| < ρ → |z 3| < ρ →
          toP z ∈ Metric.ball q₀ r₀ ∧ Φ₀ (toP z) ∈ g '' W_g := by
    intro a₀ b₀ ha1 hb1 q₀ Φ₀ hΦ₀_sm hcore
    let K_sub : Set Euc4 := (fun s : ℝ => (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4)) '' Set.Icc a₀ b₀
    have hKsub_cpt : IsCompact K_sub := isCompact_Icc.image ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
    let U₁ : Set Euc4 := toP ⁻¹' Metric.ball q₀ r₀
    have hU₁_open : IsOpen U₁ := Metric.isOpen_ball.preimage htoP_sm.continuous
    let U₂ : Set Euc4 := U₁ ∩ (Φ₀ ∘ toP) ⁻¹' (g '' W_g)
    have hU₂_open : IsOpen U₂ :=
      (hΦ₀_sm.continuousOn.comp htoP_sm.continuous.continuousOn (fun z hz => hz)).isOpen_inter_preimage
        hU₁_open hg_open_img
    have hKsub_U₂ : K_sub ⊆ U₂ := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨(hcore s hs).1, ?_⟩
      change Φ₀ (toP (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])) ∈ g '' W_g
      rw [(hcore s hs).2]
      exact ⟨_, Metric.self_subset_thickening hρg_pos K_seg
        ⟨⟨by simpa using le_trans ha1 hs.1, by simpa using le_trans hs.2 hb1⟩, rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨r_th, hr_th_pos, hr_th_sub⟩ := hKsub_cpt.exists_thickening_subset_open hU₂_open hKsub_U₂
    let ρ := min (min (r₀ / 32) (ρ_g / 4)) (r_th / 4)
    have hρ_pos : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    refine ⟨ρ, hρ_pos,
      lt_of_le_of_lt (min_le_left _ _) (lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))),
      fun z hz0 h1 h2 h3 => ?_⟩
    have hz_th : z ∈ Metric.thickening r_th K_sub := by
      rw [Metric.mem_thickening_iff]
      refine ⟨WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0], ⟨z 0, ⟨hz0.1.le, hz0.2.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖z - WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]‖ ^ 2 < r_th ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          sub_self, sub_zero, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add]
        have hρ_le : ρ ≤ r_th / 4 := min_le_right _ _
        have a1 : z 1 ^ 2 < ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
        have a2 : z 2 ^ 2 < ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
        have a3 : z 3 ^ 2 < ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
        have hρsq : ρ ^ 2 ≤ (r_th / 4) ^ 2 := by nlinarith [hρ_le, hρ_pos]
        nlinarith [a1, a2, a3, hρsq, hr_th_pos]
      nlinarith [norm_nonneg (z - WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]), hr_th_pos]
    exact hr_th_sub hz_th
  obtain ⟨ρ_neg, hρ_neg_pos, hρ_neg_lt, hρ_neg_spec⟩ := hrad_side (-1 + r₁ / 2) (-1 + r₂)
    (by linarith) (by linarith [hr₂_lt]) (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) Φ_neg
    hΦneg_sm (fun s hs => hcore_neg s 0 hs (by simp [hr₀_pos]))
  obtain ⟨ρ_pos, hρ_pos_pos, hρ_pos_lt, hρ_pos_spec⟩ := hrad_side (1 - r₂) (1 - r₁ / 2)
    (by linarith [hr₂_lt]) (by linarith) (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) Φ_pos
    hΦpos_sm (fun s hs => hcore_pos s 0 hs (by simp [hr₀_pos]))
  let ρ₀ : ℝ := min ρ_neg ρ_pos
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ_neg_pos hρ_pos_pos
  have hρ₀_lt_r : ρ₀ < r₀ / 16 := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hρ_neg_lt (min_le_left _ _))
  have hρ₀_lt_g : ρ₀ < ρ_g / 2 := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hρ_neg_lt (min_le_right _ _))
  let Q_neg : Euc4 → Euc4 := fun z => g_inv (Φ_neg (toP z))
  let Q_pos : Euc4 → Euc4 := fun z => g_inv (Φ_pos (toP z))
  let U_neg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀}
  let U_pos : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀}
  have hU_open : ∀ a b : ℝ, IsOpen {z : Euc4 | z 0 ∈ Set.Ioo a b ∧ |z 1| < ρ₀ ∧ |z 2| < ρ₀ ∧ |z 3| < ρ₀} := fun a b => by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_Ioo.preimage (hp 0)).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  have hQ_neg_sm : ContDiffOn ℝ ∞ Q_neg U_neg := by
    have hmd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Q_neg U_neg :=
      hginv_sm.comp (hΦneg_sm.comp htoP_sm.contMDiff.contMDiffOn
        fun z hz => (hρ_neg_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_left _ _))
          (lt_of_lt_of_le hz.2.2.1 (min_le_left _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_left _ _))).1)
        fun z hz => (hρ_neg_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_left _ _))
          (lt_of_lt_of_le hz.2.2.1 (min_le_left _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_left _ _))).2
    exact contMDiffOn_iff_contDiffOn.mp hmd
  have hQ_pos_sm : ContDiffOn ℝ ∞ Q_pos U_pos := by
    have hmd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Q_pos U_pos :=
      hginv_sm.comp (hΦpos_sm.comp htoP_sm.contMDiff.contMDiffOn
        fun z hz => (hρ_pos_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_right _ _))
          (lt_of_lt_of_le hz.2.2.1 (min_le_right _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_right _ _))).1)
        fun z hz => (hρ_pos_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_right _ _))
          (lt_of_lt_of_le hz.2.2.1 (min_le_right _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_right _ _))).2
    exact contMDiffOn_iff_contDiffOn.mp hmd
  have hmem_Wg : ∀ s t : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → |t| < ρ₀ →
      (WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) ∈ W_g := fun s t hs ht => by
    rw [Metric.mem_thickening_iff]
    refine ⟨WithLp.toLp 2 ![s, (0 : ℝ), 0, 0], ⟨hs, rfl, rfl, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) - WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm : ‖(WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) - WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]‖ = |t| := by
      nlinarith only [norm_nonneg ((WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) - WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]),
        abs_nonneg t, sq_abs t, hsq]
    rw [hnorm]; linarith [hρ₀_lt_g]
  have hQ_neg_core : ∀ s t, s ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂) → |t| < ρ₀ →
      Q_neg (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0] := fun s t hs ht => by
    dsimp only [Q_neg]
    rw [(hcore_neg s t ⟨hs.1.le, hs.2.le⟩ (lt_trans ht hρ₀_lt_r)).2]
    exact hginv_left _ (hmem_Wg s t ⟨by linarith [hs.1], by linarith [hs.2, hr₂_lt]⟩ ht)
  have hQ_pos_core : ∀ s t, s ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2) → |t| < ρ₀ →
      Q_pos (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![s, t, (0 : ℝ), 0] := fun s t hs ht => by
    dsimp only [Q_pos]
    rw [(hcore_pos s t ⟨hs.1.le, hs.2.le⟩ (lt_trans ht hρ₀_lt_r)).2]
    exact hginv_left _ (hmem_Wg s t ⟨by linarith [hs.1, hr₂_lt], by linarith [hs.2]⟩ ht)
  have hQ_det_pos : ∀ (U₀ : Set Euc4) (hU₀ : IsOpen U₀) (q₀ : Euc4) (Φ₀ : Euc4 → M) (Q₀ : Euc4 → Euc4)
      (hΦ₀_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ (Metric.ball q₀ r₀))
      (hΦ₀_bij : ∀ x ∈ Metric.ball q₀ r₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ x) ∘ Φ₀) x))
      (hΦ₀_sign : ∀ x ∈ Metric.ball q₀ r₀, immersionOrientSign orient Φ₀ x = 1)
      (hQ₀_sm : ContDiffOn ℝ ∞ Q₀ U₀)
      (hmaps_ball : ∀ z ∈ U₀, toP z ∈ Metric.ball q₀ r₀)
      (hmaps_Wg : ∀ z ∈ U₀, Q₀ z ∈ W_g ∧ g (Q₀ z) = Φ₀ (toP z)),
      ∀ z ∈ U₀, 0 < LinearMap.det (fderiv ℝ Q₀ z).toLinearMap := by
    intro U₀ hU₀ q₀ Φ₀ Q₀ hΦ₀_sm hΦ₀_bij hΦ₀_sign hQ₀_sm hmaps_ball hmaps_Wg z hz
    have hto_bij : Function.Bijective (fderiv ℝ toP z) := bijective_of_det_ne_zero4D (htoP_det z).ne'
    have hQ₀_bij : Function.Bijective (fderiv ℝ Q₀ z) := by
      let e := chartAt Euc4 (Φ₀ (toP z))
      have hev : (e ∘ (g ∘ Q₀)) =ᶠ[𝓝 z] (e ∘ (Φ₀ ∘ toP)) :=
        Filter.eventually_of_mem (hU₀.mem_nhds hz) fun w hw => by
          simp only [Function.comp_def, (hmaps_Wg w hw).2]
      have hg_da : DifferentiableAt ℝ (e ∘ g) (Q₀ z) := by
        have hgz : g (Q₀ z) = Φ₀ (toP z) := (hmaps_Wg z hz).2
        have hcd := contDiffAt_chart_comp_of_contMDiffAt
          (hg_sm.contMDiffAt (hVA_open.mem_nhds (hρg_sub (hmaps_Wg z hz).1)))
        simpa [e, hgz] using hcd.differentiableAt (by simp)
      have hQ_da : DifferentiableAt ℝ Q₀ z := (hQ₀_sm.contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
      have hΦ_da : DifferentiableAt ℝ (e ∘ Φ₀) (toP z) :=
        (contDiffAt_chart_comp_of_contMDiffAt
          (hΦ₀_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (hmaps_ball z hz)))).differentiableAt (by simp)
      have hto_da : DifferentiableAt ℝ toP z := htoP_sm.differentiable (by simp) z
      have hchain : (fderiv ℝ (e ∘ g) (Q₀ z)).comp (fderiv ℝ Q₀ z) =
          (fderiv ℝ (e ∘ Φ₀) (toP z)).comp (fderiv ℝ toP z) := by
        rw [← (hg_da.hasFDerivAt.comp z hQ_da.hasFDerivAt).fderiv,
          ← (hΦ_da.hasFDerivAt.comp z hto_da.hasFDerivAt).fderiv]
        exact hev.fderiv_eq
      have hRHS_inj : Function.Injective ((fderiv ℝ (e ∘ Φ₀) (toP z)).comp (fderiv ℝ toP z)) :=
        (hΦ₀_bij (toP z) (hmaps_ball z hz)).1.comp hto_bij.1
      rw [← hchain] at hRHS_inj
      have hinj : Function.Injective (fderiv ℝ Q₀ z) := fun a b hab => hRHS_inj (by simp [hab])
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hcomp1 := immersionOrientSign_comp orient hVA_open hU₀ hg_sm hQ₀_sm
      (fun w hw => hρg_sub (hmaps_Wg w hw).1) hz (hg_bij (Q₀ z) (hρg_sub (hmaps_Wg z hz).1)) hQ₀_bij
    have hcomp2 := immersionOrientSign_comp orient Metric.isOpen_ball hU₀ hΦ₀_sm htoP_sm.contDiffOn
      hmaps_ball hz (hΦ₀_bij (toP z) (hmaps_ball z hz)) hto_bij
    have hEq_sign : immersionOrientSign orient (g ∘ Q₀) z = immersionOrientSign orient (Φ₀ ∘ toP) z := by
      unfold immersionOrientSign; dsimp only
      have hpt : (g ∘ Q₀) z = (Φ₀ ∘ toP) z := (hmaps_Wg z hz).2
      have hev : (chartAt Euc4 ((g ∘ Q₀) z) ∘ (g ∘ Q₀)) =ᶠ[𝓝 z] (chartAt Euc4 ((Φ₀ ∘ toP) z) ∘ (Φ₀ ∘ toP)) :=
        Filter.eventually_of_mem (hU₀.mem_nhds hz) fun w hw => by
          simp only [Function.comp_def, hpt, (hmaps_Wg w hw).2]
      rw [hev.fderiv_eq, hpt]
    rw [hEq_sign, hcomp2, hΦ₀_sign (toP z) (hmaps_ball z hz), ite_eq_left (htoP_det z),
      hg_sign (Q₀ z) (hρg_sub (hmaps_Wg z hz).1)] at hcomp1
    by_contra hle; simp [hle] at hcomp1
  have hQ_neg_pos : ∀ s ∈ Set.Ioo (-1 + r₁ / 2) (-1 + r₂),
      0 < LinearMap.det (fderiv ℝ Q_neg (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])).toLinearMap := fun s hs =>
    hQ_det_pos U_neg (hU_open _ _) (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) Φ_neg Q_neg
      hΦneg_sm hΦneg_bij hΦneg_sign hQ_neg_sm
      (fun z hz => (hρ_neg_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_left _ _))
        (lt_of_lt_of_le hz.2.2.1 (min_le_left _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_left _ _))).1)
      (fun z hz =>
        have hmem := (hρ_neg_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_left _ _))
          (lt_of_lt_of_le hz.2.2.1 (min_le_left _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_left _ _))).2
        ⟨hginv_mem _ hmem, hginv_right _ hmem⟩)
      (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) ⟨hs, by simp [hρ₀_pos], by simp [hρ₀_pos], by simp [hρ₀_pos]⟩
  have hQ_pos_pos : ∀ s ∈ Set.Ioo (1 - r₂) (1 - r₁ / 2),
      0 < LinearMap.det (fderiv ℝ Q_pos (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])).toLinearMap := fun s hs =>
    hQ_det_pos U_pos (hU_open _ _) (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) Φ_pos Q_pos
      hΦpos_sm hΦpos_bij hΦpos_sign hQ_pos_sm
      (fun z hz => (hρ_pos_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_right _ _))
        (lt_of_lt_of_le hz.2.2.1 (min_le_right _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_right _ _))).1)
      (fun z hz =>
        have hmem := (hρ_pos_spec z hz.1 (lt_of_lt_of_le hz.2.1 (min_le_right _ _))
          (lt_of_lt_of_le hz.2.2.1 (min_le_right _ _)) (lt_of_lt_of_le hz.2.2.2 (min_le_right _ _))).2
        ⟨hginv_mem _ hmem, hginv_right _ hmem⟩)
      (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) ⟨hs, by simp [hρ₀_pos], by simp [hρ₀_pos], by simp [hρ₀_pos]⟩
  obtain ⟨δ_s, ρ_out, Q_br, hδs_pos, hδs_lt, hρout_pos, hρout_lt, hQbr_sm, hQbr_core,
      hQbr_neg, hQbr_pos, hQbr_bij⟩ :=
    bridge_strip_normal_maps_4d hr₁_pos hr₁₂ hr₂_lt hρ₀_pos hQ_neg_sm hQ_pos_sm hQ_neg_core hQ_pos_core hQ_neg_pos hQ_pos_pos
  let K_cl : Set Euc4 := (fun s : ℝ => (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4)) '' Set.Icc (-1 + r₁) (1 - r₁)
  have hKcl_cpt : IsCompact K_cl := isCompact_Icc.image ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
  let U_br_out : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) ∧
    |z 1| < ρ_out ∧ |z 2| < ρ_out ∧ |z 3| < ρ_out}
  have hUbrout_open : IsOpen U_br_out := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_Ioo.preimage (hp 0)).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  let U_inVA : Set Euc4 := U_br_out ∩ Q_br ⁻¹' V_A
  have hUinVA_open : IsOpen U_inVA := hQbr_sm.continuousOn.isOpen_inter_preimage hUbrout_open hVA_open
  have hKcl_sub : K_cl ⊆ U_inVA := by
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨⟨hsI, by simp [hρout_pos], by simp [hρout_pos], by simp [hρout_pos]⟩, ?_⟩
    change Q_br (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) ∈ V_A
    rw [hQbr_core s 0 hsI (by simp [hρout_pos])]
    exact hK_sub_VA ⟨⟨by simpa using (by linarith [hs.1] : (-1 : ℝ) ≤ s),
      by simpa using (by linarith [hs.2] : s ≤ 1)⟩, rfl, rfl, rfl⟩
  obtain ⟨r_va, hr_va_pos, hr_va_sub⟩ := hKcl_cpt.exists_thickening_subset_open hUinVA_open hKcl_sub
  let ρ_s : ℝ := min (ρ_out / 2) (r_va / 4)
  have hρs_pos : 0 < ρ_s := lt_min (half_pos hρout_pos) (by linarith)
  have hρs_lt_out : ρ_s < ρ_out := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρout_pos)
  have hρs_lt_r : ρ_s < r₀ / 16 := lt_trans (lt_trans hρs_lt_out hρout_lt) hρ₀_lt_r
  have hQbr_maps_VA : ∀ z : Euc4, z 0 ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) →
      |z 1| < ρ_s → |z 2| < ρ_s → |z 3| < ρ_s → Q_br z ∈ V_A := by
    intro z hz0 h1 h2 h3
    by_cases hL : z 0 < -1 + r₁ + δ_s
    · rw [hQbr_neg z ⟨hz0.1, hL⟩ (lt_trans h1 hρs_lt_out) (lt_trans h2 hρs_lt_out) (lt_trans h3 hρs_lt_out)]
      have hmem := (hρ_neg_spec z ⟨hz0.1, by linarith [hδs_lt]⟩
        (lt_of_lt_of_le (lt_trans (lt_trans h1 hρs_lt_out) hρout_lt) (min_le_left _ _))
        (lt_of_lt_of_le (lt_trans (lt_trans h2 hρs_lt_out) hρout_lt) (min_le_left _ _))
        (lt_of_lt_of_le (lt_trans (lt_trans h3 hρs_lt_out) hρout_lt) (min_le_left _ _))).2
      exact hρg_sub (hginv_mem _ hmem)
    · by_cases hR : 1 - r₁ - δ_s < z 0
      · rw [hQbr_pos z ⟨hR, hz0.2⟩ (lt_trans h1 hρs_lt_out) (lt_trans h2 hρs_lt_out) (lt_trans h3 hρs_lt_out)]
        have hmem := (hρ_pos_spec z ⟨by linarith [hδs_lt], hz0.2⟩
          (lt_of_lt_of_le (lt_trans (lt_trans h1 hρs_lt_out) hρout_lt) (min_le_right _ _))
          (lt_of_lt_of_le (lt_trans (lt_trans h2 hρs_lt_out) hρout_lt) (min_le_right _ _))
          (lt_of_lt_of_le (lt_trans (lt_trans h3 hρs_lt_out) hρout_lt) (min_le_right _ _))).2
        exact hρg_sub (hginv_mem _ hmem)
      · have hz_Icc : z 0 ∈ Set.Icc (-1 + r₁) (1 - r₁) := ⟨by linarith, by linarith⟩
        have hz_th : z ∈ Metric.thickening r_va K_cl := by
          rw [Metric.mem_thickening_iff]
          refine ⟨WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0], ⟨z 0, hz_Icc, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          have hsq : ‖z - WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]‖ ^ 2 < r_va ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
              sub_self, sub_zero, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, zero_add]
            have hle : ρ_s ≤ r_va / 4 := min_le_right _ _
            have a1 : z 1 ^ 2 < ρ_s ^ 2 := by rw [← sq_abs]; nlinarith only [h1, abs_nonneg (z 1)]
            have a2 : z 2 ^ 2 < ρ_s ^ 2 := by rw [← sq_abs]; nlinarith only [h2, abs_nonneg (z 2)]
            have a3 : z 3 ^ 2 < ρ_s ^ 2 := by rw [← sq_abs]; nlinarith only [h3, abs_nonneg (z 3)]
            have hρsq : ρ_s ^ 2 ≤ (r_va / 4) ^ 2 := by nlinarith only [hle, hρs_pos]
            nlinarith only [a1, a2, a3, hρsq, hr_va_pos]
          nlinarith only [hsq, norm_nonneg (z - WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]), hr_va_pos]
        exact (hr_va_sub hz_th).2
  let Φ_strip : Euc4 → M := fun x => g (Q_br (fromP x))
  let W_s : Set Euc4 := {x : Euc4 | (fromP x) 0 ∈ Set.Ioo (-1 + r₁ / 2) (1 - r₁ / 2) ∧
    |(fromP x) 1| < ρ_s ∧ |(fromP x) 2| < ρ_s ∧ |(fromP x) 3| < ρ_s}
  have hWs_maps_br : Set.MapsTo fromP W_s U_br_out := fun x hx =>
    ⟨hx.1, lt_trans hx.2.1 hρs_lt_out, lt_trans hx.2.2.1 hρs_lt_out, lt_trans hx.2.2.2 hρs_lt_out⟩
  have hΦstrip_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_strip W_s :=
    hg_sm.comp ((hQbr_sm.comp hfromP_sm.contDiffOn hWs_maps_br).contMDiffOn)
      fun x hx => hQbr_maps_VA (fromP x) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  refine ⟨δ_s, ρ_s, Φ_strip, hδs_pos, hδs_lt, hρs_pos, hρs_lt_r, hΦstrip_sm, ?_, ?_, ?_, ?_⟩
  · intro s t hs ht
    dsimp only [Φ_strip]; rw [hinv1, hQbr_core s t hs (lt_trans ht hρs_lt_out)]
  · intro x hx hlt
    dsimp only [Φ_strip]
    rw [hQbr_neg (fromP x) ⟨hx.1.1, hlt⟩ (lt_trans hx.2.1 hρs_lt_out)
      (lt_trans hx.2.2.1 hρs_lt_out) (lt_trans hx.2.2.2 hρs_lt_out)]
    dsimp only [Q_neg]; rw [hinv2]
    have hlt2 : (fromP x) 0 < -1 + r₂ := by dsimp only [r₁, r₂] at hδs_lt ⊢; linarith [hlt, hδs_lt]
    have hmem := (hρ_neg_spec (fromP x) ⟨hx.1.1, hlt2⟩
      (lt_of_lt_of_le (lt_trans (lt_trans hx.2.1 hρs_lt_out) hρout_lt) (min_le_left _ _))
      (lt_of_lt_of_le (lt_trans (lt_trans hx.2.2.1 hρs_lt_out) hρout_lt) (min_le_left _ _))
      (lt_of_lt_of_le (lt_trans (lt_trans hx.2.2.2 hρs_lt_out) hρout_lt) (min_le_left _ _))).2
    rw [hinv2] at hmem
    exact hginv_right _ hmem
  · intro x hx hgt
    dsimp only [Φ_strip]
    rw [hQbr_pos (fromP x) ⟨hgt, hx.1.2⟩ (lt_trans hx.2.1 hρs_lt_out)
      (lt_trans hx.2.2.1 hρs_lt_out) (lt_trans hx.2.2.2 hρs_lt_out)]
    dsimp only [Q_pos]; rw [hinv2]
    have hgt2 : 1 - r₂ < (fromP x) 0 := by dsimp only [r₁, r₂] at hδs_lt ⊢; linarith [hgt, hδs_lt]
    have hmem := (hρ_pos_spec (fromP x) ⟨hgt2, hx.1.2⟩
      (lt_of_lt_of_le (lt_trans (lt_trans hx.2.1 hρs_lt_out) hρout_lt) (min_le_right _ _))
      (lt_of_lt_of_le (lt_trans (lt_trans hx.2.2.1 hρs_lt_out) hρout_lt) (min_le_right _ _))
      (lt_of_lt_of_le (lt_trans (lt_trans hx.2.2.2 hρs_lt_out) hρout_lt) (min_le_right _ _))).2
    rw [hinv2] at hmem
    exact hginv_right _ hmem
  · intro x hx hIcc
    let e := chartAt Euc4 (Φ_strip x)
    have hQ_bij := hQbr_bij (fromP x) hIcc (lt_trans hx.2.1 hρs_lt_out)
      (lt_trans hx.2.2.1 hρs_lt_out) (lt_trans hx.2.2.2 hρs_lt_out)
    have hfrom_bij : Function.Bijective (fderiv ℝ fromP x) := by
      have hcomp_id : (fderiv ℝ toP (fromP x)).comp (fderiv ℝ fromP x) = ContinuousLinearMap.id ℝ Euc4 := by
        have h1 := ((htoP_sm.differentiable (by simp) (fromP x)).hasFDerivAt.comp x
          (hfromP_sm.differentiable (by simp) x).hasFDerivAt).fderiv
        have hEq : (toP ∘ fromP) = id := funext hinv2
        rw [← h1, hEq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ fromP x) := fun a b hab => by
        have := congrArg (fderiv ℝ toP (fromP x)) hab
        simpa [ContinuousLinearMap.comp_apply, hcomp_id] using
          (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp_id).symm.trans
            (this.trans (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp_id))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hg_va : Q_br (fromP x) ∈ V_A := hQbr_maps_VA (fromP x) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    have hQ_da : DifferentiableAt ℝ Q_br (fromP x) :=
      (hQbr_sm.contDiffAt (hUbrout_open.mem_nhds (hWs_maps_br hx))).differentiableAt (by simp)
    have hg_da : DifferentiableAt ℝ (e ∘ g) (Q_br (fromP x)) :=
      (contDiffAt_chart_comp_of_contMDiffAt (hg_sm.contMDiffAt (hVA_open.mem_nhds hg_va))).differentiableAt (by simp)
    have hchain : fderiv ℝ (e ∘ Φ_strip) x =
        ((fderiv ℝ (e ∘ g) (Q_br (fromP x))).comp (fderiv ℝ Q_br (fromP x))).comp (fderiv ℝ fromP x) := by
      have h1 := hQ_da.hasFDerivAt.comp x (hfromP_sm.differentiable (by simp) x).hasFDerivAt
      have h2 := hg_da.hasFDerivAt.comp x h1
      exact h2.fderiv.trans (ContinuousLinearMap.comp_assoc _ _ _).symm
    rw [hchain]
    exact ((hg_bij _ hg_va).comp hQ_bij).comp hfrom_bij

private lemma whitney_collar_orient_pos_strip_4d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (f : Euc4 → M)
    (hf_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f
      {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀})
    (hf_bij : ∀ z ∈ {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    let V_A : Set Euc4 := {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
    ∃ g : Euc4 → M,
      (∀ s t : ℝ, g (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = f (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g V_A ∧
      (∀ z ∈ V_A, Function.Bijective (fderiv ℝ (chartAt Euc4 (g z) ∘ g) z)) ∧
      (∀ z ∈ V_A, immersionOrientSign orient g z = 1) := by
  let V_A : Set Euc4 := {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
  have hVA_open : IsOpen V_A := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt (hp 0).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  have hVA_conn : PreconnectedSpace V_A := by
    have hconv : Convex ℝ V_A := by
      intro x hx y hy a b ha hb hab
      have hcomb : ∀ u v B : ℝ, |u| < B → |v| < B → |a * u + b * v| < B := fun u v B hu hv => by
        have h1 : |a * u + b * v| ≤ a * |u| + b * |v| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * u) (b * v)
        have h2 : a * |u| + b * |v| < a * B + b * B := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith only [hab]
            rw [hb1]; linarith only [hv]
          · have ha_lt : a * |u| < a * B := mul_lt_mul_of_pos_left hu ha_pos
            have hb_le : b * |v| ≤ b * B := mul_le_mul_of_nonneg_left hv.le hb
            linarith only [ha_lt, hb_le]
        have h3 : a * B + b * B = B := by linear_combination B * hab
        linarith only [h1, h2, h3]
      exact ⟨hcomb (x 0) (y 0) (1 + δ₀) hx.1 hy.1, hcomb (x 1) (y 1) δ₀ hx.2.1 hy.2.1,
        hcomb (x 2) (y 2) δ₀ hx.2.2.1 hy.2.2.1, hcomb (x 3) (y 3) δ₀ hx.2.2.2 hy.2.2.2⟩
    exact Subtype.preconnectedSpace hconv.isPreconnected
  let flip3 : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        if k = 3 then -(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) else EuclideanSpace.proj (𝕜 := ℝ) k)
  have hflip3_apply : ∀ z : Euc4, flip3 z = WithLp.toLp 2 ![z 0, z 1, z 2, -z 3] := fun z => by
    ext i; fin_cases i <;> simp [flip3]
  have hflip3_inv : ∀ z : Euc4, flip3 (flip3 z) = z := fun z => by
    ext i; fin_cases i <;> simp [hflip3_apply]
  have hflip3_det : LinearMap.det flip3.toLinearMap = -1 := by
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    rw [← LinearMap.det_toMatrix b4.toBasis flip3.toLinearMap]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]
    have hM : LinearMap.toMatrix b4.toBasis b4.toBasis flip3.toLinearMap = M4 := by
      ext i j; rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun _ => rfl
      have hbj : b4.toBasis j = EuclideanSpace.single j (1 : ℝ) := by ext m; simp [b4, EuclideanSpace.single]
      rw [hrepr, hbj]
      change (flip3 (EuclideanSpace.single j (1 : ℝ))) i = M4 i j
      rw [hflip3_apply]
      fin_cases i <;> fin_cases j <;> simp [M4, EuclideanSpace.single]
    rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have h0VA : (0 : Euc4) ∈ V_A := ⟨by simp; linarith, by simp [hδ₀], by simp [hδ₀], by simp [hδ₀]⟩
  have hlc := immersionOrientSign_locallyConstant orient hVA_open hf_sm hf_bij
  have : PreconnectedSpace V_A := hVA_conn
  by_cases hpos : immersionOrientSign orient f 0 = 1
  · refine ⟨f, fun _ _ => rfl, hf_sm, hf_bij, fun z hz => ?_⟩
    exact (congrFun (hlc.eq_const ⟨0, h0VA⟩) ⟨z, hz⟩).trans hpos
  · have hneg : immersionOrientSign orient f 0 = -1 := by
      unfold immersionOrientSign at hpos ⊢; dsimp only at hpos ⊢
      have hpm := orient.chartSign_eq_pm_one (chartAt Euc4 (f 0))
        (IsManifold.chart_mem_maximalAtlas (f 0)) (f 0) (mem_chart_source Euc4 (f 0))
      rcases hpm with h1 | hm1 <;> split_ifs at hpos ⊢ <;> omega
    have hflip_maps : Set.MapsTo flip3 V_A V_A := fun z hz => by
      rw [hflip3_apply]; simpa [V_A, abs_neg] using hz
    have hflip_bij : Function.Bijective (fderiv ℝ flip3 0) := by
      rw [flip3.fderiv]
      exact ⟨fun a b hab => by simpa [hflip3_inv] using congrArg flip3 hab,
        fun y => ⟨flip3 y, hflip3_inv y⟩⟩
    let g : Euc4 → M := f ∘ flip3
    have hg_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g V_A :=
      hf_sm.comp flip3.contDiff.contMDiff.contMDiffOn hflip_maps
    have hg_bij : ∀ z ∈ V_A, Function.Bijective (fderiv ℝ (chartAt Euc4 (g z) ∘ g) z) := fun z hz => by
      have hda : DifferentiableAt ℝ (chartAt Euc4 (f (flip3 z)) ∘ f) (flip3 z) :=
        (contDiffAt_chart_comp_of_contMDiffAt (hf_sm.contMDiffAt (hVA_open.mem_nhds (hflip_maps hz)))).differentiableAt (by simp)
      have hchain : fderiv ℝ (chartAt Euc4 (g z) ∘ g) z =
          (fderiv ℝ (chartAt Euc4 (f (flip3 z)) ∘ f) (flip3 z)).comp flip3 :=
        (hda.hasFDerivAt.comp z flip3.hasFDerivAt).fderiv
      rw [hchain]
      exact (hf_bij (flip3 z) (hflip_maps hz)).comp ⟨fun a b hab => by simpa [hflip3_inv] using congrArg flip3 hab,
        fun y => ⟨flip3 y, hflip3_inv y⟩⟩
    have hg0 : immersionOrientSign orient g 0 = 1 := by
      have hcomp := immersionOrientSign_comp orient hVA_open hVA_open hf_sm flip3.contDiff.contDiffOn
        hflip_maps h0VA (hf_bij (flip3 0) (hflip_maps h0VA)) hflip_bij
      have hf0 : flip3 0 = 0 := map_zero flip3
      rw [hf0, hneg, flip3.fderiv, hflip3_det] at hcomp
      norm_num at hcomp; exact hcomp
    have hlc_g := immersionOrientSign_locallyConstant orient hVA_open hg_sm hg_bij
    refine ⟨g, fun s t => by dsimp only [g, Function.comp_def]; rw [hflip3_apply]; simp, hg_sm, hg_bij, fun z hz => ?_⟩
    exact (congrFun (hlc_g.eq_const ⟨0, h0VA⟩) ⟨z, hz⟩).trans hg0

private def collarToPA (z : Euc4) : Euc4 := WithLp.toLp 2 ![z 3, z 0, z 0 ^ 2 - 1 + z 2, z 1]
private def collarFromPA (x : Euc4) : Euc4 := WithLp.toLp 2 ![x 1, x 3, x 2 - (x 1 ^ 2 - 1), x 0]
private def collarToPB (z : Euc4) : Euc4 := WithLp.toLp 2 ![z 1, z 0, 1 - z 0 ^ 2 + z 3, z 2]
private def collarFromPB (x : Euc4) : Euc4 := WithLp.toLp 2 ![x 1, x 0, x 3, x 2 - (1 - x 1 ^ 2)]

private lemma collarFromPA_collarToPA (z : Euc4) : collarFromPA (collarToPA z) = z := by
  ext i; fin_cases i <;> simp [collarFromPA, collarToPA]

private lemma collarToPA_collarFromPA (x : Euc4) : collarToPA (collarFromPA x) = x := by
  ext i; fin_cases i <;> simp [collarFromPA, collarToPA]

private lemma collarFromPB_collarToPB (z : Euc4) : collarFromPB (collarToPB z) = z := by
  ext i; fin_cases i <;> simp [collarFromPB, collarToPB]

private lemma collarToPB_collarFromPB (x : Euc4) : collarToPB (collarFromPB x) = x := by
  ext i; fin_cases i <;> simp [collarFromPB, collarToPB]

private lemma collarToPA_parabSheetF (s t : ℝ) :
    collarToPA (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
  ext i; fin_cases i <;> simp [collarToPA, parabSheetF]

private lemma collarToPB_parabSheetG (s t : ℝ) :
    collarToPB (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
  ext i; fin_cases i <;> simp [collarToPB, parabSheetG]

private lemma parabSheet_in_corner_ball {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le_8 : r₀ ≤ 1 / 8)
    (sgn s t : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hs : |s - sgn| ≤ r₀ / 4) (ht : |t| < r₀ / 16) :
    parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]) r₀ ∧
    parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), sgn, 0, 0]) r₀ := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsp : |s + sgn| ≤ 3 := by
    have hEq : s + sgn = (s - sgn) + 2 * sgn := by ring
    have h1 : |s + sgn| ≤ |s - sgn| + 2 * |sgn| := by
      rw [hEq]; simpa [abs_mul] using abs_add_le (s - sgn) (2 * sgn)
    have h2 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    linarith [hr₀_le_8]
  have hdiff_sq : (s ^ 2 - 1) ^ 2 ≤ (3 * (r₀ / 4)) ^ 2 := by
    have h1 : |s ^ 2 - 1| = |s - sgn| * |s + sgn| := by
      rw [← abs_mul]; congr 1; nlinarith [hsgn_sq]
    have h2 : |s ^ 2 - 1| ≤ 3 * (r₀ / 4) := by rw [h1]; nlinarith [abs_nonneg (s - sgn), abs_nonneg (s + sgn)]
    rw [← sq_abs]; nlinarith [abs_nonneg (s ^ 2 - 1)]
  have hds : (s - sgn) ^ 2 ≤ (r₀ / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - sgn)]
  have hdt : t ^ 2 < (r₀ / 16) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  constructor
  · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr₀_pos.le,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, parabSheetF, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, Real.norm_eq_abs, sq_abs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith [sq_pos_of_pos hr₀_pos]
  · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr₀_pos.le,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, parabSheetG, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, Real.norm_eq_abs, sq_abs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [sq_pos_of_pos hr₀_pos]

private lemma collarToPA_contDiff : ContDiff ℝ ∞ collarToPA := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k <;> [exact hz 3; exact hz 0; exact (((hz 0).pow 2).sub contDiff_const).add (hz 2); exact hz 1])

private lemma collarFromPA_contDiff : ContDiff ℝ ∞ collarFromPA := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k <;> [exact hz 1; exact hz 3; exact (hz 2).sub (((hz 1).pow 2).sub contDiff_const); exact hz 0])

private lemma collarToPB_contDiff : ContDiff ℝ ∞ collarToPB := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k <;> [exact hz 1; exact hz 0; exact (contDiff_const.sub ((hz 0).pow 2)).add (hz 3); exact hz 2])

private lemma collarFromPB_contDiff : ContDiff ℝ ∞ collarFromPB := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k <;> [exact hz 1; exact hz 0; exact hz 3; exact (hz 2).sub (contDiff_const.sub ((hz 1).pow 2))])

private lemma collarToPA_det_pos (z : Euc4) : 0 < LinearMap.det (fderiv ℝ collarToPA z).toLinearMap := by
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [← LinearMap.det_toMatrix b4.toBasis (fderiv ℝ collarToPA z).toLinearMap]
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1], ![1, 0, 0, 0], ![2 * z 0, 0, 1, 0], ![0, 1, 0, 0]]
  have hdiff := collarToPA_contDiff.differentiable (by simp) z
  have hcol : ∀ (k : Fin 4) (v : Euc4), (fderiv ℝ collarToPA z v) k = fderiv ℝ (fun w => collarToPA w k) z v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
  have hc2 : ∀ v : Euc4, (fderiv ℝ collarToPA z v) 2 = 2 * z 0 * v 0 + v 2 := fun v => by
    rw [hcol 2 v]
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := z)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt (x := z)
    have hd : HasFDerivAt (fun w : Euc4 => collarToPA w 2)
        ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) + EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z :=
      (((h0.pow 2).sub_const 1).add h2).congr_fderiv (by ext w; simp)
    rw [hd.fderiv]; simp
  have hM : LinearMap.toMatrix b4.toBasis b4.toBasis (fderiv ℝ collarToPA z).toLinearMap = M4 := by
    ext i j; rw [LinearMap.toMatrix_apply]
    have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun _ => rfl
    have hbj : b4.toBasis j = EuclideanSpace.single j (1 : ℝ) := by ext m; simp [b4, EuclideanSpace.single]
    rw [hrepr, hbj]
    fin_cases i
    · change (fderiv ℝ collarToPA z (EuclideanSpace.single j (1 : ℝ))) 0 = M4 0 j
      rw [hcol 0]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z _ = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [M4, EuclideanSpace.single]
    · change (fderiv ℝ collarToPA z (EuclideanSpace.single j (1 : ℝ))) 1 = M4 1 j
      rw [hcol 1]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z _ = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [M4, EuclideanSpace.single]
    · change (fderiv ℝ collarToPA z (EuclideanSpace.single j (1 : ℝ))) 2 = M4 2 j
      rw [hc2]; fin_cases j <;> simp [M4, EuclideanSpace.single]
    · change (fderiv ℝ collarToPA z (EuclideanSpace.single j (1 : ℝ))) 3 = M4 3 j
      rw [hcol 3]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z _ = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [M4, EuclideanSpace.single]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num

private lemma collarToPB_det_pos (z : Euc4) : 0 < LinearMap.det (fderiv ℝ collarToPB z).toLinearMap := by
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [← LinearMap.det_toMatrix b4.toBasis (fderiv ℝ collarToPB z).toLinearMap]
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![-(2 * z 0), 0, 0, 1], ![0, 0, 1, 0]]
  have hdiff := collarToPB_contDiff.differentiable (by simp) z
  have hcol : ∀ (k : Fin 4) (v : Euc4), (fderiv ℝ collarToPB z v) k = fderiv ℝ (fun w => collarToPB w k) z v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
  have hc2 : ∀ v : Euc4, (fderiv ℝ collarToPB z v) 2 = -(2 * z 0) * v 0 + v 3 := fun v => by
    rw [hcol 2 v]
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := z)
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt (x := z)
    have hd : HasFDerivAt (fun w : Euc4 => collarToPB w 2)
        ((-(2 * z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) + EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z :=
      (((hasFDerivAt_const (1 : ℝ) z).fun_sub (h0.pow 2)).add h3).congr_fderiv (by ext w; simp)
    rw [hd.fderiv]; simp
  have hM : LinearMap.toMatrix b4.toBasis b4.toBasis (fderiv ℝ collarToPB z).toLinearMap = M4 := by
    ext i j; rw [LinearMap.toMatrix_apply]
    have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun _ => rfl
    have hbj : b4.toBasis j = EuclideanSpace.single j (1 : ℝ) := by ext m; simp [b4, EuclideanSpace.single]
    rw [hrepr, hbj]
    fin_cases i
    · change (fderiv ℝ collarToPB z (EuclideanSpace.single j (1 : ℝ))) 0 = M4 0 j
      rw [hcol 0]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z _ = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [M4, EuclideanSpace.single]
    · change (fderiv ℝ collarToPB z (EuclideanSpace.single j (1 : ℝ))) 1 = M4 1 j
      rw [hcol 1]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z _ = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [M4, EuclideanSpace.single]
    · change (fderiv ℝ collarToPB z (EuclideanSpace.single j (1 : ℝ))) 2 = M4 2 j
      rw [hc2]; fin_cases j <;> simp [M4, EuclideanSpace.single]
    · change (fderiv ℝ collarToPB z (EuclideanSpace.single j (1 : ℝ))) 3 = M4 3 j
      rw [hcol 3]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z _ = _
      rw [ContinuousLinearMap.fderiv]; fin_cases j <;> simp [M4, EuclideanSpace.single]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

set_option maxHeartbeats 400000 in
private lemma whitney_collar_glue_4charts_4d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_amb : Set M} (hU_amb : IsOpen U_amb)
    {δ₀ r₀ δ_A ρ_A δ_B ρ_B : ℝ}
    (hδ₀ : 0 < δ₀) (hr₀_pos : 0 < r₀) (hr₀_le_8 : r₀ ≤ 1 / 8)
    (hδA_pos : 0 < δ_A) (hδA_lt : δ_A < (r₀ / 4 - r₀ / 16) / 4)
    (hρA_pos : 0 < ρ_A) (hρA_lt : ρ_A < r₀ / 16)
    (hδB_pos : 0 < δ_B) (hρB_pos : 0 < ρ_B) (hρB_lt : ρ_B < r₀ / 16)
    {f_A f_B Φ_neg Φ_pos Φ_A Φ_B : Euc4 → M}
    (hαA_inj : Set.InjOn (fun s : ℝ => f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])) (Set.Icc (-1) 1))
    (hαB_inj : Set.InjOn (fun s : ℝ => f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0])) (Set.Icc (-1) 1))
    (hα_meet : ∀ s₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ s₂ ∈ Set.Icc (-1 : ℝ) 1,
      f_A (WithLp.toLp 2 ![s₁, (0 : ℝ), 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), s₂, 0, 0]) →
      (s₁ = -1 ∧ s₂ = -1) ∨ (s₁ = 1 ∧ s₂ = 1))
    (hαA_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1, f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) ∈ U_amb)
    (hαB_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1, f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]) ∈ U_amb)
    (hΦpos_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pos (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀))
    (hΦpos_bij : ∀ x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pos x) ∘ Φ_pos) x))
    (hΦpos_F : ∀ s t : ℝ, parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀ →
      Φ_pos (parabSheetF (WithLp.toLp 2 ![s, t])) = f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hΦpos_G : ∀ t s : ℝ, parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀ →
      Φ_pos (parabSheetG (WithLp.toLp 2 ![t, s])) = f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]))
    (hΦneg_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_neg (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀))
    (hΦneg_bij : ∀ x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_neg x) ∘ Φ_neg) x))
    (hΦneg_F : ∀ s t : ℝ, parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀ →
      Φ_neg (parabSheetF (WithLp.toLp 2 ![s, t])) = f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hΦneg_G : ∀ t s : ℝ, parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀ →
      Φ_neg (parabSheetG (WithLp.toLp 2 ![t, s])) = f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]))
    (hΦA_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_A
      {x : Euc4 | (collarFromPA x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) ∧
        |(collarFromPA x) 1| < ρ_A ∧ |(collarFromPA x) 2| < ρ_A ∧ |(collarFromPA x) 3| < ρ_A})
    (hΦA_core : ∀ s t : ℝ, s ∈ Set.Icc (-1 + r₀ / 16) (1 - r₀ / 16) → |t| < ρ_A →
      Φ_A (parabSheetF (WithLp.toLp 2 ![s, t])) = f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hΦA_neg : ∀ x, (collarFromPA x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) →
      |(collarFromPA x) 1| < ρ_A → |(collarFromPA x) 2| < ρ_A → |(collarFromPA x) 3| < ρ_A →
      (collarFromPA x) 0 < -1 + r₀ / 16 + δ_A → Φ_A x = Φ_neg x)
    (hΦA_pos : ∀ x, (collarFromPA x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) →
      |(collarFromPA x) 1| < ρ_A → |(collarFromPA x) 2| < ρ_A → |(collarFromPA x) 3| < ρ_A →
      1 - r₀ / 16 - δ_A < (collarFromPA x) 0 → Φ_A x = Φ_pos x)
    (hΦA_bij : ∀ x, (collarFromPA x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) →
      |(collarFromPA x) 1| < ρ_A → |(collarFromPA x) 2| < ρ_A → |(collarFromPA x) 3| < ρ_A →
      (collarFromPA x) 0 ∈ Set.Icc (-1 + r₀ / 16) (1 - r₀ / 16) →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_A x) ∘ Φ_A) x))
    (hΦB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_B
      {x : Euc4 | (collarFromPB x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) ∧
        |(collarFromPB x) 1| < ρ_B ∧ |(collarFromPB x) 2| < ρ_B ∧ |(collarFromPB x) 3| < ρ_B})
    (hΦB_core : ∀ t s : ℝ, s ∈ Set.Icc (-1 + r₀ / 16) (1 - r₀ / 16) → |t| < ρ_B →
      Φ_B (parabSheetG (WithLp.toLp 2 ![t, s])) = f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]))
    (hΦB_neg : ∀ x, (collarFromPB x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) →
      |(collarFromPB x) 1| < ρ_B → |(collarFromPB x) 2| < ρ_B → |(collarFromPB x) 3| < ρ_B →
      (collarFromPB x) 0 < -1 + r₀ / 16 + δ_B → Φ_B x = Φ_neg x)
    (hΦB_pos : ∀ x, (collarFromPB x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) →
      |(collarFromPB x) 1| < ρ_B → |(collarFromPB x) 2| < ρ_B → |(collarFromPB x) 3| < ρ_B →
      1 - r₀ / 16 - δ_B < (collarFromPB x) 0 → Φ_B x = Φ_pos x)
    (hΦB_bij : ∀ x, (collarFromPB x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) →
      |(collarFromPB x) 1| < ρ_B → |(collarFromPB x) 2| < ρ_B → |(collarFromPB x) 3| < ρ_B →
      (collarFromPB x) 0 ∈ Set.Icc (-1 + r₀ / 16) (1 - r₀ / 16) →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_B x) ∘ Φ_B) x)) :
    ∃ (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < δ₀ / 2 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_amb ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) = f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) := by
  classical
  let r₁ : ℝ := r₀ / 16
  let δ_m : ℝ := min δ_A δ_B
  let ρ_m : ℝ := min ρ_A ρ_B
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr1_eq : r₁ = r₀ / 16 := rfl
  have hδm_pos : 0 < δ_m := lt_min hδA_pos hδB_pos
  have hρm_pos : 0 < ρ_m := lt_min hρA_pos hρB_pos
  have hδm_le_A : δ_m ≤ δ_A := min_le_left _ _
  have hδm_le_B : δ_m ≤ δ_B := min_le_right _ _
  have hρm_le_A : ρ_m ≤ ρ_A := min_le_left _ _
  have hρm_le_B : ρ_m ≤ ρ_B := min_le_right _ _
  have hδm_lt : δ_m < (r₀ / 4 - r₁) / 4 := lt_of_le_of_lt hδm_le_A hδA_lt
  let Φ_col : Euc4 → M := fun x =>
    if x 1 < -1 + r₁ + δ_m / 2 then Φ_neg x
    else if 1 - r₁ - δ_m / 2 < x 1 then Φ_pos x
    else if x 2 < 0 then Φ_A x
    else Φ_B x
  let U_neg : Set Euc4 := Metric.ball (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) r₀ ∩ {x : Euc4 | x 1 < -1 + r₁ + δ_m / 2}
  let U_pos : Set Euc4 := Metric.ball (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) r₀ ∩ {x : Euc4 | 1 - r₁ - δ_m / 2 < x 1}
  let U_bot : Set Euc4 := {x : Euc4 | x 1 ∈ Set.Ioo (-1 + r₁) (1 - r₁) ∧
    |x 3| < ρ_m ∧ |x 2 - (x 1 ^ 2 - 1)| < ρ_m ∧ |x 0| < ρ_m ∧ x 2 < 0}
  let U_top : Set Euc4 := {x : Euc4 | x 1 ∈ Set.Ioo (-1 + r₁) (1 - r₁) ∧
    |x 0| < ρ_m ∧ |x 3| < ρ_m ∧ |x 2 - (1 - x 1 ^ 2)| < ρ_m ∧ 0 < x 2}
  let U_col0 : Set Euc4 := U_neg ∪ U_pos ∪ U_bot ∪ U_top
  have hp : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hUneg_open : IsOpen U_neg := Metric.isOpen_ball.inter (isOpen_lt (hp 1) continuous_const)
  have hUpos_open : IsOpen U_pos := Metric.isOpen_ball.inter (isOpen_lt continuous_const (hp 1))
  have hUbot_open : IsOpen U_bot :=
    (isOpen_Ioo.preimage (hp 1)).inter
      ((isOpen_lt (hp 3).abs continuous_const).inter
        ((isOpen_lt ((hp 2).sub (((hp 1).pow 2).sub continuous_const)).abs continuous_const).inter
          ((isOpen_lt (hp 0).abs continuous_const).inter (isOpen_lt (hp 2) continuous_const))))
  have hUtop_open : IsOpen U_top :=
    (isOpen_Ioo.preimage (hp 1)).inter
      ((isOpen_lt (hp 0).abs continuous_const).inter
        ((isOpen_lt (hp 3).abs continuous_const).inter
          ((isOpen_lt ((hp 2).sub (continuous_const.sub ((hp 1).pow 2))).abs continuous_const).inter
            (isOpen_lt continuous_const (hp 2)))))
  have hUcol0_open : IsOpen U_col0 := ((hUneg_open.union hUpos_open).union hUbot_open).union hUtop_open
  have hmemA_of_bot : ∀ x ∈ U_bot,
      (collarFromPA x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) ∧
      |(collarFromPA x) 1| < ρ_A ∧ |(collarFromPA x) 2| < ρ_A ∧ |(collarFromPA x) 3| < ρ_A := fun x hx =>
    ⟨⟨by change -1 + r₀ / 16 / 2 < x 1; linarith [hx.1.1, hr1_eq],
      by change x 1 < 1 - r₀ / 16 / 2; linarith [hx.1.2, hr1_eq]⟩,
      lt_of_lt_of_le (show |(collarFromPA x) 1| < ρ_m from hx.2.1) hρm_le_A,
      lt_of_lt_of_le (show |(collarFromPA x) 2| < ρ_m from hx.2.2.1) hρm_le_A,
      lt_of_lt_of_le (show |(collarFromPA x) 3| < ρ_m from hx.2.2.2.1) hρm_le_A⟩
  have hmemB_of_top : ∀ x ∈ U_top,
      (collarFromPB x) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) ∧
      |(collarFromPB x) 1| < ρ_B ∧ |(collarFromPB x) 2| < ρ_B ∧ |(collarFromPB x) 3| < ρ_B := fun x hx =>
    ⟨⟨by change -1 + r₀ / 16 / 2 < x 1; linarith [hx.1.1, hr1_eq],
      by change x 1 < 1 - r₀ / 16 / 2; linarith [hx.1.2, hr1_eq]⟩,
      lt_of_lt_of_le (show |(collarFromPB x) 1| < ρ_m from hx.2.1) hρm_le_B,
      lt_of_lt_of_le (show |(collarFromPB x) 2| < ρ_m from hx.2.2.1) hρm_le_B,
      lt_of_lt_of_le (show |(collarFromPB x) 3| < ρ_m from hx.2.2.2.1) hρm_le_B⟩
  have hΦcol_eq_neg : ∀ x ∈ U_neg, Φ_col x = Φ_neg x := fun x hx => by
    have hlt : x 1 < -1 + r₁ + δ_m / 2 := hx.2
    dsimp only [Φ_col]; rw [ite_eq_left hlt]
  have hΦcol_eq_pos : ∀ x ∈ U_pos, Φ_col x = Φ_pos x := fun x hx => by
    have hgt : 1 - r₁ - δ_m / 2 < x 1 := hx.2
    have hsep : -1 + r₁ + δ_m / 2 < 1 - r₁ - δ_m / 2 := by dsimp [r₁] at hδm_lt ⊢; linarith [hr₀_le_8]
    dsimp only [Φ_col]; rw [ite_eq_right (by linarith), ite_eq_left hgt]
  have hΦcol_eq_A : ∀ x ∈ U_bot, Φ_col x = Φ_A x := fun x hx => by
    have hm := hmemA_of_bot x hx
    dsimp only [Φ_col]
    split_ifs with h1 h2 h3
    · exact (hΦA_neg x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (by change x 1 < -1 + r₀ / 16 + δ_A; linarith [h1, hδm_le_A, hr1_eq, hδm_pos])).symm
    · exact (hΦA_pos x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (by change 1 - r₀ / 16 - δ_A < x 1; linarith [h2, hδm_le_A, hr1_eq, hδm_pos])).symm
    · rfl
    · exact False.elim (h3 hx.2.2.2.2)
  have hΦcol_eq_B : ∀ x ∈ U_top, Φ_col x = Φ_B x := fun x hx => by
    have hm := hmemB_of_top x hx
    dsimp only [Φ_col]
    split_ifs with h1 h2 h3
    · exact (hΦB_neg x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (by change x 1 < -1 + r₀ / 16 + δ_B; linarith [h1, hδm_le_B, hr1_eq, hδm_pos])).symm
    · exact (hΦB_pos x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (by change 1 - r₀ / 16 - δ_B < x 1; linarith [h2, hδm_le_B, hr1_eq, hδm_pos])).symm
    · exact False.elim (not_lt_of_gt hx.2.2.2.2 h3)
    · rfl
  have hWA_open : IsOpen {y : Euc4 | (collarFromPA y) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) ∧
      |(collarFromPA y) 1| < ρ_A ∧ |(collarFromPA y) 2| < ρ_A ∧ |(collarFromPA y) 3| < ρ_A} := by
    have hq : ∀ k : Fin 4, Continuous (fun y : Euc4 => collarFromPA y k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp collarFromPA_contDiff.continuous
    exact (isOpen_Ioo.preimage (hq 0)).inter
      ((isOpen_lt (hq 1).abs continuous_const).inter
        ((isOpen_lt (hq 2).abs continuous_const).inter (isOpen_lt (hq 3).abs continuous_const)))
  have hWB_open : IsOpen {y : Euc4 | (collarFromPB y) 0 ∈ Set.Ioo (-1 + r₀ / 16 / 2) (1 - r₀ / 16 / 2) ∧
      |(collarFromPB y) 1| < ρ_B ∧ |(collarFromPB y) 2| < ρ_B ∧ |(collarFromPB y) 3| < ρ_B} := by
    have hq : ∀ k : Fin 4, Continuous (fun y : Euc4 => collarFromPB y k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp collarFromPB_contDiff.continuous
    exact (isOpen_Ioo.preimage (hq 0)).inter
      ((isOpen_lt (hq 1).abs continuous_const).inter
        ((isOpen_lt (hq 2).abs continuous_const).inter (isOpen_lt (hq 3).abs continuous_const)))
  have hΦcol_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col U_col0 := by
    rintro x (((hx | hx) | hx) | hx)
    · exact ((hΦneg_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hx.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUneg_open.mem_nhds hx) hΦcol_eq_neg)).contMDiffWithinAt
    · exact ((hΦpos_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hx.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUpos_open.mem_nhds hx) hΦcol_eq_pos)).contMDiffWithinAt
    · exact ((hΦA_sm.contMDiffAt (hWA_open.mem_nhds (hmemA_of_bot x hx))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUbot_open.mem_nhds hx) hΦcol_eq_A)).contMDiffWithinAt
    · exact ((hΦB_sm.contMDiffAt (hWB_open.mem_nhds (hmemB_of_top x hx))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUtop_open.mem_nhds hx) hΦcol_eq_B)).contMDiffWithinAt
  have hΦcol_bij : ∀ x ∈ U_col0, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col x) ∘ Φ_col) x) := by
    rintro x (((hx | hx) | hx) | hx)
    · have hev : (chartAt Euc4 (Φ_col x) ∘ Φ_col) =ᶠ[𝓝 x] (chartAt Euc4 (Φ_neg x) ∘ Φ_neg) :=
        Filter.eventually_of_mem (hUneg_open.mem_nhds hx) fun w hw => by simp [hΦcol_eq_neg w hw, hΦcol_eq_neg x hx]
      rw [hev.fderiv_eq]; exact hΦneg_bij x hx.1
    · have hev : (chartAt Euc4 (Φ_col x) ∘ Φ_col) =ᶠ[𝓝 x] (chartAt Euc4 (Φ_pos x) ∘ Φ_pos) :=
        Filter.eventually_of_mem (hUpos_open.mem_nhds hx) fun w hw => by simp [hΦcol_eq_pos w hw, hΦcol_eq_pos x hx]
      rw [hev.fderiv_eq]; exact hΦpos_bij x hx.1
    · have hev : (chartAt Euc4 (Φ_col x) ∘ Φ_col) =ᶠ[𝓝 x] (chartAt Euc4 (Φ_A x) ∘ Φ_A) :=
        Filter.eventually_of_mem (hUbot_open.mem_nhds hx) fun w hw => by simp [hΦcol_eq_A w hw, hΦcol_eq_A x hx]
      rw [hev.fderiv_eq]
      have hm := hmemA_of_bot x hx
      exact hΦA_bij x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
        ⟨by change -1 + r₀ / 16 ≤ x 1; linarith [hx.1.1, hr1_eq],
         by change x 1 ≤ 1 - r₀ / 16; linarith [hx.1.2, hr1_eq]⟩
    · have hev : (chartAt Euc4 (Φ_col x) ∘ Φ_col) =ᶠ[𝓝 x] (chartAt Euc4 (Φ_B x) ∘ Φ_B) :=
        Filter.eventually_of_mem (hUtop_open.mem_nhds hx) fun w hw => by simp [hΦcol_eq_B w hw, hΦcol_eq_B x hx]
      rw [hev.fderiv_eq]
      have hm := hmemB_of_top x hx
      exact hΦB_bij x hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
        ⟨by change -1 + r₀ / 16 ≤ x 1; linarith [hx.1.1, hr1_eq],
         by change x 1 ≤ 1 - r₀ / 16; linarith [hx.1.2, hr1_eq]⟩
  have hΦcol_F : ∀ s t : ℝ, |s| ≤ 1 + r₁ / 2 → |t| < ρ_m →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) := by
    intro s t hs ht
    have ht16 : |t| < r₀ / 16 := lt_trans (lt_of_lt_of_le ht hρm_le_A) hρA_lt
    by_cases hL : s < -1 + r₁ + δ_m / 2
    · have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 (-1) s t (Or.inr rfl) (by
        rw [abs_le]; dsimp [r₁] at hδm_lt hs hL ⊢
        constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, hδm_lt, hL]) ht16).1
      rw [hΦcol_eq_neg _ ⟨hmem, hL⟩]; exact hΦneg_F s t hmem
    · by_cases hR : 1 - r₁ - δ_m / 2 < s
      · have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 1 s t (Or.inl rfl) (by
          rw [abs_le]; dsimp [r₁] at hδm_lt hs hR ⊢
          constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, hδm_lt, hR]) ht16).1
        rw [hΦcol_eq_pos _ ⟨hmem, hR⟩]; exact hΦpos_F s t hmem
      · have hs_Ioo : s ∈ Set.Ioo (-1 + r₁) (1 - r₁) := ⟨by linarith, by linarith⟩
        have hbot : parabSheetF (WithLp.toLp 2 ![s, t]) ∈ U_bot := by
          refine ⟨hs_Ioo, show |t| < ρ_m from ht, by simp [parabSheetF, hρm_pos],
            by simp [parabSheetF, hρm_pos], ?_⟩
          change s ^ 2 - 1 < 0
          have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
          rw [← sq_abs s]; nlinarith [abs_nonneg s]
        rw [hΦcol_eq_A _ hbot]
        exact hΦA_core s t ⟨by linarith [hs_Ioo.1, hr1_eq], by linarith [hs_Ioo.2, hr1_eq]⟩ (lt_of_lt_of_le ht hρm_le_A)
  have hΦcol_G : ∀ t s : ℝ, |s| ≤ 1 + r₁ / 2 → |t| < ρ_m →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) = f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) := by
    intro t s hs ht
    have ht16 : |t| < r₀ / 16 := lt_trans (lt_of_lt_of_le ht hρm_le_B) hρB_lt
    by_cases hL : s < -1 + r₁ + δ_m / 2
    · have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 (-1) s t (Or.inr rfl) (by
        rw [abs_le]; dsimp [r₁] at hδm_lt hs hL ⊢
        constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, hδm_lt, hL]) ht16).2
      rw [hΦcol_eq_neg _ ⟨hmem, hL⟩]; exact hΦneg_G t s hmem
    · by_cases hR : 1 - r₁ - δ_m / 2 < s
      · have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 1 s t (Or.inl rfl) (by
          rw [abs_le]; dsimp [r₁] at hδm_lt hs hR ⊢
          constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, hδm_lt, hR]) ht16).2
        rw [hΦcol_eq_pos _ ⟨hmem, hR⟩]; exact hΦpos_G t s hmem
      · have hs_Ioo : s ∈ Set.Ioo (-1 + r₁) (1 - r₁) := ⟨by linarith, by linarith⟩
        have htop : parabSheetG (WithLp.toLp 2 ![t, s]) ∈ U_top := by
          refine ⟨hs_Ioo, show |t| < ρ_m from ht, by simp [parabSheetG, hρm_pos],
            by simp [parabSheetG, hρm_pos], ?_⟩
          change 0 < 1 - s ^ 2
          have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
          rw [← sq_abs s]; nlinarith [abs_nonneg s]
        rw [hΦcol_eq_B _ htop]
        exact hΦB_core t s ⟨by linarith [hs_Ioo.1, hr1_eq], by linarith [hs_Ioo.2, hr1_eq]⟩ (lt_of_lt_of_le ht hρm_le_B)
  have hbdry_sub : parabLensBdry4D ⊆ U_col0 := by
    intro x ⟨hx0, hx3, hx1, hx2⟩
    have hx1_Icc : x 1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx1
    by_cases hL : x 1 < -1 + r₁ + δ_m / 2
    · left; left; left
      have hdist : |x 1 - (-1)| ≤ r₀ / 4 := by
        rw [abs_le]; dsimp [r₁] at hδm_lt hL ⊢; constructor <;> linarith [hx1_Icc.1, hL, hδm_lt]
      rcases hx2 with h | h
      · have hxF : x = parabSheetF (WithLp.toLp 2 ![x 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hx0, hx3, h]
        rw [hxF]; exact ⟨(parabSheet_in_corner_ball hr₀_pos hr₀_le_8 (-1) (x 1) 0 (Or.inr rfl) hdist (by simp [hr₀_pos])).1, by simpa [parabSheetF] using hL⟩
      · have hxG : x = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), x 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hx0, hx3, h]
        rw [hxG]; exact ⟨(parabSheet_in_corner_ball hr₀_pos hr₀_le_8 (-1) (x 1) 0 (Or.inr rfl) hdist (by simp [hr₀_pos])).2, by simpa [parabSheetG] using hL⟩
    · by_cases hR : 1 - r₁ - δ_m / 2 < x 1
      · left; left; right
        have hdist : |x 1 - 1| ≤ r₀ / 4 := by
          rw [abs_le]; dsimp [r₁] at hδm_lt hR ⊢; constructor <;> linarith [hx1_Icc.2, hR, hδm_lt]
        rcases hx2 with h | h
        · have hxF : x = parabSheetF (WithLp.toLp 2 ![x 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hx0, hx3, h]
          rw [hxF]; exact ⟨(parabSheet_in_corner_ball hr₀_pos hr₀_le_8 1 (x 1) 0 (Or.inl rfl) hdist (by simp [hr₀_pos])).1, by simpa [parabSheetF] using hR⟩
        · have hxG : x = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), x 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hx0, hx3, h]
          rw [hxG]; exact ⟨(parabSheet_in_corner_ball hr₀_pos hr₀_le_8 1 (x 1) 0 (Or.inl rfl) hdist (by simp [hr₀_pos])).2, by simpa [parabSheetG] using hR⟩
      · have hs_Ioo : x 1 ∈ Set.Ioo (-1 + r₁) (1 - r₁) := ⟨by linarith, by linarith⟩
        have habs1 : |x 1| < 1 := abs_lt.mpr ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
        have hx1sq : x 1 ^ 2 < 1 := by rw [← sq_abs (x 1)]; nlinarith [abs_nonneg (x 1)]
        rcases hx2 with hbot | htop
        · left; right; exact ⟨hs_Ioo, by simp [hx3, hρm_pos], by simp [hbot, hρm_pos], by simp [hx0, hρm_pos], by linarith⟩
        · right; exact ⟨hs_Ioo, by simp [hx0, hρm_pos], by simp [hx3, hρm_pos], by simp [htop, hρm_pos], by linarith⟩
  have hbdry_Uamb : parabLensBdry4D ⊆ U_col0 ∩ Φ_col ⁻¹' U_amb := by
    intro x hx; refine ⟨hbdry_sub hx, ?_⟩
    change Φ_col x ∈ U_amb
    rcases hx with ⟨hx0, hx3, hx1, hx2 | hx2⟩
    · have hxF : x = parabSheetF (WithLp.toLp 2 ![x 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hx0, hx3, hx2]
      rw [hxF, hΦcol_F (x 1) 0 (by linarith) (by simp [hρm_pos])]; exact hαA_U (x 1) (abs_le.mp hx1)
    · have hxG : x = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), x 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hx0, hx3, hx2]
      rw [hxG, hΦcol_G 0 (x 1) (by linarith) (by simp [hρm_pos])]; exact hαB_U (x 1) (abs_le.mp hx1)
  have hbdry_inj : Set.InjOn Φ_col parabLensBdry4D := by
    intro x hx y hy hEq
    rcases hx with ⟨hx0, hx3, hx1, hx2 | hx2⟩ <;> rcases hy with ⟨hy0, hy3, hy1, hy2 | hy2⟩
    · have hxF : x = parabSheetF (WithLp.toLp 2 ![x 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hx0, hx3, hx2]
      have hyF : y = parabSheetF (WithLp.toLp 2 ![y 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hy0, hy3, hy2]
      rw [hxF, hyF, hΦcol_F (x 1) 0 (by linarith) (by simp [hρm_pos]), hΦcol_F (y 1) 0 (by linarith) (by simp [hρm_pos])] at hEq
      have h1 := hαA_inj (abs_le.mp hx1) (abs_le.mp hy1) hEq; rw [hxF, hyF, h1]
    · have hxF : x = parabSheetF (WithLp.toLp 2 ![x 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hx0, hx3, hx2]
      have hyG : y = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), y 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hy0, hy3, hy2]
      rw [hxF, hyG, hΦcol_F (x 1) 0 (by linarith) (by simp [hρm_pos]), hΦcol_G 0 (y 1) (by linarith) (by simp [hρm_pos])] at hEq
      rcases hα_meet (x 1) (abs_le.mp hx1) (y 1) (abs_le.mp hy1) hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [hxF, hyG, h1, h2]; ext i; fin_cases i <;> simp [parabSheetF, parabSheetG])
    · have hxG : x = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), x 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hx0, hx3, hx2]
      have hyF : y = parabSheetF (WithLp.toLp 2 ![y 1, (0 : ℝ)]) := by ext i; fin_cases i <;> simp [parabSheetF, hy0, hy3, hy2]
      rw [hxG, hyF, hΦcol_G 0 (x 1) (by linarith) (by simp [hρm_pos]), hΦcol_F (y 1) 0 (by linarith) (by simp [hρm_pos])] at hEq
      rcases hα_meet (y 1) (abs_le.mp hy1) (x 1) (abs_le.mp hx1) hEq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [hxG, hyF, h1, h2]; ext i; fin_cases i <;> simp [parabSheetF, parabSheetG])
    · have hxG : x = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), x 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hx0, hx3, hx2]
      have hyG : y = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), y 1]) := by ext i; fin_cases i <;> simp [parabSheetG, hy0, hy3, hy2]
      rw [hxG, hyG, hΦcol_G 0 (x 1) (by linarith) (by simp [hρm_pos]), hΦcol_G 0 (y 1) (by linarith) (by simp [hρm_pos])] at hEq
      have h1 := hαB_inj (abs_le.mp hx1) (abs_le.mp hy1) hEq; rw [hxG, hyG, h1]
  let U_amb_pre : Set Euc4 := U_col0 ∩ Φ_col ⁻¹' U_amb
  have hUamb_pre_open : IsOpen U_amb_pre := hΦcol_sm.continuousOn.isOpen_inter_preimage hUcol0_open hU_amb
  obtain ⟨ρ_emb, hρemb_pos, hρemb_sub, hρemb_inj⟩ :=
    exists_open_nhds_injOn_of_compact_immersion isCompact_parabLensBdry4D hUamb_pre_open hbdry_Uamb
      (hΦcol_sm.mono Set.inter_subset_left) (fun z hz => hΦcol_bij z hz.1) hbdry_inj
  let ρ_c : ℝ := min (min ρ_emb (min r₁ ρ_m)) (δ₀ / 4)
  have hρc_pos : 0 < ρ_c := lt_min (lt_min hρemb_pos (lt_min hr₁_pos hρm_pos)) (by linarith)
  have hρc_lt : ρ_c < δ₀ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hρc_sub_emb : Metric.thickening ρ_c parabLensBdry4D ⊆ Metric.thickening ρ_emb parabLensBdry4D :=
    Metric.thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _
  have hρc_le_r1 : ρ_c ≤ r₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρc_le_ρm : ρ_c ≤ ρ_m := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨ρ_c, Φ_col, hρc_pos, hρc_lt,
    hΦcol_sm.mono (hρc_sub_emb.trans (hρemb_sub.trans Set.inter_subset_left)),
    hρemb_inj.mono hρc_sub_emb,
    fun z hz => hΦcol_bij z (hρemb_sub (hρc_sub_emb hz)).1,
    by rintro _ ⟨z, hz, rfl⟩; exact (hρemb_sub (hρc_sub_emb hz)).2,
    fun s t hs ht => hΦcol_F s t (by linarith) (by linarith),
    fun t s hs ht => hΦcol_G t s (by linarith) (by linarith)⟩

/-- **Smooth 4D Whitney Circle Collar Chart (`exists_whitney_circle_collar_chart_4d`)**:
Given two `C^∞` framed strips `f_A, f_B : Euc4 → M` on open neighborhoods of `[-1-δ₀, 1+δ₀] × [-δ₀, δ₀]³`
and `[-δ₀, δ₀] × [-1-δ₀, 1+δ₀] × [-δ₀, δ₀]²` whose core arcs `α_A(s) = f_A(s, 0, 0, 0)` and
`α_B(s) = f_B(0, s, 0, 0)` form an embedded Whitney circle inside an open set `U_amb ⊆ M` with
opposite transverse intersection signs `+1` at `s = +1` (`p_pos`) and `-1` at `s = -1` (`p_neg`),
constructs a SINGLE `C^∞` 4D embedding `Φ_col : U_col → U_amb` on an open `ρ_c`-thickening of
`parabLensBdry4D` such that:
1. `Φ_col (parabSheetF (s, t)) = f_A (s, t, 0, 0)` for all `|s| ≤ 1 + ρ_c/4, |t| < ρ_c/4`,
2. `Φ_col (parabSheetG (t, s)) = f_B (t, s, 0, 0)` for all `|s| ≤ 1 + ρ_c/4, |t| < ρ_c/4`! -/
theorem exists_whitney_circle_collar_chart_4d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U_amb : Set M} (hU_amb : IsOpen U_amb)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (_hδ₀_lt : δ₀ < 1 / 4)
    {f_A f_B : Euc4 → M}
    (hfA_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_A
      {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀})
    (hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B
      {z : Euc4 | |z 0| < δ₀ ∧ |z 1| < 1 + δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀})
    (hfA_bij : ∀ z, |z 0| < 1 + δ₀ → |z 1| < δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_A z) ∘ f_A) z))
    (hfB_bij : ∀ z, |z 0| < δ₀ → |z 1| < 1 + δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z))
    (hmeet_neg : f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]))
    (hmeet_pos : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))
    (hαA_inj : Set.InjOn (fun s : ℝ => f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])) (Set.Icc (-1) 1))
    (hαB_inj : Set.InjOn (fun s : ℝ => f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0])) (Set.Icc (-1) 1))
    (hα_meet : ∀ s₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ s₂ ∈ Set.Icc (-1 : ℝ) 1,
      f_A (WithLp.toLp 2 ![s₁, (0 : ℝ), 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), s₂, 0, 0]) →
      (s₁ = -1 ∧ s₂ = -1) ∨ (s₁ = 1 ∧ s₂ = 1))
    (hαA_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1, f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) ∈ U_amb)
    (hαB_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1, f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]) ∈ U_amb)
    (hsign_pos : manifoldTransverseSign4D orient
      (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]))
      (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]))
      (WithLp.toLp 2 ![(1 : ℝ), 0]) (WithLp.toLp 2 ![(0 : ℝ), 1]) = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]))
      (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]))
      (WithLp.toLp 2 ![(-1 : ℝ), 0]) (WithLp.toLp 2 ![(0 : ℝ), -1]) = -1) :
    ∃ (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < δ₀ / 2 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_amb ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) = f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) := by
  classical
  let V_A : Set Euc4 := {z : Euc4 | |z 0| < 1 + δ₀ ∧ |z 1| < δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
  let V_B : Set Euc4 := {z : Euc4 | |z 0| < δ₀ ∧ |z 1| < 1 + δ₀ ∧ |z 2| < δ₀ ∧ |z 3| < δ₀}
  have hVA_open : IsOpen V_A := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt (hp 0).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  have hVB_open : IsOpen V_B := by
    have hp : ∀ k : Fin 4, Continuous (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt (hp 0).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_lt (hp 3).abs continuous_const)))
  let cA : Euc 2 → M := fun p => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
  let cB : Euc 2 → M := fun q => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])
  -- Step 1: Corner charts `Φ_pos` and `Φ_neg` with `immersionOrientSign = +1`!
  obtain ⟨r_pos, hr_pos_gt, hr_pos_lt, hΦpos_sm, hΦpos_bij, hΦpos_sign, hΦpos_F, hΦpos_G⟩ :=
    whitney_corner_collar_chart_4d orient hδ₀ hfA_sm hfB_sm 1 (Or.inl rfl)
      (f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0])) rfl hmeet_pos.symm
      (by simpa [show ((0 : ℝ) < 1) by norm_num] using hsign_pos)
  obtain ⟨r_neg, hr_neg_gt, hr_neg_lt, hΦneg_sm, hΦneg_bij, hΦneg_sign, hΦneg_F, hΦneg_G⟩ :=
    whitney_corner_collar_chart_4d orient hδ₀ hfA_sm hfB_sm (-1) (Or.inr rfl)
      (f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0])) rfl hmeet_neg.symm
      (by simpa [show ¬ ((0 : ℝ) < -1) by norm_num] using hsign_neg)
  let Φ_pos : Euc4 → M := fun x =>
    (chartAt Euc4 (f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]))).symm
      ((chartAt Euc4 (f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0])) (cA (WithLp.toLp 2 ![1 * Real.sqrt (1 - parabToHalfTransv x 0), parabToHalfTransv x 1])) +
        chartAt Euc4 (f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0])) (cB (WithLp.toLp 2 ![parabToHalfTransv x 3, 1 * Real.sqrt (1 - parabToHalfTransv x 2)])) -
        chartAt Euc4 (f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0])) (f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]))))
  let Φ_neg : Euc4 → M := fun x =>
    (chartAt Euc4 (f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]))).symm
      ((chartAt Euc4 (f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0])) (cA (WithLp.toLp 2 ![(-1) * Real.sqrt (1 - parabToHalfTransv x 0), parabToHalfTransv x 1])) +
        chartAt Euc4 (f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0])) (cB (WithLp.toLp 2 ![parabToHalfTransv x 3, (-1) * Real.sqrt (1 - parabToHalfTransv x 2)])) -
        chartAt Euc4 (f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0])) (f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]))))
  let r₀ : ℝ := min (min r_pos r_neg) (1 / 8)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr_pos_gt hr_neg_gt) (by norm_num)
  have hr₀_le_pos : r₀ ≤ r_pos := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le_neg : r₀ ≤ r_neg := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_le_8 : r₀ ≤ 1 / 8 := min_le_right _ _
  have hstrip_bridge := whitney_strip_bridge_collar_chart_4d orient hδ₀ hr₀_pos hr₀_le_8
    (hΦpos_sm.mono (Metric.ball_subset_ball hr₀_le_pos))
    (fun x hx => hΦpos_bij x (Metric.ball_subset_ball hr₀_le_pos hx))
    (fun x hx => hΦpos_sign x (Metric.ball_subset_ball hr₀_le_pos hx))
    (hΦneg_sm.mono (Metric.ball_subset_ball hr₀_le_neg))
    (fun x hx => hΦneg_bij x (Metric.ball_subset_ball hr₀_le_neg hx))
    (fun x hx => hΦneg_sign x (Metric.ball_subset_ball hr₀_le_neg hx))
  -- Step 3: Orient `f_A` and swapped `f_B` positively on `V_A`, and call `hstrip_bridge` TWICE!
  obtain ⟨g_A, hgA_core, hgA_sm, hgA_bij, hgA_sign⟩ :=
    whitney_collar_orient_pos_strip_4d orient hδ₀ f_A hfA_sm (fun z hz => hfA_bij z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
  let swap01 : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        if k = 0 then EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
        else if k = 1 then EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
        else EuclideanSpace.proj (𝕜 := ℝ) k)
  have hswap01_apply : ∀ z : Euc4, swap01 z = WithLp.toLp 2 ![z 1, z 0, z 2, z 3] := fun z => by
    ext i; fin_cases i <;> simp [swap01]
  have hswap01_inv : ∀ z : Euc4, swap01 (swap01 z) = z := fun z => by
    ext i; fin_cases i <;> simp [hswap01_apply]
  have hswap_maps : Set.MapsTo swap01 V_A V_B := fun z hz => by
    rw [hswap01_apply]; exact ⟨hz.2.1, hz.1, hz.2.2.1, hz.2.2.2⟩
  let fB_sw : Euc4 → M := f_B ∘ swap01
  have hfBsw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fB_sw V_A :=
    hfB_sm.comp swap01.contDiff.contMDiff.contMDiffOn hswap_maps
  have hfBsw_bij : ∀ z ∈ V_A, Function.Bijective (fderiv ℝ (chartAt Euc4 (fB_sw z) ∘ fB_sw) z) := fun z hz => by
    have hda : DifferentiableAt ℝ (chartAt Euc4 (f_B (swap01 z)) ∘ f_B) (swap01 z) :=
      (contDiffAt_chart_comp_of_contMDiffAt (hfB_sm.contMDiffAt (hVB_open.mem_nhds (hswap_maps hz)))).differentiableAt (by simp)
    have hchain : fderiv ℝ (chartAt Euc4 (fB_sw z) ∘ fB_sw) z =
        (fderiv ℝ (chartAt Euc4 (f_B (swap01 z)) ∘ f_B) (swap01 z)).comp swap01 :=
      (hda.hasFDerivAt.comp z swap01.hasFDerivAt).fderiv
    rw [hchain]
    have hsb := hswap_maps hz
    exact (hfB_bij (swap01 z) hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2).comp
      ⟨fun a b hab => by simpa [hswap01_inv] using congrArg swap01 hab,
       fun y => ⟨swap01 y, hswap01_inv y⟩⟩
  obtain ⟨g_B, hgB_core, hgB_sm, hgB_bij, hgB_sign⟩ :=
    whitney_collar_orient_pos_strip_4d orient hδ₀ fB_sw hfBsw_sm hfBsw_bij
  -- Invoke `hstrip_bridge` for `A` and `B`!
  obtain ⟨δ_A, ρ_A, Φ_A, hδA_pos, hδA_lt, hρA_pos, hρA_lt, hΦA_sm, hΦA_core, hΦA_neg, hΦA_pos, hΦA_bij⟩ :=
    hstrip_bridge g_A collarToPA collarFromPA hgA_sm hgA_bij
      (fun x hx y hy hEq => by
        have hx' : x = WithLp.toLp 2 ![x 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [hx.2.1, hx.2.2.1, hx.2.2.2]
        have hy' : y = WithLp.toLp 2 ![y 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [hy.2.1, hy.2.2.1, hy.2.2.2]
        rw [hx', hy', hgA_core, hgA_core] at hEq
        have h0 := hαA_inj hx.1 hy.1 hEq
        rw [hx', hy', h0])
      hgA_sign collarToPA_contDiff collarFromPA_contDiff
      collarFromPA_collarToPA collarToPA_collarFromPA collarToPA_det_pos
      (fun s t hs ht => by
        have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 1 s t (Or.inl rfl)
          (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) ht).1
        rw [collarToPA_parabSheetF]
        exact ⟨hmem, (hΦpos_F s t (Metric.ball_subset_ball hr₀_le_pos hmem)).trans (hgA_core s t).symm⟩)
      (fun s t hs ht => by
        have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 (-1) s t (Or.inr rfl)
          (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) ht).1
        rw [collarToPA_parabSheetF]
        exact ⟨hmem, (hΦneg_F s t (Metric.ball_subset_ball hr₀_le_neg hmem)).trans (hgA_core s t).symm⟩)
  obtain ⟨δ_B, ρ_B, Φ_B, hδB_pos, hδB_lt, hρB_pos, hρB_lt, hΦB_sm, hΦB_core, hΦB_neg, hΦB_pos, hΦB_bij⟩ :=
    hstrip_bridge g_B collarToPB collarFromPB hgB_sm hgB_bij
      (fun x hx y hy hEq => by
        have hx' : x = WithLp.toLp 2 ![x 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [hx.2.1, hx.2.2.1, hx.2.2.2]
        have hy' : y = WithLp.toLp 2 ![y 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [hy.2.1, hy.2.2.1, hy.2.2.2]
        rw [hx', hy', hgB_core, hgB_core] at hEq
        have hEq' : f_B (WithLp.toLp 2 ![(0 : ℝ), x 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), y 0, 0, 0]) := by
          simpa [fB_sw, hswap01_apply] using hEq
        have h0 := hαB_inj hx.1 hy.1 hEq'
        rw [hx', hy', h0])
      hgB_sign collarToPB_contDiff collarFromPB_contDiff
      collarFromPB_collarToPB collarToPB_collarFromPB collarToPB_det_pos
      (fun s t hs ht => by
        have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 1 s t (Or.inl rfl)
          (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) ht).2
        rw [collarToPB_parabSheetG]
        have hgBeq : g_B (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = cB (WithLp.toLp 2 ![t, s]) := by
          rw [hgB_core]; dsimp only [fB_sw, cB, Function.comp_def]; rw [hswap01_apply]; rfl
        exact ⟨hmem, (hΦpos_G t s (Metric.ball_subset_ball hr₀_le_pos hmem)).trans hgBeq.symm⟩)
      (fun s t hs ht => by
        have hmem := (parabSheet_in_corner_ball hr₀_pos hr₀_le_8 (-1) s t (Or.inr rfl)
          (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) ht).2
        rw [collarToPB_parabSheetG]
        have hgBeq : g_B (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) = cB (WithLp.toLp 2 ![t, s]) := by
          rw [hgB_core]; dsimp only [fB_sw, cB, Function.comp_def]; rw [hswap01_apply]; rfl
        exact ⟨hmem, (hΦneg_G t s (Metric.ball_subset_ball hr₀_le_neg hmem)).trans hgBeq.symm⟩)
  -- Step 4: Delegate gluing of the 4 charts to `whitney_collar_glue_4charts_4d`!
  exact whitney_collar_glue_4charts_4d hU_amb hδ₀ hr₀_pos hr₀_le_8 hδA_pos hδA_lt hρA_pos hρA_lt
    hδB_pos hρB_pos hρB_lt hαA_inj hαB_inj hα_meet hαA_U hαB_U
    (hΦpos_sm.mono (Metric.ball_subset_ball hr₀_le_pos))
    (fun x hx => hΦpos_bij x (Metric.ball_subset_ball hr₀_le_pos hx))
    (fun s t hm => hΦpos_F s t (Metric.ball_subset_ball hr₀_le_pos hm))
    (fun t s hm => hΦpos_G t s (Metric.ball_subset_ball hr₀_le_pos hm))
    (hΦneg_sm.mono (Metric.ball_subset_ball hr₀_le_neg))
    (fun x hx => hΦneg_bij x (Metric.ball_subset_ball hr₀_le_neg hx))
    (fun s t hm => hΦneg_F s t (Metric.ball_subset_ball hr₀_le_neg hm))
    (fun t s hm => hΦneg_G t s (Metric.ball_subset_ball hr₀_le_neg hm))
    hΦA_sm
    (fun s t hs ht => by
      rw [← collarToPA_parabSheetF, hΦA_core s t ⟨by linarith [hs.1], by linarith [hs.2]⟩ ht, hgA_core])
    (fun x h0 h1 h2 h3 hlt => hΦA_neg x ⟨h0, h1, h2, h3⟩ hlt)
    (fun x h0 h1 h2 h3 hgt => hΦA_pos x ⟨h0, h1, h2, h3⟩ hgt)
    (fun x h0 h1 h2 h3 hcc => hΦA_bij x ⟨h0, h1, h2, h3⟩ hcc)
    hΦB_sm
    (fun t s hs ht => by
      rw [← collarToPB_parabSheetG, hΦB_core s t ⟨by linarith [hs.1], by linarith [hs.2]⟩ ht, hgB_core]
      dsimp only [fB_sw, Function.comp_def]; rw [hswap01_apply]; rfl)
    (fun x h0 h1 h2 h3 hlt => hΦB_neg x ⟨h0, h1, h2, h3⟩ hlt)
    (fun x h0 h1 h2 h3 hgt => hΦB_pos x ⟨h0, h1, h2, h3⟩ hgt)
    (fun x h0 h1 h2 h3 hcc => hΦB_bij x ⟨h0, h1, h2, h3⟩ hcc)

end WhitneyCircleCollarChart

end Poincare4DModern.Core

