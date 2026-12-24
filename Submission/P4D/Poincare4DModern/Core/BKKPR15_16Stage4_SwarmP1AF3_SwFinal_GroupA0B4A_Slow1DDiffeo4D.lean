/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B_NeckSafeV3BCenteredTorPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B4A: Odd `C^∞` 1D Slow-`z₃` Diffeomorphism & Shared Drop Profiles (`SwFinal_GroupA0B4A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4A_Slow1DDiffeo4D`)

Defines shared `#570` profiles `swA0B4PhiY`, `swA0B4Z2Drop`, `swA0B4DFade` and proves
`swFinalGroupA0B4_1d_slowDiffeo`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Slow1DDiffeo

/-- Shared `z₃`-profile bump `φ_y` (`= 1` on `|t| ≤ 1/256`, `= 0` on `|t| ≥ 3/256`). -/
def swA0B4PhiY (t : ℝ) : ℝ :=
  swV3BGlue04Bump1D (-(1 / 256)) (1 / 256) (1 / 128) t

/-- Shared `z₂`-drop height `5/4 - (1/8) * φ_y t ∈ [9/8, 5/4]`. -/
def swA0B4Z2Drop (t : ℝ) : ℝ :=
  5 / 4 - (1 / 8 : ℝ) * swA0B4PhiY t

/-- Shared `g₃`-fade denominator from `SwFinal_GroupA0B`. -/
def swA0B4DFade (z₂ : ℝ) : ℝ :=
  1 - (1 - 9 * (1 / 4096 : ℝ)) * swV3BGlue04Bump1D (143 / 128) (147 / 128) (1 / 128) z₂

lemma swA0B4Z2Drop_bounds (t : ℝ) : 9 / 8 ≤ swA0B4Z2Drop t ∧ swA0B4Z2Drop t ≤ 5 / 4 := by
  have hb := swV3BGlue04Bump1D_bounds (-(1 / 256)) (1 / 256) (1 / 128) t
  unfold swA0B4Z2Drop swA0B4PhiY; exact ⟨by linarith, by linarith⟩

/-- **Odd `C^∞` 1D Slow-`z₃` Diffeomorphism (`swFinalGroupA0B4_1d_slowDiffeo`)**. -/
theorem swFinalGroupA0B4_1d_slowDiffeo
    {u₁_star R_s ε_y : ℝ}
    (_hu_lo : 1 / 256 < u₁_star) (_hu_hi : u₁_star < 3 / 256)
    (hRs0 : 0 < R_s) (hRs_hi : R_s < 1 / 256)
    (hε0 : 0 < ε_y) (hε1 : ε_y ≤ 1)
    (hlo_in : 1 / 256 < u₁_star - ε_y * R_s) (hhi_in : u₁_star + ε_y * R_s < 3 / 256) :
    ∃ (h_y : ℝ → ℝ) (ε_0 : ℝ),
      0 < ε_0 ∧ ε_0 ≤ 1 ∧
      ContDiff ℝ ∞ h_y ∧
      (∀ y : ℝ, ε_0 ≤ deriv h_y y) ∧
      (∀ y : ℝ, h_y (-y) = -h_y y) ∧
      (∀ y : ℝ, (|y| ≤ 1 / 256 ∨ 3 / 256 ≤ |y|) → h_y y = y) ∧
      (∀ y ∈ Icc (1 / 128 - R_s) (1 / 128 + R_s), h_y y = u₁_star + ε_y * (y - 1 / 128)) ∧
      (∀ y ∈ Ioo (1 / 256) (3 / 256), h_y y ∈ Ioo (1 / 256) (3 / 256)) := by
  let a : ℝ := 1 / 256
  let c_l : ℝ := 1 / 128 - R_s
  let c_r : ℝ := 1 / 128 + R_s
  let b : ℝ := 3 / 256
  have ha_cl : a < c_l := by dsimp only [a, c_l]; linarith [hRs_hi]
  have hcl_cr : c_l < c_r := by dsimp only [c_l, c_r]; linarith
  have hcr_b : c_r < b := by dsimp only [c_r, b]; linarith [hRs_hi]
  let gap_L : ℝ := u₁_star - ε_y * R_s - a
  let gap_R : ℝ := b - (u₁_star + ε_y * R_s)
  have hgapL : 0 < gap_L := sub_pos.mpr hlo_in
  have hgapR : 0 < gap_R := sub_pos.mpr hhi_in
  let η : ℝ := min (min ((c_l - a) / 8) ((b - c_r) / 8)) (min (gap_L / 8) (gap_R / 8))
  have hη0 : 0 < η :=
    lt_min (lt_min (div_pos (sub_pos.mpr ha_cl) (by norm_num)) (div_pos (sub_pos.mpr hcr_b) (by norm_num)))
      (lt_min (div_pos hgapL (by norm_num)) (div_pos hgapR (by norm_num)))
  have hη_cl : 8 * η ≤ c_l - a := by
    have hle : η ≤ (c_l - a) / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 8)).mp hle
  have hη_cr : 8 * η ≤ b - c_r := by
    have hle : η ≤ (b - c_r) / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 8)).mp hle
  have hη_gL : 8 * η ≤ gap_L := by
    have hle : η ≤ gap_L / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hη_gR : 8 * η ≤ gap_R := by
    have hle : η ≤ gap_R / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  let ε_0 : ℝ := min (ε_y / 2) (min (gap_L / 4) (gap_R / 4))
  have hε0_pos : 0 < ε_0 :=
    lt_min (div_pos hε0 (by norm_num)) (lt_min (div_pos hgapL (by norm_num)) (div_pos hgapR (by norm_num)))
  have hε0_le : ε_0 ≤ ε_y / 2 := min_le_left _ _
  have hε0_gL : 4 * ε_0 ≤ gap_L := by
    have hle : ε_0 ≤ gap_L / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hε0_gR : 4 * ε_0 ≤ gap_R := by
    have hle : ε_0 ≤ gap_R / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  let β_ab : ℝ → ℝ := swV3BGlue04Bump1D (a + η) (b - η) η
  let β_mid : ℝ → ℝ := swV3BGlue04Bump1D c_l c_r η
  let g_base : ℝ → ℝ := fun t => 1 - (1 - ε_0) * β_ab t + (ε_y - ε_0) * β_mid t
  let φ_L : ℝ → ℝ := swV3BGlue04Bump1D (a + 3 * η) (a + 4 * η) η
  let φ_R : ℝ → ℝ := swV3BGlue04Bump1D (b - 4 * η) (b - 3 * η) η
  have hgb_cd : ContDiff ℝ ∞ g_base :=
    (contDiff_const.sub (contDiff_const.mul (swV3BGlue04Bump1D_contDiff _ _ _))).add
      (contDiff_const.mul (swV3BGlue04Bump1D_contDiff _ _ _))
  have hφL_cd : ContDiff ℝ ∞ φ_L := swV3BGlue04Bump1D_contDiff _ _ _
  have hφR_cd : ContDiff ℝ ∞ φ_R := swV3BGlue04Bump1D_contDiff _ _ _
  have hgb_lo (t : ℝ) : ε_0 ≤ g_base t := by
    have h1 := swV3BGlue04Bump1D_bounds (a + η) (b - η) η t
    have h2 := swV3BGlue04Bump1D_bounds c_l c_r η t
    dsimp only [g_base, β_ab, β_mid]; nlinarith
  have hgb_hi (t : ℝ) : g_base t ≤ 1 := by
    have h1 := swV3BGlue04Bump1D_bounds (a + η) (b - η) η t
    have h2 := swV3BGlue04Bump1D_bounds c_l c_r η t
    by_cases ht : a + η ≤ t ∧ t ≤ b - η
    · dsimp only [g_base, β_ab, β_mid]; rw [swV3BGlue04Bump1D_eq_one hη0 ht.1 ht.2]; nlinarith
    · have h0 : β_mid t = 0 := swV3BGlue04Bump1D_eq_zero hη0 (by
        rw [not_and_or, not_le, not_le] at ht; rcases ht with h | h <;> [left; right] <;> linarith)
      dsimp only [g_base]; rw [h0, mul_zero, add_zero]; dsimp only [β_ab]; nlinarith
  have hint_pos_bump : ∀ {p q l r : ℝ}, p ≤ l → l < r → r ≤ q →
      ∀ {f : ℝ → ℝ}, Continuous f → (∀ t, 0 ≤ f t) → (∀ t ∈ Icc l r, f t = 1) →
      r - l ≤ ∫ t in p..q, f t := by
    intro p q l r hpl hlr hrq f hfc hf0 hf1
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) p l)
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) l r)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) p r)
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) r q)).symm
    have hp1 : 0 ≤ ∫ t in p..l, f t := intervalIntegral.integral_nonneg hpl fun t _ => hf0 t
    have hp3 : 0 ≤ ∫ t in r..q, f t := intervalIntegral.integral_nonneg hrq fun t _ => hf0 t
    have hp2 : ∫ t in l..r, f t = r - l := by
      have hEq : ∫ t in l..r, f t = ∫ _ in l..r, (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le hlr.le] at ht; exact hf1 t ht
      rw [hEq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have hIφL_ge : η ≤ ∫ t in a..c_l, φ_L t := by
    have h := hint_pos_bump (p := a) (q := c_l) (l := a + 3 * η) (r := a + 4 * η)
      (by linarith) (by linarith) (by linarith) hφL_cd.continuous
      (fun t => (swV3BGlue04Bump1D_bounds _ _ _ t).1)
      (fun t ht => swV3BGlue04Bump1D_eq_one hη0 ht.1 ht.2)
    linarith
  have hIφR_ge : η ≤ ∫ t in c_r..b, φ_R t := by
    have h := hint_pos_bump (p := c_r) (q := b) (l := b - 4 * η) (r := b - 3 * η)
      (by linarith) (by linarith) (by linarith) hφR_cd.continuous
      (fun t => (swV3BGlue04Bump1D_bounds _ _ _ t).1)
      (fun t ht => swV3BGlue04Bump1D_eq_one hη0 ht.1 ht.2)
    linarith
  have hIbaseL_lt : ∫ t in a..c_l, g_base t < gap_L := by
    have hc := hgb_cd.continuous
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) a (a + η))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (a + η) (c_l - η))).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) a (c_l - η))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (c_l - η) c_l)).symm
    have h1 : ∫ t in a..(a + η), g_base t ≤ η := by
      calc ∫ t in a..(a + η), g_base t ≤ ∫ _ in a..(a + η), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ => hgb_hi t
        _ = η := by simp
    have h2 : ∫ t in (a + η)..(c_l - η), g_base t ≤ ε_0 := by
      have hEq : ∫ t in (a + η)..(c_l - η), g_base t = ∫ _ in (a + η)..(c_l - η), ε_0 :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith)] at ht
          dsimp only [g_base, β_ab, β_mid]
          rw [swV3BGlue04Bump1D_eq_one hη0 ht.1 (by linarith [ht.2]),
            swV3BGlue04Bump1D_eq_zero hη0 (Or.inl ht.2)]; ring
      rw [hEq, intervalIntegral.integral_const, smul_eq_mul]
      have hlen : c_l - η - (a + η) ≤ 1 := by dsimp [a, c_l]; linarith
      nlinarith
    have h3 : ∫ t in (c_l - η)..c_l, g_base t ≤ η := by
      calc ∫ t in (c_l - η)..c_l, g_base t ≤ ∫ _ in (c_l - η)..c_l, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ => hgb_hi t
        _ = η := by simp
    linarith
  have hIbaseR_lt : ∫ t in c_r..b, g_base t < gap_R := by
    have hc := hgb_cd.continuous
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) c_r (c_r + η))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (c_r + η) (b - η))).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) c_r (b - η))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (b - η) b)).symm
    have h1 : ∫ t in c_r..(c_r + η), g_base t ≤ η := by
      calc ∫ t in c_r..(c_r + η), g_base t ≤ ∫ _ in c_r..(c_r + η), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ => hgb_hi t
        _ = η := by simp
    have h2 : ∫ t in (c_r + η)..(b - η), g_base t ≤ ε_0 := by
      have hEq : ∫ t in (c_r + η)..(b - η), g_base t = ∫ _ in (c_r + η)..(b - η), ε_0 :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith)] at ht
          dsimp only [g_base, β_ab, β_mid]
          rw [swV3BGlue04Bump1D_eq_one hη0 (by linarith [ht.1]) ht.2,
            swV3BGlue04Bump1D_eq_zero hη0 (Or.inr ht.1)]; ring
      rw [hEq, intervalIntegral.integral_const, smul_eq_mul]
      have hlen : b - η - (c_r + η) ≤ 1 := by dsimp [b, c_r]; linarith
      nlinarith
    have h3 : ∫ t in (b - η)..b, g_base t ≤ η := by
      calc ∫ t in (b - η)..b, g_base t ≤ ∫ _ in (b - η)..b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ => hgb_hi t
        _ = η := by simp
    linarith
  set A_L : ℝ := (gap_L - ∫ t in a..c_l, g_base t) / (∫ t in a..c_l, φ_L t)
  set A_R : ℝ := (gap_R - ∫ t in c_r..b, g_base t) / (∫ t in c_r..b, φ_R t)
  have hAL0 : 0 < A_L := div_pos (by linarith) (by linarith)
  have hAR0 : 0 < A_R := div_pos (by linarith) (by linarith)
  let g : ℝ → ℝ := fun t => g_base t + A_L * φ_L t + A_R * φ_R t
  let g_sym : ℝ → ℝ := fun t => g t + g (-t) - 1
  let h_y : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, g_sym t
  have hg_cd : ContDiff ℝ ∞ g := (hgb_cd.add (contDiff_const.mul hφL_cd)).add (contDiff_const.mul hφR_cd)
  have hgs_cd : ContDiff ℝ ∞ g_sym := (hg_cd.add (hg_cd.comp contDiff_neg)).sub contDiff_const
  have hg_out (t : ℝ) (ht : t ≤ a ∨ b ≤ t) : g t = 1 := by
    have h1 : β_ab t = 0 := swV3BGlue04Bump1D_eq_zero hη0 (by rcases ht with h | h <;> [left; right] <;> linarith)
    have h2 : β_mid t = 0 := swV3BGlue04Bump1D_eq_zero hη0 (by rcases ht with h | h <;> [left; right] <;> linarith)
    have h3 : φ_L t = 0 := swV3BGlue04Bump1D_eq_zero hη0 (by rcases ht with h | h <;> [left; right] <;> linarith)
    have h4 : φ_R t = 0 := swV3BGlue04Bump1D_eq_zero hη0 (by rcases ht with h | h <;> [left; right] <;> linarith)
    dsimp only [g, g_base]; rw [h1, h2, h3, h4]; ring
  have hgs_even (t : ℝ) : g_sym (-t) = g_sym t := by dsimp only [g_sym]; rw [neg_neg]; ring
  have hgs_nonneg_eq (t : ℝ) (ht : 0 ≤ t) : g_sym t = g t := by
    dsimp only [g_sym]; rw [hg_out (-t) (Or.inl (by dsimp [a]; linarith))]; ring
  have hgs_ge (t : ℝ) : ε_0 ≤ g_sym t := by
    have hpos (s : ℝ) (hs : 0 ≤ s) : ε_0 ≤ g_sym s := by
      rw [hgs_nonneg_eq s hs]; dsimp only [g]
      have hL := (swV3BGlue04Bump1D_bounds (a + 3 * η) (a + 4 * η) η s).1
      have hR := (swV3BGlue04Bump1D_bounds (b - 4 * η) (b - 3 * η) η s).1
      nlinarith [hgb_lo s]
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · rw [← hgs_even t]; exact hpos (-t) (by linarith)
  have hhy_deriv (y : ℝ) : HasDerivAt h_y (g_sym y) y :=
    intervalIntegral.integral_hasDerivAt_right (hgs_cd.continuous.intervalIntegrable 0 y)
      (hgs_cd.continuous.stronglyMeasurableAtFilter _ _) hgs_cd.continuous.continuousAt
  have hhy_cd : ContDiff ℝ ∞ h_y := by
    rw [contDiff_infty]; intro n; cases n with
    | zero => rw [Nat.cast_zero, contDiff_zero]; exact continuous_iff_continuousAt.mpr fun y => (hhy_deriv y).continuousAt
    | succ k =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hhy_deriv y).differentiableAt, by simp, ?_⟩
      have hEq : deriv h_y = g_sym := funext fun y => (hhy_deriv y).deriv
      rw [hEq]; exact hgs_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hhy_odd (y : ℝ) : h_y (-y) = -h_y y := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := y) g_sym
    simp only [neg_zero] at h1
    have h2 : ∫ t in (0 : ℝ)..y, g_sym (-t) = ∫ t in (0 : ℝ)..y, g_sym t :=
      intervalIntegral.integral_congr fun t _ => hgs_even t
    rw [intervalIntegral.integral_symm 0 (-y)] at h1
    dsimp only [h_y]; linarith
  have hhy_le_a (y : ℝ) (hy0 : 0 ≤ y) (hya : y ≤ a) : h_y y = y := by
    have hEq : ∫ t in (0 : ℝ)..y, g_sym t = ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hy0] at ht
        rw [hgs_nonneg_eq t ht.1, hg_out t (Or.inl (ht.2.trans hya))]
    dsimp only [h_y]; rw [hEq]; simp
  have hhy_cl : h_y c_l = u₁_star - ε_y * R_s := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) a c_l)).symm
    have hI : ∫ t in a..c_l, g_sym t = gap_L := by
      have h1 : ∫ t in a..c_l, g_sym t = ∫ t in a..c_l, g t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le ha_cl.le] at ht; exact hgs_nonneg_eq t (by dsimp [a] at *; linarith [ht.1])
      have hφR0 : ∫ t in a..c_l, φ_R t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [Set.uIcc_of_le ha_cl.le] at ht
          exact swV3BGlue04Bump1D_eq_zero hη0 (Or.inl (by linarith [ht.2]))]; simp
      rw [h1]; dsimp only [g]
      have hi1 : IntervalIntegrable (fun t => g_base t + A_L * φ_L t) MeasureTheory.volume a c_l :=
        (hgb_cd.continuous.add (continuous_const.mul hφL_cd.continuous)).intervalIntegrable a c_l
      have hi2 : IntervalIntegrable (fun t => A_R * φ_R t) MeasureTheory.volume a c_l :=
        (continuous_const.mul hφR_cd.continuous).intervalIntegrable a c_l
      have hi3 : IntervalIntegrable (fun t => A_L * φ_L t) MeasureTheory.volume a c_l :=
        (continuous_const.mul hφL_cd.continuous).intervalIntegrable a c_l
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_add (hgb_cd.continuous.intervalIntegrable a c_l) hi3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hφR0, mul_zero, add_zero]
      dsimp only [A_L]; rw [div_mul_cancel₀ _ (by linarith)]; ring
    have ha_eq := hhy_le_a a (by dsimp [a]; norm_num) le_rfl
    dsimp only [h_y] at ha_eq ⊢; dsimp only [gap_L] at hI; linarith
  have hhy_mid (y : ℝ) (hy : y ∈ Icc c_l c_r) : h_y y = u₁_star + ε_y * (y - 1 / 128) := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 c_l)
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) c_l y)).symm
    have hI : ∫ t in c_l..y, g_sym t = ε_y * (y - c_l) := by
      have h1 : ∫ t in c_l..y, g_sym t = ∫ _ in c_l..y, ε_y :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hy.1] at ht
          rw [hgs_nonneg_eq t (by dsimp [a] at *; linarith [ht.1])]
          dsimp only [g, g_base, β_ab, β_mid, φ_L, φ_R]
          rw [swV3BGlue04Bump1D_eq_one hη0 (by linarith [ht.1]) (by linarith [ht.2, hy.2]),
            swV3BGlue04Bump1D_eq_one hη0 ht.1 (ht.2.trans hy.2),
            swV3BGlue04Bump1D_eq_zero hη0 (Or.inr (by linarith [ht.1])),
            swV3BGlue04Bump1D_eq_zero hη0 (Or.inl (by linarith [ht.2, hy.2]))]; ring
      rw [h1, intervalIntegral.integral_const, smul_eq_mul]; ring
    dsimp only [h_y] at hhy_cl ⊢; dsimp only [c_l] at hI ⊢; linarith
  have hhy_b : h_y b = b := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 c_r)
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) c_r b)).symm
    have hI : ∫ t in c_r..b, g_sym t = gap_R := by
      have h1 : ∫ t in c_r..b, g_sym t = ∫ t in c_r..b, g t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hcr_b.le] at ht; exact hgs_nonneg_eq t (by dsimp [a] at *; linarith [ht.1])
      have hφL0 : ∫ t in c_r..b, φ_L t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [Set.uIcc_of_le hcr_b.le] at ht
          exact swV3BGlue04Bump1D_eq_zero hη0 (Or.inr (by linarith [ht.1]))]; simp
      rw [h1]; dsimp only [g]
      have hi1 : IntervalIntegrable (fun t => g_base t + A_L * φ_L t) MeasureTheory.volume c_r b :=
        (hgb_cd.continuous.add (continuous_const.mul hφL_cd.continuous)).intervalIntegrable c_r b
      have hi2 : IntervalIntegrable (fun t => A_R * φ_R t) MeasureTheory.volume c_r b :=
        (continuous_const.mul hφR_cd.continuous).intervalIntegrable c_r b
      have hi3 : IntervalIntegrable (fun t => A_L * φ_L t) MeasureTheory.volume c_r b :=
        (continuous_const.mul hφL_cd.continuous).intervalIntegrable c_r b
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_add (hgb_cd.continuous.intervalIntegrable c_r b) hi3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hφL0, mul_zero, add_zero]
      dsimp only [A_R]; rw [div_mul_cancel₀ _ (by linarith)]; ring
    have hcr_eq := hhy_mid c_r ⟨hcl_cr.le, le_rfl⟩
    dsimp only [h_y] at hcr_eq ⊢; dsimp only [c_r] at hcr_eq; dsimp only [gap_R] at hI; linarith
  have hhy_ge_b (y : ℝ) (hyb : b ≤ y) : h_y y = y := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
      (hgs_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) b y)).symm
    have hI : ∫ t in b..y, g_sym t = y - b := by
      have h1 : ∫ t in b..y, g_sym t = ∫ _ in b..y, (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hyb] at ht
          rw [hgs_nonneg_eq t (by dsimp [b] at *; linarith [ht.1]), hg_out t (Or.inr ht.1)]
      rw [h1]; simp
    dsimp only [h_y] at hhy_b ⊢; linarith
  have hhy_mono : StrictMono h_y := strictMono_of_deriv_pos fun y => by
    rw [(hhy_deriv y).deriv]; exact lt_of_lt_of_le hε0_pos (hgs_ge y)
  refine ⟨h_y, ε_0, hε0_pos, by linarith, hhy_cd, fun y => by rw [(hhy_deriv y).deriv]; exact hgs_ge y,
    hhy_odd, fun y hy => ?_, hhy_mid, fun y hy => ?_⟩
  · rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy
      rcases hy with h1 | h2
      · exact hhy_le_a y h0 h1
      · exact hhy_ge_b y h2
    · rw [abs_of_nonpos h0] at hy
      have hpos : h_y (-y) = -y := by
        rcases hy with h1 | h2
        · exact hhy_le_a (-y) (by linarith) h1
        · exact hhy_ge_b (-y) h2
      rw [hhy_odd y] at hpos; linarith
  · have h1 := hhy_mono hy.1; have h2 := hhy_mono hy.2
    rw [hhy_le_a a (by dsimp [a]; norm_num) le_rfl] at h1; rw [hhy_b] at h2; exact ⟨h1, h2⟩

end Slow1DDiffeo

#print axioms Poincare4DModern.Core.swFinalGroupA0B4_1d_slowDiffeo

end Poincare4DModern.Core
