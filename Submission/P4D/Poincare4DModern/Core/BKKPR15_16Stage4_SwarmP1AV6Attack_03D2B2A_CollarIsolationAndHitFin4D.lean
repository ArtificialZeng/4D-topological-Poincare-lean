import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B1_SlopeBarrierAndRebase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D1B_C0CloseShellResmooth4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2A_ShellAndSmoothHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 `Sub3.2` Step D — Collar Sheet Isolation & `CleanWhitneyState` Builder
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2A_CollarIsolationAndHitFin4D`)

Provides the two geometric primitives powering `03D2B2_SingleStepCleanRebase4D`:

1. **`v6attack_collar_sheet_isolation_4d`**:
   Given a collar `(ρ_c, Φ_col)` aligned with `(B_surf k_self, φ_F)` and `(T_surf t_self, φ_G)`
   on `δ_strip < ρ_c / 4` and clean against finite nearby `B_surf`, `T_surf`, `W_prev`, `curve_ext`,
   closed `K_full`, and strict `c`-shell around `p₀`, produces a shrunk `ρ_1 ∈ (0, ρ_c]` (`ρ_1 ≤ 8 * δ_strip`)
   such that on `thickening ρ_1 parabLensBdry4D`:
   - `Φ_col '' thickening ρ_1 parabLensBdry4D` avoids `K_full`, every `W_prev a`, every `curve_ext c '' K_ext c`,
     and stays inside the strict `c`-shell around `p₀`;
   - every hit `Φ_col z = B_surf k v` (`v ∈ ClosedD2`) forces `k = k_self` and `z = parabSheetF ![s, t]`, `v = φ_F ![s, t]`;
   - every hit `Φ_col z = T_surf t u` (`u ∈ ClosedD2`) forces `t = t_self` and `z = parabSheetG ![t', s]`, `u = φ_G ![t', s]`.
   In particular, `hQ_col_clear` holds for the union `Q` of all nearby sheets and curves!

2. **`v6attack_build_clean_state_of_raw_4d`**:
   Given `W_raw` produced by `v6attack_resmooth_tubed_whitney_band_margin_shell_c0` on `(ρ_1, Φ_col)`,
   classifies ALL interior hits of `W_raw.wCore` with `B_surf`, `T_surf`, and `W_prev` (including the
   `|W_raw.m|` explicit outer twist slots on `T_surf t_self` via `collarTwistMap_core_meet_sheets` +
   `v6attack_outer_twist_slot_generic`), proves finiteness of all three hit sets via
   `finite_manifold_transverse_intersections`, builds the tagged isolated external patches
   `(extSurf, extDom)`, closed `K_disj`, closed `L_keep`, and constructs the literal
   `CleanWhitneyState W_raw.m W_raw.r_W W_raw.r_top Φ_col K_disj extSurf extDom` ready for
   `v6attack_eliminate_triple_points_corridor_4d` (`03D2B1`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CollarIsolation

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma v6_parabSheetF_mem_thickening {ρ_c δ_strip s t : ℝ}
    (hρc1 : ρ_c < 1 / 4) (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    (hs : |s| ≤ 1 + δ_strip) (ht : |t| ≤ δ_strip) :
    parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.thickening ρ_c parabLensBdry4D := by
  have hδ1 : δ_strip < 1 / 16 := by linarith
  by_cases hs1 : |s| ≤ 1
  · refine Metric.mem_thickening_iff.mpr
      ⟨WithLp.toLp 2 ![(0 : ℝ), s, s ^ 2 - 1, 0], ⟨rfl, rfl, hs1, Or.inl rfl⟩, ?_⟩
    have hsq : dist (parabSheetF (WithLp.toLp 2 ![s, t])) (WithLp.toLp 2 ![(0 : ℝ), s, s ^ 2 - 1, 0]) ^ 2 =
        t ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have ht2 : t ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith [dist_nonneg (x := parabSheetF (WithLp.toLp 2 ![s, t]))
      (y := (WithLp.toLp 2 ![(0 : ℝ), s, s ^ 2 - 1, 0] : Euc4)), hρc1]
  · push Not at hs1
    let s₀ : ℝ := if 0 ≤ s then 1 else -1
    have hs₀_abs : |s₀| ≤ 1 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hs₀_sq : s₀ ^ 2 - 1 = 0 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hs_diff : |s - s₀| ≤ δ_strip := by
      dsimp only [s₀]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hs hs1
        rw [abs_of_nonneg (by linarith)]; linarith
      · push Not at h0
        rw [abs_of_neg h0] at hs hs1
        rw [abs_of_nonpos (by linarith)]; linarith
    have hs_sq_diff : |s ^ 2 - 1| ≤ 3 * δ_strip := by
      have hfac : s ^ 2 - 1 = (|s| - 1) * (|s| + 1) := by rw [← sq_abs s]; ring
      have h1 : |(|s| - 1)| = |s| - 1 := abs_of_nonneg (by linarith [hs1])
      have h2 : |(|s| + 1)| = |s| + 1 := abs_of_nonneg (by linarith [abs_nonneg s])
      rw [hfac, abs_mul, h1, h2]
      nlinarith [abs_nonneg s, hs, hs1, hδ1]
    refine Metric.mem_thickening_iff.mpr
      ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0], ⟨rfl, rfl, hs₀_abs, Or.inl (by simp [hs₀_sq])⟩, ?_⟩
    have hsq : dist (parabSheetF (WithLp.toLp 2 ![s, t])) (WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0]) ^ 2 =
        t ^ 2 + (s - s₀) ^ 2 + (s ^ 2 - 1) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetF, Real.norm_eq_abs, sq_abs]; ring
    have ht2 : t ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hd2 : (s - s₀) ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - s₀)]
    have hq2 : (s ^ 2 - 1) ^ 2 ≤ 9 * δ_strip ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (s ^ 2 - 1)]
    have htot : dist (parabSheetF (WithLp.toLp 2 ![s, t])) (WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0]) ^ 2 <
        ρ_c ^ 2 := by nlinarith [sq_pos_of_pos hδ0]
    nlinarith [dist_nonneg (x := parabSheetF (WithLp.toLp 2 ![s, t]))
      (y := (WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0] : Euc4)), hδ_lt]

lemma v6_parabSheetG_mem_thickening {ρ_c δ_strip t s : ℝ}
    (hρc1 : ρ_c < 1 / 4) (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    (hs : |s| ≤ 1 + δ_strip) (ht : |t| ≤ δ_strip) :
    parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.thickening ρ_c parabLensBdry4D := by
  have hδ1 : δ_strip < 1 / 16 := by linarith
  by_cases hs1 : |s| ≤ 1
  · refine Metric.mem_thickening_iff.mpr
      ⟨WithLp.toLp 2 ![(0 : ℝ), s, 1 - s ^ 2, 0], ⟨rfl, rfl, hs1, Or.inr rfl⟩, ?_⟩
    have hsq : dist (parabSheetG (WithLp.toLp 2 ![t, s])) (WithLp.toLp 2 ![(0 : ℝ), s, 1 - s ^ 2, 0]) ^ 2 =
        t ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetG, Real.norm_eq_abs, sq_abs]
    have ht2 : t ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith [dist_nonneg (x := parabSheetG (WithLp.toLp 2 ![t, s]))
      (y := (WithLp.toLp 2 ![(0 : ℝ), s, 1 - s ^ 2, 0] : Euc4)), hρc1]
  · push Not at hs1
    let s₀ : ℝ := if 0 ≤ s then 1 else -1
    have hs₀_abs : |s₀| ≤ 1 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hs₀_sq : 1 - s₀ ^ 2 = 0 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hs_diff : |s - s₀| ≤ δ_strip := by
      dsimp only [s₀]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hs hs1
        rw [abs_of_nonneg (by linarith)]; linarith
      · push Not at h0
        rw [abs_of_neg h0] at hs hs1
        rw [abs_of_nonpos (by linarith)]; linarith
    have hs_sq_diff : |1 - s ^ 2| ≤ 3 * δ_strip := by
      have hfac : 1 - s ^ 2 = -((|s| - 1) * (|s| + 1)) := by rw [← sq_abs s]; ring
      have h1 : |(|s| - 1)| = |s| - 1 := abs_of_nonneg (by linarith [hs1])
      have h2 : |(|s| + 1)| = |s| + 1 := abs_of_nonneg (by linarith [abs_nonneg s])
      rw [hfac, abs_neg, abs_mul, h1, h2]
      nlinarith [abs_nonneg s, hs, hs1, hδ1]
    refine Metric.mem_thickening_iff.mpr
      ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0], ⟨rfl, rfl, hs₀_abs, Or.inr (by simp [hs₀_sq])⟩, ?_⟩
    have hsq : dist (parabSheetG (WithLp.toLp 2 ![t, s])) (WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0]) ^ 2 =
        (s - s₀) ^ 2 + (1 - s ^ 2) ^ 2 + t ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetG, Real.norm_eq_abs, sq_abs]; ring
    have ht2 : t ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hd2 : (s - s₀) ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - s₀)]
    have hq2 : (1 - s ^ 2) ^ 2 ≤ 9 * δ_strip ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (1 - s ^ 2)]
    have htot : dist (parabSheetG (WithLp.toLp 2 ![t, s])) (WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0]) ^ 2 <
        ρ_c ^ 2 := by nlinarith [sq_pos_of_pos hδ0]
    nlinarith [dist_nonneg (x := parabSheetG (WithLp.toLp 2 ![t, s]))
      (y := (WithLp.toLp 2 ![(0 : ℝ), s₀, 0, 0] : Euc4)), hδ_lt]

private lemma v6_parabLensBdry4D_cases {z : Euc4} (hz : z ∈ parabLensBdry4D) :
    (∃ s : ℝ, |s| ≤ 1 ∧ z = parabSheetF (WithLp.toLp 2 ![s, 0])) ∨
    (∃ s : ℝ, |s| < 1 ∧ z = parabSheetG (WithLp.toLp 2 ![0, s])) := by
  rcases hz with ⟨hz0, hz3, hzs, hzy | hzy⟩
  · refine Or.inl ⟨z 1, hzs, ?_⟩
    ext i; fin_cases i
    · exact hz0
    · rfl
    · exact hzy
    · exact hz3
  · by_cases hlt : |z 1| < 1
    · refine Or.inr ⟨z 1, hlt, ?_⟩
      ext i; fin_cases i
      · exact hz0
      · rfl
      · exact hzy
      · exact hz3
    · have heq1 : |z 1| = 1 := le_antisymm hzs (not_lt.mp hlt)
      have hsq : z 1 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
      refine Or.inl ⟨z 1, hzs, ?_⟩
      ext i; fin_cases i
      · exact hz0
      · rfl
      · change z 2 = z 1 ^ 2 - 1; linarith
      · exact hz3

private lemma v6_parabLensBdry4D_cases_G {z : Euc4} (hz : z ∈ parabLensBdry4D) :
    (∃ s : ℝ, |s| ≤ 1 ∧ z = parabSheetG (WithLp.toLp 2 ![0, s])) ∨
    (∃ s : ℝ, |s| < 1 ∧ z = parabSheetF (WithLp.toLp 2 ![s, 0])) := by
  rcases hz with ⟨hz0, hz3, hzs, hzy | hzy⟩
  · by_cases hlt : |z 1| < 1
    · refine Or.inr ⟨z 1, hlt, ?_⟩
      ext i; fin_cases i
      · exact hz0
      · rfl
      · exact hzy
      · exact hz3
    · have heq1 : |z 1| = 1 := le_antisymm hzs (not_lt.mp hlt)
      have hsq : z 1 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
      refine Or.inl ⟨z 1, hzs, ?_⟩
      ext i; fin_cases i
      · exact hz0
      · rfl
      · change z 2 = 1 - z 1 ^ 2; linarith
      · exact hz3
  · refine Or.inl ⟨z 1, hzs, ?_⟩
    ext i; fin_cases i
    · exact hz0
    · rfl
    · exact hzy
    · exact hz3

private lemma v6_parabLensBdry4D_to_2D {z : Euc4} (hz : z ∈ parabLensBdry4D) :
    ∃ p ∈ parabLensBdry2D, z = WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] := by
  refine ⟨WithLp.toLp 2 ![z 1, z 2], ⟨hz.2.2.1, hz.2.2.2⟩, ?_⟩
  ext i; fin_cases i
  · exact hz.1
  · rfl
  · rfl
  · exact hz.2.1

private lemma v6_parabLensBdry2D_sub_lens {p : Euc 2} (hp : p ∈ parabLensBdry2D) : p ∈ parabLens2D := by
  have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hp.1]
  refine ⟨hp.1, ?_, ?_⟩
  · rcases hp.2 with h | h <;> linarith
  · rcases hp.2 with h | h <;> linarith

/-- **Collar Sheet Isolation (`v6attack_collar_sheet_isolation_4d`)**:
Shrinks `ρ_c` to `ρ_1 ∈ (0, min ρ_c (8 * δ_strip)]` so `Φ_col '' thickening ρ_1 parabLensBdry4D`
is strictly inside the `c`-shell around `p₀`, avoids `K_full`, every `W_prev a`, every `curve_ext c`,
and intersects `B_surf k '' ClosedD2` ONLY on `parabSheetF` (`k = k_self`) and `T_surf t '' ClosedD2`
ONLY on `parabSheetG` (`t = t_self`)! -/
theorem v6attack_collar_sheet_isolation_4d
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c : ℝ} {p₀ : M}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    {φ_F φ_G : Euc 2 ≃ₜ Euc 2}
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    {f_core : Euc 2 → M}
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀))
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cont : ∀ k, Continuous (B_surf k))
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N_T : ℕ} {T_surf : Fin N_T → Euc 2 → M} (t_self : Fin N_T)
    (hT_cont : ∀ t, Continuous (T_surf t))
    (hΦ_sheetG : ∀ t' s : ℝ, |s| ≤ 1 + δ_strip → |t'| ≤ δ_strip →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t', s])) = T_surf t_self (φ_G (WithLp.toLp 2 ![t', s])))
    (hG_strip_clean : ∀ t (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ t' s : ℝ, |s| ≤ 1 + δ_strip → |t'| ≤ δ_strip →
      T_surf t u = Φ_col (parabSheetG (WithLp.toLp 2 ![t', s])) →
        t = t_self ∧ u = φ_G (WithLp.toLp 2 ![t', s]))
    (hF_arc_off_T : ∀ t (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → T_surf t u ≠ Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0])))
    {N_W : ℕ} {W_core : Fin N_W → Euc 2 → M}
    (hW_cont : ∀ a, ContinuousOn (W_core a) parabLens2D)
    (hW_off_bdry : ∀ a, Disjoint (W_core a '' parabLens2D) (Φ_col '' parabLensBdry4D))
    {C_ext : ℕ} {K_ext : Fin C_ext → Set (Euc 1)} {curve_ext : Fin C_ext → Euc 1 → M}
    (hKext_cpt : ∀ c_i, IsCompact (K_ext c_i))
    (hcext_cont : ∀ c_i, Continuous (curve_ext c_i))
    (hcext_off_bdry : ∀ c_i, Disjoint (curve_ext c_i '' K_ext c_i) (Φ_col '' parabLensBdry4D)) :
    ∃ ρ_1 : ℝ,
      0 < ρ_1 ∧ ρ_1 ≤ ρ_c ∧ ρ_1 ≤ 8 * δ_strip ∧
      Disjoint (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D) K_full ∧
      (∀ y ∈ Φ_col '' Metric.thickening ρ_1 parabLensBdry4D,
        dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
      (∀ a : Fin N_W, Disjoint (W_core a '' parabLens2D)
        (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D)) ∧
      (∀ c_i : Fin C_ext, Disjoint (curve_ext c_i '' K_ext c_i)
        (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D)) ∧
      (∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ k : Fin N_B,
        ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = B_surf k v →
          k = k_self ∧ ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
            z = parabSheetF (WithLp.toLp 2 ![s, t]) ∧ v = φ_F (WithLp.toLp 2 ![s, t])) ∧
      (∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ t : Fin N_T,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = T_surf t u →
          t = t_self ∧ ∃ t' s : ℝ, |s| < 1 + δ_strip ∧ |t'| < δ_strip ∧
            z = parabSheetG (WithLp.toLp 2 ![t', s]) ∧ u = φ_G (WithLp.toLp 2 ![t', s])) := by
  classical
  -- Build a single closed set `Z_bad` disjoint from `Φ_col '' parabLensBdry4D`:
  let V_F : Set (Euc 2) := φ_F '' {q : Euc 2 | |q 0| < 1 + δ_strip ∧ |q 1| < δ_strip}
  have hVF_open : IsOpen V_F := by
    have hrect : IsOpen {q : Euc 2 | |q 0| < 1 + δ_strip ∧ |q 1| < δ_strip} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact φ_F.isOpenMap _ hrect
  let V_G : Set (Euc 2) := φ_G '' {q : Euc 2 | |q 0| < δ_strip ∧ |q 1| < 1 + δ_strip}
  have hVG_open : IsOpen V_G := by
    have hrect : IsOpen {q : Euc 2 | |q 0| < δ_strip ∧ |q 1| < 1 + δ_strip} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact φ_G.isOpenMap _ hrect
  let Z_shell : Set M := {y : M | c * η_r2W (r p₀) ≤ dist (r p₀) (r y)}
  have hZshell_cl : IsClosed Z_shell := isClosed_le continuous_const (continuous_const.dist hr)
  let Z_B : Fin N_B → Set M := fun k =>
    if k = k_self then B_surf k '' (Metric.closedBall (0 : Euc 2) 1 \ V_F)
    else B_surf k '' Metric.closedBall (0 : Euc 2) 1
  have hZB_cl : ∀ k, IsClosed (Z_B k) := fun k => by
    dsimp only [Z_B]; split_ifs
    · exact ((isCompact_closedBall (0 : Euc 2) 1).diff hVF_open).image (hB_cont k) |>.isClosed
    · exact ((isCompact_closedBall (0 : Euc 2) 1).image (hB_cont k)).isClosed
  let Z_T : Fin N_T → Set M := fun t =>
    if t = t_self then T_surf t '' (Metric.closedBall (0 : Euc 2) 1 \ V_G)
    else T_surf t '' Metric.closedBall (0 : Euc 2) 1
  have hZT_cl : ∀ t, IsClosed (Z_T t) := fun t => by
    dsimp only [Z_T]; split_ifs
    · exact ((isCompact_closedBall (0 : Euc 2) 1).diff hVG_open).image (hT_cont t) |>.isClosed
    · exact ((isCompact_closedBall (0 : Euc 2) 1).image (hT_cont t)).isClosed
  let Z_W : Fin N_W → Set M := fun a => W_core a '' parabLens2D
  have hZW_cl : ∀ a, IsClosed (Z_W a) := fun a =>
    (isCompact_parabLens2D.image_of_continuousOn (hW_cont a)).isClosed
  let Z_C : Fin C_ext → Set M := fun c_i => curve_ext c_i '' K_ext c_i
  have hZC_cl : ∀ c_i, IsClosed (Z_C c_i) := fun c_i =>
    ((hKext_cpt c_i).image (hcext_cont c_i)).isClosed
  let Z_bad : Set M :=
    K_full ∪ Z_shell ∪ (⋃ k, Z_B k) ∪ (⋃ t, Z_T t) ∪ (⋃ a, Z_W a) ∪ (⋃ c_i, Z_C c_i)
  have hZbad_cl : IsClosed Z_bad :=
    ((((hK_full.union hZshell_cl).union (isClosed_iUnion_of_finite hZB_cl)).union
      (isClosed_iUnion_of_finite hZT_cl)).union
      (isClosed_iUnion_of_finite hZW_cl)).union (isClosed_iUnion_of_finite hZC_cl)
  -- Show `parabLensBdry4D ⊆ thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' Z_badᶜ`:
  let U_good : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' Z_badᶜ
  have hUgood_open : IsOpen U_good :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hZbad_cl.isOpen_compl
  have hbdry_sub : parabLensBdry4D ⊆ U_good := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hρc0 _ hz, ?_⟩
    change Φ_col z ∉ Z_bad
    rintro (((((hK | hSh) | hB) | hT) | hW) | hC)
    · obtain ⟨p, hp, rfl⟩ := v6_parabLensBdry4D_to_2D hz
      exact Set.disjoint_left.mp hf_disj ⟨p, v6_parabLensBdry2D_sub_lens hp, hf_bdry p hp⟩ hK
    · obtain ⟨p, hp, rfl⟩ := v6_parabLensBdry4D_to_2D hz
      have hlt := hf_shell p (v6_parabLensBdry2D_sub_lens hp)
      rw [hf_bdry p hp] at hlt; exact not_le_of_gt hlt hSh
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hB
      rcases v6_parabLensBdry4D_cases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · dsimp only [Z_B] at hk
        by_cases hks : k = k_self
        · rw [if_pos hks] at hk
          rcases hk with ⟨v, ⟨hv_cb, hv_nV⟩, hEq⟩
          have hcl := hF_strip_clean k v hv_cb s 0 (by linarith) (by simp [hδ0.le]) hEq
          exact hv_nV ⟨WithLp.toLp 2 ![s, 0], ⟨by change |s| < 1 + δ_strip; linarith,
            by change |(0 : ℝ)| < δ_strip; simpa using hδ0⟩, hcl.2.symm⟩
        · rw [if_neg hks] at hk
          rcases hk with ⟨v, hv_cb, hEq⟩
          exact hks (hF_strip_clean k v hv_cb s 0 (by linarith) (by simp [hδ0.le]) hEq).1
      · dsimp only [Z_B] at hk
        by_cases hks : k = k_self
        · rw [if_pos hks] at hk
          rcases hk with ⟨v, ⟨hv_cb, _⟩, hEq⟩
          exact hG_arc_off_B k v hv_cb s hs hEq
        · rw [if_neg hks] at hk
          rcases hk with ⟨v, hv_cb, hEq⟩
          exact hG_arc_off_B k v hv_cb s hs hEq
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
      rcases v6_parabLensBdry4D_cases_G hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · dsimp only [Z_T] at ht
        by_cases hts : t = t_self
        · rw [if_pos hts] at ht
          rcases ht with ⟨u, ⟨hu_cb, hu_nV⟩, hEq⟩
          have hcl := hG_strip_clean t u hu_cb 0 s (by linarith) (by simp [hδ0.le]) hEq
          exact hu_nV ⟨WithLp.toLp 2 ![0, s], ⟨by change |(0 : ℝ)| < δ_strip; simpa using hδ0,
            by change |s| < 1 + δ_strip; linarith⟩, hcl.2.symm⟩
        · rw [if_neg hts] at ht
          rcases ht with ⟨u, hu_cb, hEq⟩
          exact hts (hG_strip_clean t u hu_cb 0 s (by linarith) (by simp [hδ0.le]) hEq).1
      · dsimp only [Z_T] at ht
        by_cases hts : t = t_self
        · rw [if_pos hts] at ht
          rcases ht with ⟨u, ⟨hu_cb, _⟩, hEq⟩
          exact hF_arc_off_T t u hu_cb s hs hEq
        · rw [if_neg hts] at ht
          rcases ht with ⟨u, hu_cb, hEq⟩
          exact hF_arc_off_T t u hu_cb s hs hEq
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hW
      exact Set.disjoint_left.mp (hW_off_bdry a) ha ⟨z, hz, rfl⟩
    · obtain ⟨c_i, hc_i⟩ := Set.mem_iUnion.mp hC
      exact Set.disjoint_left.mp (hcext_off_bdry c_i) hc_i ⟨z, hz, rfl⟩
  obtain ⟨ρ₀, hρ₀0, hρ₀_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hUgood_open hbdry_sub
  let ρ_1 : ℝ := min (min ρ₀ ρ_c) (8 * δ_strip)
  have hρ10 : 0 < ρ_1 := lt_min (lt_min hρ₀0 hρc0) (by positivity)
  have hρ1_le_ρ0 : ρ_1 ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1_le_ρc : ρ_1 ≤ ρ_c := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1_le_8δ : ρ_1 ≤ 8 * δ_strip := min_le_right _ _
  have hth_sub : Metric.thickening ρ_1 parabLensBdry4D ⊆ U_good :=
    (Metric.thickening_mono hρ1_le_ρ0 _).trans hρ₀_sub
  have hth_sub_ρc : Metric.thickening ρ_1 parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρ1_le_ρc _
  refine ⟨ρ_1, hρ10, hρ1_le_ρc, hρ1_le_8δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hK
    exact (hth_sub hz).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hge; push Not at hge
    exact (hth_sub hz).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hge)))))
  · intro a; rw [Set.disjoint_left]; rintro _ ha ⟨z, hz, rfl⟩
    exact (hth_sub hz).2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, ha⟩)))
  · intro c_i; rw [Set.disjoint_left]; rintro _ hc_i ⟨z, hz, rfl⟩
    exact (hth_sub hz).2 (Or.inr (Set.mem_iUnion.mpr ⟨c_i, hc_i⟩))
  · intro z hz k v hv_cb hEq
    have hnot : Φ_col z ∉ Z_B k := fun h =>
      (hth_sub hz).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩)))))
    have hks : k = k_self := by
      by_contra hne
      apply hnot; dsimp only [Z_B]; rw [if_neg hne]; exact ⟨v, hv_cb, hEq.symm⟩
    subst hks
    have hv_V : v ∈ V_F := by
      by_contra hnv
      apply hnot; dsimp only [Z_B]; rw [if_pos rfl]; exact ⟨v, ⟨hv_cb, hnv⟩, hEq.symm⟩
    rcases hv_V with ⟨q, ⟨hq0, hq1⟩, rfl⟩
    have hq_rec : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
    have hΦ_eq : Φ_col z = Φ_col (parabSheetF (WithLp.toLp 2 ![q 0, q 1])) := by
      rw [hEq, hΦ_sheetF (q 0) (q 1) hq0.le hq1.le, hq_rec]
    have hmem_F := v6_parabSheetF_mem_thickening hρc1 hδ0 hδ_lt hq0.le hq1.le
    have hz_eq := hΦ_inj (hth_sub_ρc hz) hmem_F hΦ_eq
    exact ⟨rfl, q 0, q 1, hq0, hq1, hz_eq, by rw [hq_rec]⟩
  · intro z hz t u hu_cb hEq
    have hnot : Φ_col z ∉ Z_T t := fun h =>
      (hth_sub hz).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, h⟩))))
    have hts : t = t_self := by
      by_contra hne
      apply hnot; dsimp only [Z_T]; rw [if_neg hne]; exact ⟨u, hu_cb, hEq.symm⟩
    subst hts
    have hu_V : u ∈ V_G := by
      by_contra hnu
      apply hnot; dsimp only [Z_T]; rw [if_pos rfl]; exact ⟨u, ⟨hu_cb, hnu⟩, hEq.symm⟩
    rcases hu_V with ⟨q, ⟨hq0, hq1⟩, rfl⟩
    have hq_rec : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
    have hΦ_eq : Φ_col z = Φ_col (parabSheetG (WithLp.toLp 2 ![q 0, q 1])) := by
      rw [hEq, hΦ_sheetG (q 0) (q 1) hq1.le hq0.le, hq_rec]
    have hmem_G := v6_parabSheetG_mem_thickening hρc1 hδ0 hδ_lt hq1.le hq0.le
    have hz_eq := hΦ_inj (hth_sub_ρc hz) hmem_G hΦ_eq
    exact ⟨rfl, q 0, q 1, hq1, hq0, hz_eq, by rw [hq_rec]⟩

end CollarIsolation

section RawToCleanState

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: `W.wCore` is `ContMDiffOn ∞` on an open neighborhood of `parabLens2D`. -/
lemma v6_wCore_contMDiffOn_open
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ Φ) :
    ∃ U : Set (Euc 2), IsOpen U ∧ parabLens2D ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore U := by
  let inc : Euc 2 → Euc4 := fun p => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
  have hinc_cd : ContDiff ℝ ∞ inc := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  let U : Set (Euc 2) := inc ⁻¹' Metric.thickening W.r_W parabLens4D
  refine ⟨U, Metric.isOpen_thickening.preimage hinc_cd.continuous, fun p hp =>
    Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp⟩,
    W.contMDiffOn_Ψ.comp hinc_cd.contMDiff.contMDiffOn (fun _ hp => hp)⟩

private lemma v6_lensInner_closedBall_compact {ε τ : ℝ} (hε : 0 < ε) (hτ1 : τ ≤ 1) :
    IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) τ) := by
  refine (isCompact_closedBall (0 : Euc 2) τ).image_of_continuousOn
    ((lensInnerMap_contDiffOn hε).continuousOn.mono ?_)
  intro u hu
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)
  have hb : ‖u‖ ≤ τ := mem_closedBall_zero_iff.mp hu
  change u 0 ^ 2 < 1 + ε ^ 2
  rw [← sq_abs]
  nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε]

private lemma v6_lensInner_closedBall_sub_lens {ε τ : ℝ} (hε : 0 < ε) (hεlt : ε < 1 / 4) (hτ1 : τ ≤ 1) :
    lensInnerMap ε '' Metric.closedBall (0 : Euc 2) τ ⊆ parabLens2D := by
  rintro _ ⟨u, hu, rfl⟩
  have h := lensInnerMap_mem_intLens hε hεlt (Metric.closedBall_subset_closedBall hτ1 hu)
  exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

private lemma v6_exists_pos_radius_for_finite_pts {c : Euc 2} {S : Set (Euc 2)} (hS : S.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, x ≠ c → r < dist x c := by
  classical
  let T : Finset (Euc 2) := hS.toFinset.filter (· ≠ c)
  let R : Finset ℝ := insert 1 (T.image fun x => dist x c / 2)
  let r := R.min' (Finset.insert_nonempty _ _)
  have hr0 : 0 < r := by
    dsimp only [r]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨x, hx, rfl⟩
      exact half_pos (dist_pos.mpr (Finset.mem_filter.mp hx).2)
  refine ⟨r, hr0, fun x hx hne => ?_⟩
  have hmem : x ∈ T := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hx, hne⟩
  have hle : r ≤ dist x c / 2 :=
    Finset.min'_le R _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hmem, rfl⟩))
  have hd : 0 < dist x c := dist_pos.mpr hne
  linarith

private lemma v6_exists_strip_width_avoid_finite {φ : Euc 2 ≃ₜ Euc 2}
    {S : Set (Euc 2)} (hS_fin : S.Finite) {δ_max : ℝ} (hδ0 : 0 < δ_max)
    (hS_off_F : ∀ v ∈ S, ∀ s : ℝ, |s| ≤ 1 + δ_max → v ≠ φ (WithLp.toLp 2 ![s, 0])) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ_max ∧
      ∀ v ∈ S, ∀ s t : ℝ, |s| ≤ 1 + a → |t| ≤ a → v ≠ φ (WithLp.toLp 2 ![s, t]) := by
  classical
  let arc : Set (Euc 2) := φ '' {q : Euc 2 | |q 0| ≤ 1 + δ_max ∧ q 1 = 0}
  have harc_cl : IsClosed arc := by
    have hrect : IsCompact {q : Euc 2 | |q 0| ≤ 1 + δ_max ∧ q 1 = 0} := by
      have hprod : {q : Euc 2 | |q 0| ≤ 1 + δ_max ∧ q 1 = 0} =
          (fun t : ℝ => WithLp.toLp 2 ![t, 0]) '' Set.Icc (-(1 + δ_max)) (1 + δ_max) := by
        ext q; constructor
        · intro ⟨hq0, hq1⟩
          refine ⟨q 0, abs_le.mp hq0, ?_⟩
          ext i; fin_cases i <;> [rfl; exact hq1.symm]
        · rintro ⟨t, ht, rfl⟩
          exact ⟨by change |t| ≤ 1 + δ_max; exact abs_le.mpr ht, rfl⟩
      rw [hprod]
      exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const]))
    exact (hrect.image φ.continuous).isClosed
  have hpre_open : IsOpen (φ ⁻¹' Sᶜ) := hS_fin.isClosed.isOpen_compl.preimage φ.continuous
  let K_arc : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + δ_max ∧ q 1 = 0}
  have hKarc_cpt : IsCompact K_arc := by
    have hprod : K_arc = (fun t : ℝ => WithLp.toLp 2 ![t, 0]) '' Set.Icc (-(1 + δ_max)) (1 + δ_max) := by
      ext q; constructor
      · intro ⟨hq0, hq1⟩
        refine ⟨q 0, abs_le.mp hq0, ?_⟩
        ext i; fin_cases i <;> [rfl; exact hq1.symm]
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by change |t| ≤ 1 + δ_max; exact abs_le.mpr ht, rfl⟩
    rw [hprod]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const]))
  have hKarc_sub : K_arc ⊆ φ ⁻¹' Sᶜ := by
    intro q ⟨hq0, hq1⟩ hmem
    have hq_eq : WithLp.toLp 2 ![q 0, (0 : ℝ)] = q := by ext i; fin_cases i <;> [rfl; exact hq1.symm]
    exact hS_off_F (φ q) hmem (q 0) hq0 (by rw [hq_eq])
  obtain ⟨r, hr0, hr_sub⟩ := hKarc_cpt.exists_thickening_subset_open hpre_open hKarc_sub
  let a : ℝ := min (r / 2) δ_max
  refine ⟨a, lt_min (half_pos hr0) hδ0, min_le_right _ _, fun v hv s t hs ht hEq => ?_⟩
  have hmem : (WithLp.toLp 2 ![s, t] : Euc 2) ∈ Metric.thickening r K_arc := by
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s, 0],
      ⟨by change |s| ≤ 1 + δ_max; linarith [min_le_right (r / 2) δ_max], rfl⟩, ?_⟩
    have hd : dist (WithLp.toLp 2 ![s, t] : Euc 2) (WithLp.toLp 2 ![s, 0]) = |t| := by
      rw [dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 ![s, t] : Euc 2) - WithLp.toLp 2 ![s, 0]‖ ^ 2 = |t| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![s, t] : Euc 2) - WithLp.toLp 2 ![s, 0]), abs_nonneg t]
    rw [hd]; linarith [min_le_left (r / 2) δ_max]
  exact hr_sub hmem (hEq ▸ hv)

private lemma v6_exists_strip_width_avoid_finite_G {φ : Euc 2 ≃ₜ Euc 2}
    {S : Set (Euc 2)} (hS_fin : S.Finite) {δ_max : ℝ} (hδ0 : 0 < δ_max)
    (hS_off_G : ∀ u ∈ S, ∀ s : ℝ, |s| ≤ 1 + δ_max → u ≠ φ (WithLp.toLp 2 ![0, s])) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ_max ∧
      ∀ u ∈ S, ∀ t s : ℝ, |s| ≤ 1 + a → |t| ≤ a → u ≠ φ (WithLp.toLp 2 ![t, s]) := by
  let swap : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun q => WithLp.toLp 2 ![q 1, q 0]
      invFun := fun q => WithLp.toLp 2 ![q 1, q 0]
      left_inv := fun q => by ext i; fin_cases i <;> rfl
      right_inv := fun q => by ext i; fin_cases i <;> rfl
      continuous_toFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k => by
          fin_cases k
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k => by
          fin_cases k
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) }
  have hswap_apply : ∀ a b : ℝ, swap (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![b, a] := fun a b => by
    ext i; fin_cases i <;> rfl
  obtain ⟨a, ha0, ha_le, ha⟩ := v6_exists_strip_width_avoid_finite (φ := swap.trans φ) hS_fin hδ0
    (fun u hu s hs => by
      change u ≠ φ (swap (WithLp.toLp 2 ![s, 0]))
      rw [hswap_apply]; exact hS_off_G u hu s hs)
  refine ⟨a, ha0, ha_le, fun u hu t s hs ht => ?_⟩
  have h := ha u hu s t hs ht
  change u ≠ φ (swap (WithLp.toLp 2 ![s, t])) at h
  rwa [hswap_apply] at h

/-- Tagged index of external hits for `v6attack_build_clean_state_of_raw_4d`:
either a `B_surf k` point `v ∈ OpenD2`, a `T_surf t` point `u ∈ OpenD2`, or a `W_prev a` point `q ∈ parabLensInt2D`. -/
abbrev V6ExtTag (N_B N_T N_W : ℕ) := (Fin N_B × Euc 2) ⊕ (Fin N_T × Euc 2) ⊕ (Fin N_W × Euc 2)

set_option maxHeartbeats 1200000 in
/-- **Raw `FramedWhitneyDiscOnCollar4D` → `CleanWhitneyState` Builder (`v6attack_build_clean_state_of_raw_4d`)**:
Given `W_raw` from `v6attack_resmooth_tubed_whitney_band_margin_shell_c0` on an isolated collar `(ρ_1, Φ_col)`,
classifies ALL interior hits with `B_surf`, `T_surf`, `W_prev` (including the `|W_raw.m|` outer twist slots!),
builds finite pairwise-disjoint isolated patches `(extSurf, extDom)`, closed `K_disj`, closed `L_keep`,
and outputs a literal `CleanWhitneyState W_raw.m W_raw.r_W r_top_C Φ_col K_disj extSurf extDom`
plus exact patch-recovery & obstacle/germ accounting for `03D2B1`! -/
theorem v6attack_build_clean_state_of_raw_4d
    {r : M → HalfLine} {η_r2W : ControlRadius}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_1 : ℝ} (hρ10 : 0 < ρ_1) (hρ11 : ρ_1 < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_1 parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {φ_F φ_G : Euc 2 ≃ₜ Euc 2}
    (hφG_cd : ContDiff ℝ ∞ φ_G) (hφG_inv : ContDiff ℝ ∞ φ_G.symm)
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hρ1_le_8δ : ρ_1 ≤ 8 * δ_strip)
    (hφF_ball : φ_F '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip ∧ |p 1| ≤ δ_strip} ⊆
      Metric.ball (0 : Euc 2) (1 / 2))
    (hφG_ball : φ_G '' {p : Euc 2 | |p 0| ≤ δ_strip ∧ |p 1| ≤ 1 + δ_strip} ⊆
      Metric.ball (0 : Euc 2) (1 / 2))
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hB_bdy_K : ∀ k (v : Euc 2), ‖v‖ = 1 → B_surf k v ∈ K_full)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hCol_iso_B : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ k : Fin N_B,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = B_surf k v →
        k = k_self ∧ ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
          z = parabSheetF (WithLp.toLp 2 ![s, t]) ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    {N_T : ℕ} {T_surf : Fin N_T → Euc 2 → M} (t_self : Fin N_T)
    (hT_sm : ∀ t, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (T_surf t))
    (hT_bdy_K : ∀ t (u : Euc 2), ‖u‖ = 1 → T_surf t u ∈ K_full)
    {K_G : Set M} {b_G : FramedDiskBoundary M K_G} (D_G : CInfFramedDisc b_G)
    (hT_self_eq : T_surf t_self = discCoreMap4D D_G)
    (hΦ_sheetG : ∀ t' s : ℝ, |s| ≤ 1 + δ_strip → |t'| ≤ δ_strip →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t', s])) = T_surf t_self (φ_G (WithLp.toLp 2 ![t', s])))
    (hG_strip_clean : ∀ t (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ t' s : ℝ, |s| ≤ 1 + δ_strip → |t'| ≤ δ_strip →
      T_surf t u = Φ_col (parabSheetG (WithLp.toLp 2 ![t', s])) →
        t = t_self ∧ u = φ_G (WithLp.toLp 2 ![t', s]))
    (hCol_iso_T : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ t : Fin N_T,
      ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, Φ_col z = T_surf t u →
        t = t_self ∧ ∃ t' s : ℝ, |s| < 1 + δ_strip ∧ |t'| < δ_strip ∧
          z = parabSheetG (WithLp.toLp 2 ![t', s]) ∧ u = φ_G (WithLp.toLp 2 ![t', s]))
    {N_W : ℕ} {K_W : Set M} {ρ_W : Fin N_W → ℝ} {Φ_W : Fin N_W → Euc4 → M}
    (W_prev : ∀ a : Fin N_W, FramedWhitneyDiscOnCollar4D r η_r2W K_W (ρ_W a) (Φ_W a))
    (hW_col_disj : ∀ a, Disjoint ((W_prev a).wCore '' parabLens2D)
      (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D))
    {C_ext : ℕ} {K_ext : Fin C_ext → Set (Euc 1)} {curve_ext : Fin C_ext → Euc 1 → M}
    (hKext_cpt : ∀ c_i, IsCompact (K_ext c_i))
    (hcext_cont : ∀ c_i, Continuous (curve_ext c_i))
    (hcext_col_disj : ∀ c_i, Disjoint (curve_ext c_i '' K_ext c_i)
      (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D))
    -- External pairwise/self double-point set `P_bad`:
    {P_bad : Set M} (hPbad_fin : P_bad.Finite)
    (hPbad_B_dp : ∀ k, ∀ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) 1,
      v₁ ≠ v₂ → B_surf k v₁ = B_surf k v₂ → B_surf k v₁ ∈ P_bad)
    (hPbad_B_cross : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ v₁ ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k₁ v₁ = B_surf k₂ v₂ → B_surf k₁ v₁ ∈ P_bad)
    (hPbad_T_dp : ∀ t, ∀ u₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∀ u₂ ∈ Metric.closedBall (0 : Euc 2) 1,
      u₁ ≠ u₂ → T_surf t u₁ = T_surf t u₂ → T_surf t u₁ ∈ P_bad)
    (hPbad_T_cross : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u₁ ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ u₂ ∈ Metric.closedBall (0 : Euc 2) 1, T_surf t₁ u₁ = T_surf t₂ u₂ → T_surf t₁ u₁ ∈ P_bad)
    (hPbad_BT : ∀ k t, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      B_surf k v = T_surf t u → B_surf k v ∈ P_bad)
    (hPbad_W_dp : ∀ a, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D, q₁ ≠ q₂ →
      (W_prev a).wCore q₁ = (W_prev a).wCore q₂ → (W_prev a).wCore q₁ ∈ P_bad)
    (hPbad_W_cross : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
      (W_prev a₁).wCore q₁ = (W_prev a₂).wCore q₂ → (W_prev a₁).wCore q₁ ∈ P_bad)
    (hPbad_WB : ∀ a k, ∀ q ∈ parabLensInt2D, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
      (W_prev a).wCore q = B_surf k v → (W_prev a).wCore q ∈ P_bad)
    (hPbad_WT : ∀ a t, ∀ q ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      (W_prev a).wCore q = T_surf t u → (W_prev a).wCore q ∈ P_bad)
    (hPbad_only : ∀ y ∈ P_bad,
      (∃ k, ∃ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ v₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        v₁ ≠ v₂ ∧ B_surf k v₁ = y ∧ B_surf k v₂ = y) ∨
      (∃ k₁ k₂, k₁ ≠ k₂ ∧ ∃ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ v₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        B_surf k₁ v₁ = y ∧ B_surf k₂ v₂ = y) ∨
      (∃ t, ∃ u₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ u₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        u₁ ≠ u₂ ∧ T_surf t u₁ = y ∧ T_surf t u₂ = y) ∨
      (∃ t₁ t₂, t₁ ≠ t₂ ∧ ∃ u₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ u₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        T_surf t₁ u₁ = y ∧ T_surf t₂ u₂ = y) ∨
      (∃ k t, ∃ v ∈ Metric.closedBall (0 : Euc 2) 1, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1,
        B_surf k v = y ∧ T_surf t u = y) ∨
      (∃ a, ∃ q ∈ parabLens2D, (W_prev a).wCore q = y))
    -- Raw resmoothed Whitney disc `W_raw` from `03D1B`:
    (W_raw : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_1 Φ_col)
    {τ : ℝ} (hτ_lo : 1 - W_raw.ε ^ 2 / 4 < τ) (hτ_hi : τ < 1 - W_raw.ε ^ 2 / 8)
    (hlam_ε : 34 * W_raw.lam_box < (3 / 4 : ℝ) * W_raw.ε)
    (hlam_ρ : 81 * W_raw.lam_box < ρ_1 / 8)
    (hRaw_tr_B : ∀ k, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W_raw.wCore (B_surf k) p v)
    (hRaw_tr_T : ∀ t, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W_raw.wCore (T_surf t) p u)
    (hRaw_tr_W : ∀ a, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ q ∈ parabLens2D, IsManifoldTransverseAt 4 W_raw.wCore (W_prev a).wCore p q)
    (hRaw_off_Pbad : ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ, W_raw.wCore p ∉ P_bad)
    (hRaw_off_cext : ∀ c_i, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ s ∈ K_ext c_i, W_raw.wCore p ≠ curve_ext c_i s)
    (hRaw_off_selfF : ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ s : ℝ, |s| ≤ 1 + δ_strip → W_raw.wCore p ≠ Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0])))
    (hRaw_off_selfG : ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ s : ℝ, |s| ≤ 1 + δ_strip → W_raw.wCore p ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    (hRaw_off_Wbdry : ∀ a, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ,
      ∀ q ∈ parabLensBdry2D, W_raw.wCore p ≠ (W_prev a).wCore q)
    (hRaw_band_B : ∀ k, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8),
      p ∉ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ →
      W_raw.wCore p ∉ B_surf k '' Metric.closedBall (0 : Euc 2) 1)
    (hRaw_band_T : ∀ t, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8),
      p ∉ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ →
      W_raw.wCore p ∉ T_surf t '' Metric.closedBall (0 : Euc 2) 1)
    (hRaw_band_W : ∀ a, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8),
      p ∉ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ →
      W_raw.wCore p ∉ (W_prev a).wCore '' parabLens2D)
    (hRaw_band_cext : ∀ c_i, ∀ p ∈ lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8),
      p ∉ lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ →
      W_raw.wCore p ∉ curve_ext c_i '' K_ext c_i)
    (hRaw_outer_th : ∀ p ∈ parabLens2D, p ∉ lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8) →
      collarTwistMap W_raw.m W_raw.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
        Metric.thickening ρ_1 parabLensBdry4D) :
    ∃ (r_top_C : ℝ) (K_disj L_keep : Set M) (N_ext : ℕ) (tag : Fin N_ext → V6ExtTag N_B N_T N_W)
      (extSurf : Fin N_ext → Euc 2 → M) (extDom : Fin N_ext → Set (Euc 2))
      (r_aff : Fin N_ext → ℝ)
      (C : CleanWhitneyState W_raw.m W_raw.r_W r_top_C Φ_col K_disj extSurf extDom),
      r_top_C ≤ W_raw.r_top ∧
      IsClosed K_disj ∧ K_full ⊆ K_disj ∧
      (P_bad \ (Φ_col '' parabLensBdry4D)) ⊆ K_disj ∧
      IsClosed L_keep ∧
      (∀ p ∈ C.tripleSet, C.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ L_keep) ∧
      (∀ p ∈ parabLensInt2D, W_raw.wCore p ∉ L_keep) ∧
      (Φ_col '' parabLensBdry4D) ⊆ L_keep ∧
      (∀ c_i, curve_ext c_i '' K_ext c_i ⊆ L_keep) ∧
      (∀ s : ℝ, |s| ≤ 1 + δ_strip → Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0])) ∈ L_keep) ∧
      (∀ s : ℝ, |s| ≤ 1 + δ_strip → Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])) ∈ L_keep) ∧
      (∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j)) ∧
      (∀ j, IsCompact (extDom j)) ∧
      C.Ψ_W = W_raw.Ψ_W ∧
      C.img_sub = W_raw.Ψ_W '' Metric.thickening W_raw.r_W parabLens4D ∧
      -- Exact patch-recovery after cleaning (for ANY `wCore : Euc 2 → M` avoiding `K_disj` and `L_keep` on `parabLensInt2D`):
      (∀ y : M, y ∉ K_disj → y ∉ L_keep →
        (∀ k, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, y = B_surf k v →
          ∃ j : Fin N_ext, (∃ v₀, tag j = Sum.inl (k, v₀)) ∧ v ∈ extDom j ∧ extSurf j = B_surf k) ∧
        (∀ t, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, y = T_surf t u →
          ∃ j : Fin N_ext, (∃ u₀, tag j = Sum.inr (Sum.inl (t, u₀))) ∧ u ∈ extDom j ∧ extSurf j = T_surf t) ∧
        (∀ a, ∀ q ∈ parabLens2D, y = (W_prev a).wCore q →
          ∃ j : Fin N_ext, ∃ q₀ : Euc 2, ∃ u ∈ extDom j,
            tag j = Sum.inr (Sum.inr (a, q₀)) ∧ q ∈ parabLensInt2D ∧
            0 < r_aff j ∧ q = q₀ + r_aff j • u ∧
            extSurf j =ᶠ[𝓝 u] (fun v => (W_prev a).wCore (q₀ + r_aff j • v)))) := by
  classical
  have hε0 := W_raw.hε_pos
  have hεlt : W_raw.ε < 1 / 4 := by linarith [W_raw.hε_le.trans (min_le_right _ _)]
  have hτ1 : τ ≤ 1 := by linarith [sq_nonneg W_raw.ε]
  let K_in : Set (Euc 2) := lensInnerMap W_raw.ε '' Metric.closedBall (0 : Euc 2) τ
  let U_band : Set (Euc 2) := lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8)
  have hKin_cpt : IsCompact K_in := v6_lensInner_closedBall_compact hε0 hτ1
  have hKin_sub : K_in ⊆ parabLens2D := v6_lensInner_closedBall_sub_lens hε0 hεlt hτ1
  have hlam_δ : W_raw.lam_box < min δ_strip (ρ_1 / 8) :=
    lt_min (by linarith) (by linarith [W_raw.hlam_pos])
  -- 1. Outer twist-slot classification for `p ∈ parabLensInt2D \ U_band`:
  have hOuter_no_B : ∀ p ∈ parabLensInt2D, p ∉ U_band →
      ∀ k, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, W_raw.wCore p ≠ B_surf k v := by
    intro p hp hout k v hv hEq
    have hp_l := parabLensInt2D_subset_parabLens2D hp
    have hct := W_raw.core_outer_eq_collarTwist p hp_l hout
    have hth := hRaw_outer_th p hp_l hout
    have hΦ : Φ_col (collarTwistMap W_raw.m W_raw.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) = B_surf k v :=
      hct.symm.trans hEq
    obtain ⟨_, s, t, _, _, hz_eq, _⟩ := hCol_iso_B _ hth k v hv hΦ
    exact (collarTwistMap_core_meet_sheets W_raw.m W_raw.hlam_pos W_raw.hlam_lt hp.1 hp.2.1 hp.2.2).1
      (WithLp.toLp 2 ![s, t]) hz_eq
  have hOuter_no_W : ∀ p ∈ parabLensInt2D, p ∉ U_band →
      ∀ a, ∀ q ∈ parabLens2D, W_raw.wCore p ≠ (W_prev a).wCore q := by
    intro p hp hout a q hq hEq
    have hp_l := parabLensInt2D_subset_parabLens2D hp
    have hct := W_raw.core_outer_eq_collarTwist p hp_l hout
    exact Set.disjoint_left.mp (hW_col_disj a) ⟨q, hq, hEq.symm⟩
      ⟨_, hRaw_outer_th p hp_l hout, hct.symm⟩
  have hOuter_no_cext : ∀ p ∈ parabLensInt2D, p ∉ U_band →
      ∀ c_i, ∀ s ∈ K_ext c_i, W_raw.wCore p ≠ curve_ext c_i s := by
    intro p hp hout c_i s hs hEq
    have hp_l := parabLensInt2D_subset_parabLens2D hp
    have hct := W_raw.core_outer_eq_collarTwist p hp_l hout
    exact Set.disjoint_left.mp (hcext_col_disj c_i) ⟨s, hs, hEq.symm⟩
      ⟨_, hRaw_outer_th p hp_l hout, hct.symm⟩
  have hOuter_T_slot : ∀ p ∈ parabLensInt2D, p ∉ U_band →
      ∀ t, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, W_raw.wCore p = T_surf t u →
        t = t_self ∧ ∃ j : Fin W_raw.m.natAbs,
          let c_j := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ))
          p = WithLp.toLp 2 ![c_j, 1 - c_j ^ 2 - W_raw.lam_box] ∧
          u = φ_G (WithLp.toLp 2 ![W_raw.lam_box, c_j]) ∧
          IsManifoldTransverseAt 4 W_raw.wCore (T_surf t_self) p u := by
    intro p hp hout t u hu hEq
    have hp_l := parabLensInt2D_subset_parabLens2D hp
    have hct := W_raw.core_outer_eq_collarTwist p hp_l hout
    have hth := hRaw_outer_th p hp_l hout
    have hΦ : Φ_col (collarTwistMap W_raw.m W_raw.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) = T_surf t u :=
      hct.symm.trans hEq
    obtain ⟨ht_eq, t', s, hs_lt, ht'_lt, hz_eq, hu_eq⟩ := hCol_iso_T _ hth t u hu hΦ
    rw [ht_eq] at hEq
    have hmeet := (collarTwistMap_core_meet_sheets W_raw.m W_raw.hlam_pos W_raw.hlam_lt hp.1 hp.2.1 hp.2.2).2.mp
      ⟨WithLp.toLp 2 ![t', s], hz_eq⟩
    obtain ⟨j, hp0, hp1⟩ := hmeet
    let c_j := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ))
    have hcj_abs : |c_j| < 1 / 4 := by
      have hn : 0 < (W_raw.m.natAbs : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
      have hlt : (j.1 : ℝ) + 1 ≤ (W_raw.m.natAbs : ℝ) := by exact_mod_cast j.isLt
      have h1 : 0 < ((j.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ)) := by positivity
      have h2 : ((j.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * (W_raw.m.natAbs : ℝ))]; linarith
      exact abs_lt.mpr ⟨by dsimp only [c_j]; linarith, by dsimp only [c_j]; linarith⟩
    have hcj_le : |c_j| ≤ 1 + δ_strip := by linarith
    have hlam_le_δ : |W_raw.lam_box| ≤ δ_strip := by
      rw [abs_of_pos W_raw.hlam_pos]; exact (hlam_δ.trans_le (min_le_left _ _)).le
    have hp_eq : p = WithLp.toLp 2 ![c_j, 1 - c_j ^ 2 - W_raw.lam_box] := by
      ext i; fin_cases i
      · exact hp0
      · change p 1 = 1 - c_j ^ 2 - W_raw.lam_box; rw [hp1, hp0]
    let δ_slot : ℝ := min δ_strip (ρ_1 / 8)
    have hδs0 : 0 < δ_slot := lt_min hδ0 (by positivity)
    have hδs_lt : δ_slot < ρ_1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hslot := v6attack_outer_twist_slot_generic D_G W_raw hρ10 hρ11 hΦ_sm hΦ_bij
      hφG_cd hφG_inv hδs0 hδs_lt hlam_δ hlam_ε hlam_ρ
      (fun y hy => hφG_ball (by rcases hy with ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨q, ⟨h1.trans (min_le_left _ _), by linarith [min_le_left δ_strip (ρ_1 / 8)]⟩, rfl⟩))
      (fun t1 s1 hs1 ht1 => by
        rw [← hT_self_eq]
        exact hΦ_sheetG t1 s1 (by linarith [min_le_left δ_strip (ρ_1 / 8)]) (ht1.trans (min_le_left _ _)))
      j
    have hslot_hit : W_raw.wCore p = Φ_col (parabSheetG (WithLp.toLp 2 ![W_raw.lam_box, c_j])) := by
      rw [hp_eq, hslot.2.2.1, ← discCoreMap4D_eq_core D_G, ← hT_self_eq,
        ← hΦ_sheetG W_raw.lam_box c_j hcj_le hlam_le_δ]
    have hu_eq' : u = φ_G (WithLp.toLp 2 ![W_raw.lam_box, c_j]) :=
      (hG_strip_clean t_self u hu W_raw.lam_box c_j hcj_le hlam_le_δ
        (hEq.symm.trans hslot_hit)).2
    refine ⟨ht_eq, j, hp_eq, hu_eq', ?_⟩
    rw [hp_eq, hu_eq', hT_self_eq]; exact hslot.2.2.2
  -- 2. Global interior properties on ALL of `parabLensInt2D`:
  have hAll_off_Pbad : ∀ p ∈ parabLensInt2D, W_raw.wCore p ∉ P_bad := by
    intro p hp hmem
    by_cases hin : p ∈ K_in
    · exact hRaw_off_Pbad p hin hmem
    · by_cases hbd : p ∈ U_band
      · rcases hPbad_only _ hmem with
          ⟨k, v, hv, _, _, _, hEq, _⟩ | ⟨k, _, _, v, hv, _, _, hEq, _⟩ |
          ⟨t, u, hu, _, _, _, hEq, _⟩ | ⟨t, _, _, u, hu, _, _, hEq, _⟩ |
          ⟨k, _, v, hv, _, _, hEq, _⟩ | ⟨a, q, hq, hEq⟩
        · exact hRaw_band_B k p hbd hin ⟨v, hv, hEq⟩
        · exact hRaw_band_B k p hbd hin ⟨v, hv, hEq⟩
        · exact hRaw_band_T t p hbd hin ⟨u, hu, hEq⟩
        · exact hRaw_band_T t p hbd hin ⟨u, hu, hEq⟩
        · exact hRaw_band_B k p hbd hin ⟨v, hv, hEq⟩
        · exact hRaw_band_W a p hbd hin ⟨q, hq, hEq⟩
      · rcases hPbad_only _ hmem with
          ⟨k, v, hv, _, _, _, hEq, _⟩ | ⟨k, _, _, v, hv, _, _, hEq, _⟩ |
          ⟨t, u₁, hu₁, u₂, hu₂, hne, hEq₁, hEq₂⟩ | ⟨t₁, t₂, hne, u₁, hu₁, u₂, hu₂, hEq₁, hEq₂⟩ |
          ⟨k, _, v, hv, _, _, hEq, _⟩ | ⟨a, q, hq, hEq⟩
        · exact hOuter_no_B p hp hbd k v hv hEq.symm
        · exact hOuter_no_B p hp hbd k v hv hEq.symm
        · obtain ⟨rfl, j₁, hp₁, hu₁_eq, _⟩ := hOuter_T_slot p hp hbd t u₁ hu₁ hEq₁.symm
          obtain ⟨_, j₂, hp₂, hu₂_eq, _⟩ := hOuter_T_slot p hp hbd t u₂ hu₂ hEq₂.symm
          have hcj_eq : (-(1 / 4 : ℝ) + ((j₁.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ))) =
              (-(1 / 4 : ℝ) + ((j₂.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ))) := by
            have := congrArg (fun x : Euc 2 => x 0) (hp₁.symm.trans hp₂)
            simpa using this
          exact hne (by rw [hu₁_eq, hu₂_eq, hcj_eq])
        · obtain ⟨ht1, _⟩ := hOuter_T_slot p hp hbd t₁ u₁ hu₁ hEq₁.symm
          obtain ⟨ht2, _⟩ := hOuter_T_slot p hp hbd t₂ u₂ hu₂ hEq₂.symm
          exact hne (ht1.trans ht2.symm)
        · exact hOuter_no_B p hp hbd k v hv hEq.symm
        · exact hOuter_no_W p hp hbd a q hq hEq.symm
  have hAll_off_cext : ∀ c_i, ∀ p ∈ parabLensInt2D, ∀ s ∈ K_ext c_i, W_raw.wCore p ≠ curve_ext c_i s := by
    intro c_i p hp s hs
    by_cases hin : p ∈ K_in
    · exact hRaw_off_cext c_i p hin s hs
    · by_cases hbd : p ∈ U_band
      · exact fun h => hRaw_band_cext c_i p hbd hin ⟨s, hs, h.symm⟩
      · exact hOuter_no_cext p hp hbd c_i s hs
  have hAll_off_selfF : ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip →
      W_raw.wCore p ≠ Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0])) := by
    intro p hp s hs hEq
    by_cases hin : p ∈ K_in
    · exact hRaw_off_selfF p hin s hs hEq
    · have hv_mem : φ_F (WithLp.toLp 2 ![s, 0]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (hφF_ball ⟨WithLp.toLp 2 ![s, 0], ⟨by change |s| ≤ 1 + δ_strip; exact hs,
            by change |(0 : ℝ)| ≤ δ_strip; simp [hδ0.le]⟩, rfl⟩))
      have hF_eq := hΦ_sheetF s 0 hs (by simp [hδ0.le])
      by_cases hbd : p ∈ U_band
      · exact hRaw_band_B k_self p hbd hin ⟨φ_F (WithLp.toLp 2 ![s, 0]), hv_mem, hF_eq.symm.trans hEq.symm⟩
      · exact hOuter_no_B p hp hbd k_self (φ_F (WithLp.toLp 2 ![s, 0])) hv_mem (hEq.trans hF_eq)
  have hAll_off_selfG : ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip →
      W_raw.wCore p ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])) := by
    intro p hp s hs hEq
    by_cases hin : p ∈ K_in
    · exact hRaw_off_selfG p hin s hs hEq
    · have hu_mem : φ_G (WithLp.toLp 2 ![0, s]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (hφG_ball ⟨WithLp.toLp 2 ![0, s], ⟨by change |(0 : ℝ)| ≤ δ_strip; simp [hδ0.le],
            by change |s| ≤ 1 + δ_strip; exact hs⟩, rfl⟩))
      have hG_eq := hΦ_sheetG 0 s hs (by simp [hδ0.le])
      by_cases hbd : p ∈ U_band
      · exact hRaw_band_T t_self p hbd hin ⟨φ_G (WithLp.toLp 2 ![0, s]), hu_mem, hG_eq.symm.trans hEq.symm⟩
      · obtain ⟨_, j, _, hu_slot, _⟩ := hOuter_T_slot p hp hbd t_self (φ_G (WithLp.toLp 2 ![0, s])) hu_mem (hEq.trans hG_eq)
        have hq_eq := φ_G.injective hu_slot
        have h0 := congrArg (fun v : Euc 2 => v 0) hq_eq
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
        linarith [W_raw.hlam_pos]
  -- 3. Finiteness & classification of all three hit sets `H_B`, `H_T`, `H_W`:
  obtain ⟨U_W, hUW_open, hUW_sub, hW_sm_open⟩ := v6_wCore_contMDiffOn_open W_raw
  let H_B (k : Fin N_B) : Set (Euc 2 × Euc 2) :=
    {pv | pv.1 ∈ parabLensInt2D ∧ pv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W_raw.wCore pv.1 = B_surf k pv.2}
  have hHB_in : ∀ k, ∀ pv ∈ H_B k, pv.1 ∈ K_in ∧ pv.2 ∈ OpenD2 ∧ IsManifoldTransverseAt 4 W_raw.wCore (B_surf k) pv.1 pv.2 := by
    intro k ⟨p, v⟩ ⟨hp, hv, hEq⟩
    have hin : p ∈ K_in := by
      by_contra hnin
      by_cases hbd : p ∈ U_band
      · exact hRaw_band_B k p hbd hnin ⟨v, hv, hEq.symm⟩
      · exact hOuter_no_B p hp hbd k v hv hEq
    have hv_open : v ∈ OpenD2 := by
      rw [OpenD2, Metric.mem_ball, dist_zero_right]
      have hle : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      refine lt_of_le_of_ne hle fun heq1 => ?_
      have hK := hB_bdy_K k v heq1
      rw [← hEq] at hK
      exact Set.disjoint_left.mp W_raw.disj_K
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening W_raw.hrW_pos _ ⟨rfl, rfl, parabLensInt2D_subset_parabLens2D hp⟩, rfl⟩ hK
    exact ⟨hin, hv_open, hRaw_tr_B k p hin v hv⟩
  have hHB_fin : ∀ k, (H_B k).Finite := fun k => by
    have hfin := finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
      hKin_cpt hUW_open (hKin_sub.trans hUW_sub) hW_sm_open
      (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _) (hB_sm k).contMDiffOn
      (hRaw_tr_B k)
    exact hfin.subset fun pv hpv => ⟨(hHB_in k pv hpv).1, hpv.2.1, hpv.2.2⟩
  let H_T (t : Fin N_T) : Set (Euc 2 × Euc 2) :=
    {pu | pu.1 ∈ parabLensInt2D ∧ pu.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W_raw.wCore pu.1 = T_surf t pu.2}
  have hHT_prop : ∀ t, ∀ pu ∈ H_T t, pu.2 ∈ OpenD2 ∧ IsManifoldTransverseAt 4 W_raw.wCore (T_surf t) pu.1 pu.2 := by
    intro t ⟨p, u⟩ ⟨hp, hu, hEq⟩
    have hu_open : u ∈ OpenD2 := by
      rw [OpenD2, Metric.mem_ball, dist_zero_right]
      have hle : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      refine lt_of_le_of_ne hle fun heq1 => ?_
      have hK := hT_bdy_K t u heq1
      rw [← hEq] at hK
      exact Set.disjoint_left.mp W_raw.disj_K
        ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          Metric.self_subset_thickening W_raw.hrW_pos _ ⟨rfl, rfl, parabLensInt2D_subset_parabLens2D hp⟩, rfl⟩ hK
    have htr : IsManifoldTransverseAt 4 W_raw.wCore (T_surf t) p u := by
      by_cases hin : p ∈ K_in
      · exact hRaw_tr_T t p hin u hu
      · by_cases hbd : p ∈ U_band
        · exact absurd ⟨u, hu, hEq.symm⟩ (hRaw_band_T t p hbd hin)
        · obtain ⟨rfl, _, _, _, htr'⟩ := hOuter_T_slot p hp hbd t u hu hEq
          exact htr'
    exact ⟨hu_open, htr⟩
  have hHT_fin : ∀ t, (H_T t).Finite := fun t => by
    have hfin_in := finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
      hKin_cpt hUW_open (hKin_sub.trans hUW_sub) hW_sm_open
      (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _) (hT_sm t).contMDiffOn
      (hRaw_tr_T t)
    let slots : Set (Euc 2 × Euc 2) := Set.range fun j : Fin W_raw.m.natAbs =>
      let c_j := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W_raw.m.natAbs : ℝ))
      (WithLp.toLp 2 ![c_j, 1 - c_j ^ 2 - W_raw.lam_box], φ_G (WithLp.toLp 2 ![W_raw.lam_box, c_j]))
    refine (hfin_in.union (show slots.Finite from Set.finite_range _)).subset fun pu hpu => ?_
    by_cases hin : pu.1 ∈ K_in
    · exact Or.inl ⟨hin, hpu.2.1, hpu.2.2⟩
    · by_cases hbd : pu.1 ∈ U_band
      · exact absurd ⟨pu.2, hpu.2.1, hpu.2.2.symm⟩ (hRaw_band_T t pu.1 hbd hin)
      · obtain ⟨_, j, hp_eq, hu_eq, _⟩ := hOuter_T_slot pu.1 hpu.1 hbd t pu.2 hpu.2.1 hpu.2.2
        exact Or.inr ⟨j, Prod.ext hp_eq.symm hu_eq.symm⟩
  let H_W (a : Fin N_W) : Set (Euc 2 × Euc 2) :=
    {pq | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ W_raw.wCore pq.1 = (W_prev a).wCore pq.2}
  have hHW_prop : ∀ a, ∀ pq ∈ H_W a, pq.1 ∈ K_in ∧ pq.1 ∈ parabLensInt2D ∧ pq.2 ∈ parabLensInt2D ∧
      IsManifoldTransverseAt 4 W_raw.wCore (W_prev a).wCore pq.1 pq.2 := by
    intro a ⟨p, q⟩ ⟨hp, hq, hEq⟩
    have hp_int : p ∈ parabLensInt2D := by
      by_contra hni
      have hpb : p ∈ parabLensBdry2D := by
        refine ⟨hp.1, ?_⟩
        by_contra hnor; push Not at hnor
        have hs1 : |p 0| < 1 := by
          refine lt_of_le_of_ne hp.1 fun heq1 => ?_
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          exact hnor.1 (by linarith [hp.2.1, hp.2.2])
        exact hni ⟨hs1, lt_of_le_of_ne hp.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hp.2.2 hnor.2⟩
      have h4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hpb.1, hpb.2⟩
      have hbd_eq : W_raw.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        change W_raw.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
        rw [W_raw.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_raw.hrtop_pos _ h4),
          topTwistDiffeo_fixes_parabLensBdry4D _ h4]
      exact Set.disjoint_left.mp (hW_col_disj a) ⟨q, hq, hEq.symm.trans hbd_eq⟩
        ⟨_, Metric.self_subset_thickening hρ10 _ h4, rfl⟩
    have hin : p ∈ K_in := by
      by_contra hnin
      by_cases hbd : p ∈ U_band
      · exact hRaw_band_W a p hbd hnin ⟨q, hq, hEq.symm⟩
      · exact hOuter_no_W p hp_int hbd a q hq hEq
    have hq_int : q ∈ parabLensInt2D := by
      by_contra hni
      have hqb : q ∈ parabLensBdry2D := by
        refine ⟨hq.1, ?_⟩
        by_contra hnor; push Not at hnor
        have hs1 : |q 0| < 1 := by
          refine lt_of_le_of_ne hq.1 fun heq1 => ?_
          have hsq : q 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          exact hnor.1 (by linarith [hq.2.1, hq.2.2])
        exact hni ⟨hs1, lt_of_le_of_ne hq.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hq.2.2 hnor.2⟩
      exact hRaw_off_Wbdry a p hin q hqb hEq
    exact ⟨hin, hp_int, hq_int, hRaw_tr_W a p hin q hq⟩
  have hHW_fin : ∀ a, (H_W a).Finite := fun a => by
    obtain ⟨U_a, hUa_open, hUa_sub, hWa_sm⟩ := v6_wCore_contMDiffOn_open (W_prev a)
    have hfin := finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
      hKin_cpt hUW_open (hKin_sub.trans hUW_sub) hW_sm_open
      isCompact_parabLens2D hUa_open hUa_sub hWa_sm (hRaw_tr_W a)
    exact hfin.subset fun pq hpq => ⟨(hHW_prop a pq hpq).1, hpq.2.1, hpq.2.2⟩
  -- 4. Narrow strip width `a_g > 0` and closed `L_keep`:
  obtain ⟨a_F, haF0, haF_le, haF_off⟩ := v6_exists_strip_width_avoid_finite (φ := φ_F)
    ((hHB_fin k_self).image Prod.snd) hδ0 (fun v hv s hs hEq => by
      rcases hv with ⟨⟨p, v'⟩, hpv, rfl⟩
      exact hAll_off_selfF p hpv.1 s hs (hpv.2.2.trans (by rw [hEq, ← hΦ_sheetF s 0 hs (by simp [hδ0.le])])))
  obtain ⟨a_G, haG0, haG_le, haG_off⟩ := v6_exists_strip_width_avoid_finite_G (φ := φ_G)
    ((hHT_fin t_self).image Prod.snd) hδ0 (fun u hu s hs hEq => by
      rcases hu with ⟨⟨p, u'⟩, hpu, rfl⟩
      exact hAll_off_selfG p hpu.1 s hs (hpu.2.2.trans (by rw [hEq, ← hΦ_sheetG 0 s hs (by simp [hδ0.le])])))
  let a_g : ℝ := min (min a_F a_G) (min (W_raw.r_top / 2) (W_raw.lam_box / 2))
  have hag0 : 0 < a_g := lt_min (lt_min haF0 haG0) (lt_min (half_pos W_raw.hrtop_pos) (half_pos W_raw.hlam_pos))
  have hag_le_F : a_g ≤ a_F := (min_le_left _ _).trans (min_le_left _ _)
  have hag_le_G : a_g ≤ a_G := (min_le_left _ _).trans (min_le_right _ _)
  have hag_le_δ : a_g ≤ δ_strip := hag_le_F.trans haF_le
  have hag_le_rtop : a_g ≤ W_raw.r_top :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [W_raw.hrtop_pos]))
  let rectF : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + a_g ∧ |q 1| ≤ a_g}
  let rectG : Set (Euc 2) := {q : Euc 2 | |q 1| ≤ 1 + a_g ∧ |q 0| ≤ a_g}
  let arcF0 : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + δ_strip ∧ q 1 = 0}
  let arcG0 : Set (Euc 2) := {q : Euc 2 | |q 1| ≤ 1 + δ_strip ∧ q 0 = 0}
  have hrectF_cpt : IsCompact rectF := by
    have hsub : rectF = (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc (-(1 + a_g)) (1 + a_g) ×ˢ Set.Icc (-a_g) a_g) := by
      ext q; constructor
      · intro ⟨h0, h1⟩; refine ⟨(q 0, q 1), ⟨abs_le.mp h0, abs_le.mp h1⟩, ?_⟩; ext i; fin_cases i <;> rfl
      · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact ⟨by change |s| ≤ 1 + a_g; exact abs_le.mpr hs,
          by change |t| ≤ a_g; exact abs_le.mpr ht⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_fst; exact continuous_snd]))
  have hrectG_cpt : IsCompact rectG := by
    have hsub : rectG = (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc (-a_g) a_g ×ˢ Set.Icc (-(1 + a_g)) (1 + a_g)) := by
      ext q; constructor
      · intro ⟨h1, h0⟩; refine ⟨(q 0, q 1), ⟨abs_le.mp h0, abs_le.mp h1⟩, ?_⟩; ext i; fin_cases i <;> rfl
      · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩; exact ⟨by change |s| ≤ 1 + a_g; exact abs_le.mpr hs,
          by change |t| ≤ a_g; exact abs_le.mpr ht⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_fst; exact continuous_snd]))
  have harcF0_cpt : IsCompact arcF0 := by
    have hsub : arcF0 = (fun s : ℝ => WithLp.toLp 2 ![s, 0]) '' Set.Icc (-(1 + δ_strip)) (1 + δ_strip) := by
      ext q; constructor
      · intro ⟨h0, h1⟩; refine ⟨q 0, abs_le.mp h0, ?_⟩; ext i; fin_cases i <;> [rfl; exact h1.symm]
      · rintro ⟨s, hs, rfl⟩; exact ⟨by change |s| ≤ 1 + δ_strip; exact abs_le.mpr hs, rfl⟩
    rw [hsub]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const]))
  have harcG0_cpt : IsCompact arcG0 := by
    have hsub : arcG0 = (fun s : ℝ => WithLp.toLp 2 ![0, s]) '' Set.Icc (-(1 + δ_strip)) (1 + δ_strip) := by
      ext q; constructor
      · intro ⟨h1, h0⟩; refine ⟨q 1, abs_le.mp h1, ?_⟩; ext i; fin_cases i <;> [exact h0.symm; rfl]
      · rintro ⟨s, hs, rfl⟩; exact ⟨by change |s| ≤ 1 + δ_strip; exact abs_le.mpr hs, rfl⟩
    rw [hsub]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_const; exact continuous_id]))
  let A_F : Set M := (B_surf k_self ∘ φ_F) '' rectF
  let A_G : Set M := (T_surf t_self ∘ φ_G) '' rectG
  let ArcF : Set M := (B_surf k_self ∘ φ_F) '' arcF0
  let ArcG : Set M := (T_surf t_self ∘ φ_G) '' arcG0
  have hAF_cl : IsClosed A_F := (hrectF_cpt.image ((hB_sm k_self).continuous.comp φ_F.continuous)).isClosed
  have hAG_cl : IsClosed A_G := (hrectG_cpt.image ((hT_sm t_self).continuous.comp φ_G.continuous)).isClosed
  have hArcF_cl : IsClosed ArcF := (harcF0_cpt.image ((hB_sm k_self).continuous.comp φ_F.continuous)).isClosed
  have hArcG_cl : IsClosed ArcG := (harcG0_cpt.image ((hT_sm t_self).continuous.comp φ_G.continuous)).isClosed
  let L_keep : Set M := A_F ∪ A_G ∪ (⋃ c_i, curve_ext c_i '' K_ext c_i) ∪ ArcF ∪ ArcG
  have hLkeep_cl : IsClosed L_keep :=
    (((hAF_cl.union hAG_cl).union (isClosed_iUnion_of_finite fun c_i =>
      ((hKext_cpt c_i).image (hcext_cont c_i)).isClosed)).union hArcF_cl).union hArcG_cl
  have hInt_off_Lkeep : ∀ p ∈ parabLensInt2D, W_raw.wCore p ∉ L_keep := by
    intro p hp hmem
    rcases hmem with (((⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩) | hC) | ⟨q, hq, hEq⟩) | ⟨q, hq, hEq⟩
    · have hq_rec : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
      have hv_cb : φ_F q ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (hφF_ball ⟨q, ⟨by linarith [hq.1], hq.2.trans hag_le_δ⟩, rfl⟩))
      exact haF_off (φ_F q) ⟨(p, φ_F q), ⟨hp, hv_cb, hEq.symm⟩, rfl⟩ (q 0) (q 1)
        (by linarith [hq.1]) (hq.2.trans hag_le_F) (by rw [hq_rec])
    · have hq_rec : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
      have hu_cb : φ_G q ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (hφG_ball ⟨q, ⟨hq.2.trans hag_le_δ, by linarith [hq.1]⟩, rfl⟩))
      exact haG_off (φ_G q) ⟨(p, φ_G q), ⟨hp, hu_cb, hEq.symm⟩, rfl⟩ (q 0) (q 1)
        (by linarith [hq.1]) (hq.2.trans hag_le_G) (by rw [hq_rec])
    · obtain ⟨c_i, s, hs, hEq⟩ := Set.mem_iUnion.mp hC
      exact hAll_off_cext c_i p hp s hs hEq.symm
    · have hq_rec : (WithLp.toLp 2 ![q 0, (0 : ℝ)] : Euc 2) = q := by
        ext i; fin_cases i <;> [rfl; exact hq.2.symm]
      have hΦ := hΦ_sheetF (q 0) 0 hq.1 (by simp [hδ0.le])
      exact hAll_off_selfF p hp (q 0) hq.1 (hEq.symm.trans (by change B_surf k_self (φ_F q) = _; rw [← hq_rec]; exact hΦ.symm))
    · have hq_rec : (WithLp.toLp 2 ![(0 : ℝ), q 1] : Euc 2) = q := by
        ext i; fin_cases i <;> [exact hq.2.symm; rfl]
      have hΦ := hΦ_sheetG 0 (q 1) hq.1 (by simp [hδ0.le])
      exact hAll_off_selfG p hp (q 1) hq.1 (hEq.symm.trans (by change T_surf t_self (φ_G q) = _; rw [← hq_rec]; exact hΦ.symm))
  have hBdry_sub_Lkeep : Φ_col '' parabLensBdry4D ⊆ L_keep := by
    rintro _ ⟨z, hz, rfl⟩
    rcases v6_parabLensBdry4D_cases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · refine Or.inl (Or.inl (Or.inl (Or.inl ⟨WithLp.toLp 2 ![s, 0],
        ⟨by change |s| ≤ 1 + a_g; linarith, by change |(0 : ℝ)| ≤ a_g; simp [hag0.le]⟩,
        (hΦ_sheetF s 0 (by linarith) (by simp [hδ0.le])).symm⟩)))
    · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨WithLp.toLp 2 ![0, s],
        ⟨by change |s| ≤ 1 + a_g; linarith, by change |(0 : ℝ)| ≤ a_g; simp [hag0.le]⟩,
        (hΦ_sheetG 0 s (by linarith) (by simp [hδ0.le])).symm⟩)))
  -- 5. Enumerate all hit external points as `tag : Fin N_ext → V6ExtTag N_B N_T N_W`:
  let S_tag : Set (V6ExtTag N_B N_T N_W) :=
    (⋃ k, (fun v => Sum.inl (k, v)) '' (Prod.snd '' H_B k)) ∪
    (⋃ t, (fun u => Sum.inr (Sum.inl (t, u))) '' (Prod.snd '' H_T t)) ∪
    (⋃ a, (fun q => Sum.inr (Sum.inr (a, q))) '' (Prod.snd '' H_W a))
  have hStag_fin : S_tag.Finite :=
    ((Set.finite_iUnion fun k => ((hHB_fin k).image Prod.snd).image _).union
      (Set.finite_iUnion fun t => ((hHT_fin t).image Prod.snd).image _)).union
      (Set.finite_iUnion fun a => ((hHW_fin a).image Prod.snd).image _)
  let fs_tag : Finset (V6ExtTag N_B N_T N_W) := hStag_fin.toFinset
  let N_ext : ℕ := fs_tag.card
  let e_tag : Fin N_ext ≃ {x // x ∈ fs_tag} := fs_tag.equivFin.symm
  let tag : Fin N_ext → V6ExtTag N_B N_T N_W := fun j => (e_tag j).1
  have htag_inj : Function.Injective tag := fun j₁ j₂ h => e_tag.injective (Subtype.ext h)
  have htag_mem : ∀ j, tag j ∈ S_tag := fun j => hStag_fin.mem_toFinset.mp (e_tag j).2
  let valOfTag : V6ExtTag N_B N_T N_W → M := fun x =>
    match x with
    | Sum.inl (k, v) => B_surf k v
    | Sum.inr (Sum.inl (t, u)) => T_surf t u
    | Sum.inr (Sum.inr (a, q)) => (W_prev a).wCore q
  have htag_hit : ∀ j, ∃ p ∈ parabLensInt2D, W_raw.wCore p = valOfTag (tag j) := fun j => by
    rcases htag_mem j with (hB | hT) | hW
    · obtain ⟨k, _, ⟨⟨p, v⟩, hpv, rfl⟩, hEq⟩ := Set.mem_iUnion.mp hB
      rw [← hEq]; exact ⟨p, hpv.1, hpv.2.2⟩
    · obtain ⟨t, _, ⟨⟨p, u⟩, hpu, rfl⟩, hEq⟩ := Set.mem_iUnion.mp hT
      rw [← hEq]; exact ⟨p, hpu.1, hpu.2.2⟩
    · obtain ⟨a, _, ⟨⟨p, q⟩, hpq, rfl⟩, hEq⟩ := Set.mem_iUnion.mp hW
      rw [← hEq]; exact ⟨p, (hHW_prop a (p, q) hpq).2.1, hpq.2.2⟩
  have htag_dom : ∀ j,
      match tag j with
      | Sum.inl (_, v) => v ∈ OpenD2
      | Sum.inr (Sum.inl (_, u)) => u ∈ OpenD2
      | Sum.inr (Sum.inr (_, q)) => q ∈ parabLensInt2D := fun j => by
    rcases htag_mem j with (hB | hT) | hW
    · obtain ⟨k, _, ⟨⟨p, v⟩, hpv, rfl⟩, hEq⟩ := Set.mem_iUnion.mp hB
      rw [← hEq]; exact (hHB_in k (p, v) hpv).2.1
    · obtain ⟨t, _, ⟨⟨p, u⟩, hpu, rfl⟩, hEq⟩ := Set.mem_iUnion.mp hT
      rw [← hEq]; exact (hHT_prop t (p, u) hpu).1
    · obtain ⟨a, _, ⟨⟨p, q⟩, hpq, rfl⟩, hEq⟩ := Set.mem_iUnion.mp hW
      rw [← hEq]; exact (hHW_prop a (p, q) hpq).2.2.1
  have htag_not_Pbad : ∀ j, valOfTag (tag j) ∉ P_bad := fun j => by
    obtain ⟨p, hp, hEq⟩ := htag_hit j; rw [← hEq]; exact hAll_off_Pbad p hp
  have htag_not_Lkeep : ∀ j, valOfTag (tag j) ∉ L_keep := fun j => by
    obtain ⟨p, hp, hEq⟩ := htag_hit j; rw [← hEq]; exact hInt_off_Lkeep p hp
  have hval_inj : Function.Injective (fun j => valOfTag (tag j)) := by
    intro j₁ j₂ hEq
    dsimp only at hEq
    by_contra hne
    have htne : tag j₁ ≠ tag j₂ := fun h => hne (htag_inj h)
    have hnotP := htag_not_Pbad j₁
    have hdom1 := htag_dom j₁; have hdom2 := htag_dom j₂
    cases hx1 : tag j₁ with
    | inl kv1 =>
      rcases kv1 with ⟨k₁, v₁⟩; rw [hx1] at hEq hnotP hdom1
      have hv1 : v₁ ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hdom1
      cases hx2 : tag j₂ with
      | inl kv2 =>
        rcases kv2 with ⟨k₂, v₂⟩; rw [hx2] at hEq hdom2
        have hv2 : v₂ ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hdom2
        by_cases hk : k₁ = k₂
        · subst hk
          have hvne : v₁ ≠ v₂ := fun hv => htne (by rw [hx1, hx2, hv])
          exact hnotP (hPbad_B_dp k₁ v₁ hv1 v₂ hv2 hvne hEq)
        · exact hnotP (hPbad_B_cross k₁ k₂ hk v₁ hv1 v₂ hv2 hEq)
      | inr tuw2 =>
        cases tuw2 with
        | inl tu2 =>
          rcases tu2 with ⟨t₂, u₂⟩; rw [hx2] at hEq hdom2
          exact hnotP (hPbad_BT k₁ t₂ v₁ hv1 u₂ (Metric.ball_subset_closedBall hdom2) hEq)
        | inr aq2 =>
          rcases aq2 with ⟨a₂, q₂⟩; rw [hx2] at hEq hdom2
          exact hnotP (by rw [hEq]; exact hPbad_WB a₂ k₁ q₂ hdom2 v₁ hv1 hEq.symm)
    | inr tuw1 =>
      cases tuw1 with
      | inl tu1 =>
        rcases tu1 with ⟨t₁, u₁⟩; rw [hx1] at hEq hnotP hdom1
        have hu1 : u₁ ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hdom1
        cases hx2 : tag j₂ with
        | inl kv2 =>
          rcases kv2 with ⟨k₂, v₂⟩; rw [hx2] at hEq hdom2
          exact hnotP (by rw [hEq]; exact hPbad_BT k₂ t₁ v₂ (Metric.ball_subset_closedBall hdom2) u₁ hu1 hEq.symm)
        | inr tuw2 =>
          cases tuw2 with
          | inl tu2 =>
            rcases tu2 with ⟨t₂, u₂⟩; rw [hx2] at hEq hdom2
            have hu2 : u₂ ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hdom2
            by_cases ht : t₁ = t₂
            · subst ht
              have hune : u₁ ≠ u₂ := fun hu => htne (by rw [hx1, hx2, hu])
              exact hnotP (hPbad_T_dp t₁ u₁ hu1 u₂ hu2 hune hEq)
            · exact hnotP (hPbad_T_cross t₁ t₂ ht u₁ hu1 u₂ hu2 hEq)
          | inr aq2 =>
            rcases aq2 with ⟨a₂, q₂⟩; rw [hx2] at hEq hdom2
            exact hnotP (by rw [hEq]; exact hPbad_WT a₂ t₁ q₂ hdom2 u₁ hu1 hEq.symm)
      | inr aq1 =>
        rcases aq1 with ⟨a₁, q₁⟩; rw [hx1] at hEq hnotP hdom1
        have hq1 : q₁ ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hdom1
        cases hx2 : tag j₂ with
        | inl kv2 =>
          rcases kv2 with ⟨k₂, v₂⟩; rw [hx2] at hEq hdom2
          exact hnotP (hPbad_WB a₁ k₂ q₁ hdom1 v₂ (Metric.ball_subset_closedBall hdom2) hEq)
        | inr tuw2 =>
          cases tuw2 with
          | inl tu2 =>
            rcases tu2 with ⟨t₂, u₂⟩; rw [hx2] at hEq hdom2
            exact hnotP (hPbad_WT a₁ t₂ q₁ hdom1 u₂ (Metric.ball_subset_closedBall hdom2) hEq)
          | inr aq2 =>
            rcases aq2 with ⟨a₂, q₂⟩; rw [hx2] at hEq hdom2
            have hq2 : q₂ ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hdom2
            by_cases ha : a₁ = a₂
            · subst ha
              have hqne : q₁ ≠ q₂ := fun hq => htne (by rw [hx1, hx2, hq])
              exact hnotP (hPbad_W_dp a₁ q₁ hq1 q₂ hq2 hqne hEq)
            · exact hnotP (hPbad_W_cross a₁ a₂ ha q₁ hq1 q₂ hq2 hEq)
  -- 6. Choose pairwise-disjoint isolated balls around `valOfTag (tag j)` avoiding `L_keep ∪ P_bad`:
  let Z_forbid : Set M := L_keep ∪ P_bad
  have hZforbid_cl : IsClosed Z_forbid := hLkeep_cl.union hPbad_fin.isClosed
  have hsep_ex : ∃ δ_sep : ℝ, 0 < δ_sep ∧
      (∀ j₁ j₂ : Fin N_ext, j₁ ≠ j₂ → 2 * δ_sep < dist (valOfTag (tag j₁)) (valOfTag (tag j₂))) ∧
      (∀ j : Fin N_ext, Disjoint (Metric.ball (valOfTag (tag j)) δ_sep) Z_forbid) := by
    have hpt : ∀ j : Fin N_ext, ∃ d : ℝ, 0 < d ∧ Disjoint (Metric.ball (valOfTag (tag j)) d) Z_forbid := by
      intro j
      have hnot : valOfTag (tag j) ∉ Z_forbid := fun h => h.elim (htag_not_Lkeep j) (htag_not_Pbad j)
      obtain ⟨d, hd0, hdsub⟩ := Metric.isOpen_iff.mp hZforbid_cl.isOpen_compl _ hnot
      exact ⟨d, hd0, Set.disjoint_left.mpr fun x hx hZ => hdsub hx hZ⟩
    choose df hdf0 hdf using hpt
    let pairs : Finset (Fin N_ext × Fin N_ext) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
    let S1 : Finset ℝ := Finset.univ.image df
    let S2 : Finset ℝ := pairs.image fun p => dist (valOfTag (tag p.1)) (valOfTag (tag p.2)) / 3
    let S_all : Finset ℝ := insert 1 (S1 ∪ S2)
    let δ_sep := S_all.min' (Finset.insert_nonempty _ _)
    have hδ0' : 0 < δ_sep := by
      dsimp only [δ_sep]; rw [Finset.lt_min'_iff]; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact zero_lt_one
      · rcases Finset.mem_union.mp hv' with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩; exact hdf0 j
        · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
          have hne := (Finset.mem_filter.mp hp).2
          exact div_pos (dist_pos.mpr fun heq => hne (hval_inj heq)) (by norm_num)
    refine ⟨δ_sep, hδ0', fun j₁ j₂ hne => ?_, fun j => ?_⟩
    · have hp : (j₁, j₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
      have hle : δ_sep ≤ dist (valOfTag (tag j₁)) (valOfTag (tag j₂)) / 3 :=
        Finset.min'_le S_all _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j₁, j₂), hp, rfl⟩)))
      have hpos : 0 < dist (valOfTag (tag j₁)) (valOfTag (tag j₂)) := dist_pos.mpr fun heq => hne (hval_inj heq)
      linarith
    · have hle : δ_sep ≤ df j :=
        Finset.min'_le S_all _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
      exact (hdf j).mono_left (Metric.ball_subset_ball hle)
  obtain ⟨δ_sep, hδsep0, hδsep_pair, hδsep_forbid⟩ := hsep_ex
  -- 7. For each `j : Fin N_ext`, choose `r_aff j`, `extSurf j`, `c_ext j`, `r_ext j`:
  have hpatch : ∀ j : Fin N_ext,
      ∃ (ra : ℝ) (surf : Euc 2 → M) (c_e : Euc 2) (re : ℝ),
        0 < ra ∧ 0 < re ∧
        ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ surf ∧
        surf c_e = valOfTag (tag j) ∧
        surf '' Metric.closedBall c_e re ⊆ Metric.ball (valOfTag (tag j)) δ_sep ∧
        (∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall c_e re, W_raw.wCore p = surf y →
          p ∈ parabLensInt2D ∧ y = c_e ∧ IsManifoldTransverseAt 4 W_raw.wCore surf p y) ∧
        (match tag j with
        | Sum.inl (k, v₀) => surf = B_surf k ∧ c_e = v₀ ∧ Metric.closedBall v₀ re ⊆ OpenD2
        | Sum.inr (Sum.inl (t, u₀)) => surf = T_surf t ∧ c_e = u₀ ∧ Metric.closedBall u₀ re ⊆ OpenD2
        | Sum.inr (Sum.inr (a, q₀)) =>
            c_e = 0 ∧ re < 1 / 2 ∧ Metric.closedBall q₀ (2 * ra) ⊆ parabLensInt2D ∧
            (∀ u ∈ Metric.closedBall (0 : Euc 2) 1, surf u = (W_prev a).wCore (q₀ + ra • u))) := by
    intro j
    have hdomj := htag_dom j
    cases htj : tag j with
    | inl kv =>
      rcases kv with ⟨k, v₀⟩; rw [htj] at hdomj
      obtain ⟨r₁, hr10, hr1_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball : IsOpen OpenD2) v₀ hdomj
      obtain ⟨r₂, hr20, hr2_sep⟩ := v6_exists_pos_radius_for_finite_pts (c := v₀) ((hHB_fin k).image Prod.snd)
      have hpre_open : IsOpen (B_surf k ⁻¹' Metric.ball (B_surf k v₀) δ_sep) :=
        Metric.isOpen_ball.preimage (hB_sm k).continuous
      obtain ⟨r₃, hr30, hr3_sub⟩ := Metric.isOpen_iff.mp hpre_open v₀ (Metric.mem_ball_self hδsep0)
      let re : ℝ := min (min (r₁ / 2) r₂) (r₃ / 2)
      have hre0 : 0 < re := lt_min (lt_min (half_pos hr10) hr20) (half_pos hr30)
      have hre_sub_open : Metric.closedBall v₀ re ⊆ OpenD2 := fun x hx =>
        hr1_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr10)))
      have hre_img : B_surf k '' Metric.closedBall v₀ re ⊆ Metric.ball (B_surf k v₀) δ_sep := by
        rintro _ ⟨x, hx, rfl⟩
        exact hr3_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr30)))
      refine ⟨1, B_surf k, v₀, re, zero_lt_one, hre0, hB_sm k, by simp [htj, valOfTag],
        by simpa [htj, valOfTag] using hre_img, ?_, rfl, rfl, hre_sub_open⟩
      intro p hp y hy hEq
      have hp_int : p ∈ parabLensInt2D := by
        by_contra hni
        have hpb : p ∈ parabLensBdry2D := by
          refine ⟨hp.1, ?_⟩
          by_contra hnor; push Not at hnor
          have hs1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun heq1 => by
            have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
            exact hnor.1 (by linarith [hp.2.1, hp.2.2])
          exact hni ⟨hs1, lt_of_le_of_ne hp.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hp.2.2 hnor.2⟩
        have h4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hpb.1, hpb.2⟩
        have hbd : W_raw.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
          change W_raw.Ψ_W _ = _
          rw [W_raw.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_raw.hrtop_pos _ h4),
            topTwistDiffeo_fixes_parabLensBdry4D _ h4]
        have hmem_L : B_surf k y ∈ L_keep := hBdry_sub_Lkeep ⟨_, h4, hbd.symm.trans hEq⟩
        exact Set.disjoint_left.mp (hδsep_forbid j) (by simpa [htj, valOfTag] using hre_img ⟨y, hy, rfl⟩) (Or.inl hmem_L)
      have hy_cb : y ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall (hre_sub_open hy)
      have hy_eq : y = v₀ := by
        by_contra hne
        have hgt := hr2_sep y ⟨(p, y), ⟨hp_int, hy_cb, hEq⟩, rfl⟩ hne
        have hle := Metric.mem_closedBall.mp hy
        have : re ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      subst hy_eq
      exact ⟨hp_int, rfl, (hHB_in k (p, y) ⟨hp_int, hy_cb, hEq⟩).2.2⟩
    | inr tuw =>
      cases tuw with
      | inl tu =>
        rcases tu with ⟨t, u₀⟩; rw [htj] at hdomj
        obtain ⟨r₁, hr10, hr1_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball : IsOpen OpenD2) u₀ hdomj
        obtain ⟨r₂, hr20, hr2_sep⟩ := v6_exists_pos_radius_for_finite_pts (c := u₀) ((hHT_fin t).image Prod.snd)
        have hpre_open : IsOpen (T_surf t ⁻¹' Metric.ball (T_surf t u₀) δ_sep) :=
          Metric.isOpen_ball.preimage (hT_sm t).continuous
        obtain ⟨r₃, hr30, hr3_sub⟩ := Metric.isOpen_iff.mp hpre_open u₀ (Metric.mem_ball_self hδsep0)
        let re : ℝ := min (min (r₁ / 2) r₂) (r₃ / 2)
        have hre0 : 0 < re := lt_min (lt_min (half_pos hr10) hr20) (half_pos hr30)
        have hre_sub_open : Metric.closedBall u₀ re ⊆ OpenD2 := fun x hx =>
          hr1_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr10)))
        have hre_img : T_surf t '' Metric.closedBall u₀ re ⊆ Metric.ball (T_surf t u₀) δ_sep := by
          rintro _ ⟨x, hx, rfl⟩
          exact hr3_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr30)))
        refine ⟨1, T_surf t, u₀, re, zero_lt_one, hre0, hT_sm t, by simp [htj, valOfTag],
          by simpa [htj, valOfTag] using hre_img, ?_, rfl, rfl, hre_sub_open⟩
        intro p hp y hy hEq
        have hp_int : p ∈ parabLensInt2D := by
          by_contra hni
          have hpb : p ∈ parabLensBdry2D := by
            refine ⟨hp.1, ?_⟩
            by_contra hnor; push Not at hnor
            have hs1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun heq1 => by
              have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
              exact hnor.1 (by linarith [hp.2.1, hp.2.2])
            exact hni ⟨hs1, lt_of_le_of_ne hp.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hp.2.2 hnor.2⟩
          have h4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hpb.1, hpb.2⟩
          have hbd : W_raw.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
            change W_raw.Ψ_W _ = _
            rw [W_raw.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_raw.hrtop_pos _ h4),
              topTwistDiffeo_fixes_parabLensBdry4D _ h4]
          have hmem_L : T_surf t y ∈ L_keep := hBdry_sub_Lkeep ⟨_, h4, hbd.symm.trans hEq⟩
          exact Set.disjoint_left.mp (hδsep_forbid j) (by simpa [htj, valOfTag] using hre_img ⟨y, hy, rfl⟩) (Or.inl hmem_L)
        have hy_cb : y ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall (hre_sub_open hy)
        have hy_eq : y = u₀ := by
          by_contra hne
          have hgt := hr2_sep y ⟨(p, y), ⟨hp_int, hy_cb, hEq⟩, rfl⟩ hne
          have hle := Metric.mem_closedBall.mp hy
          have : re ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        subst hy_eq
        exact ⟨hp_int, rfl, (hHT_prop t (p, y) ⟨hp_int, hy_cb, hEq⟩).2⟩
      | inr aq =>
        rcases aq with ⟨a, q₀⟩; rw [htj] at hdomj
        obtain ⟨r₁, hr10, hr1_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D q₀ hdomj
        let ra : ℝ := min (r₁ / 4) ((W_prev a).r_W / 4)
        have hra0 : 0 < ra := lt_min (by positivity) (by positivity [(W_prev a).hrW_pos])
        have hra_sub : Metric.closedBall q₀ (2 * ra) ⊆ parabLensInt2D := fun x hx =>
          hr1_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith [min_le_left (r₁ / 4) ((W_prev a).r_W / 4)]))
        let inc : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]
        have hinc_cd : ContDiff ℝ ∞ inc := by
          refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
          fin_cases k
          · exact contDiff_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
          · exact contDiff_const
        let surf : Euc 2 → M := fun u => (W_prev a).wCore (v6attackBumpAffine2D q₀ ra u)
        have hsurf_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ surf := fun u => by
          have hmem_b : v6attackBumpAffine2D q₀ ra u ∈ Metric.ball q₀ (2 * ra) :=
            v6attackBumpAffine2D_mem_ball hra0 u
          have hmem_th : inc (v6attackBumpAffine2D q₀ ra u) ∈ Metric.thickening (W_prev a).r_W parabLens4D := by
            refine Metric.mem_thickening_iff.mpr ⟨inc q₀, ⟨rfl, rfl, parabLensInt2D_subset_parabLens2D hdomj⟩, ?_⟩
            have hdist : dist (inc (v6attackBumpAffine2D q₀ ra u)) (inc q₀) = dist (v6attackBumpAffine2D q₀ ra u) q₀ := by
              rw [dist_eq_norm, dist_eq_norm]
              have hsq : ‖inc (v6attackBumpAffine2D q₀ ra u) - inc q₀‖ ^ 2 = ‖v6attackBumpAffine2D q₀ ra u - q₀‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
                simp [inc, Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (inc (v6attackBumpAffine2D q₀ ra u) - inc q₀), norm_nonneg (v6attackBumpAffine2D q₀ ra u - q₀)]
            rw [hdist]
            have hlt := Metric.mem_ball.mp hmem_b
            linarith [min_le_right (r₁ / 4) ((W_prev a).r_W / 4)]
          exact ((W_prev a).contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem_th)).comp u
            (hinc_cd.comp (v6attackBumpAffine2D_contDiff q₀ ra)).contMDiff.contMDiffAt
        have hsurf_aff : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, surf u = (W_prev a).wCore (q₀ + ra • u) := fun u hu => by
          dsimp only [surf]; rw [v6attackBumpAffine2D_eq_affine (mem_closedBall_zero_iff.mp hu)]
        have hsurf0 : surf 0 = (W_prev a).wCore q₀ := by
          rw [hsurf_aff 0 (Metric.mem_closedBall_self zero_le_one)]; simp
        obtain ⟨r₂, hr20, hr2_sep⟩ := v6_exists_pos_radius_for_finite_pts (c := q₀) ((hHW_fin a).image Prod.snd)
        have hpre_open : IsOpen (surf ⁻¹' Metric.ball (surf 0) δ_sep) :=
          Metric.isOpen_ball.preimage hsurf_sm.continuous
        obtain ⟨r₃, hr30, hr3_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 (Metric.mem_ball_self hδsep0)
        let re : ℝ := min (min (1 / 4 : ℝ) (r₂ / ra)) (r₃ / 2)
        have hre0 : 0 < re := lt_min (lt_min (by norm_num) (div_pos hr20 hra0)) (half_pos hr30)
        have hre_lt : re < 1 / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
        have hre_img : surf '' Metric.closedBall (0 : Euc 2) re ⊆ Metric.ball ((W_prev a).wCore q₀) δ_sep := by
          rintro _ ⟨u, hu, rfl⟩
          rw [← hsurf0]
          exact hr3_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr30)))
        refine ⟨ra, surf, 0, re, hra0, hre0, hsurf_sm, by simpa [htj, valOfTag] using hsurf0,
          by simpa [htj, valOfTag] using hre_img, ?_, rfl, hre_lt, hra_sub, hsurf_aff⟩
        intro p hp y hy hEq
        have hy_cb1 : y ∈ Metric.closedBall (0 : Euc 2) 1 :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hEq' : W_raw.wCore p = (W_prev a).wCore (q₀ + ra • y) := hEq.trans (hsurf_aff y hy_cb1)
        have hqy_int : q₀ + ra • y ∈ parabLensInt2D := hra_sub (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hra0.le]
          have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy_cb1
          nlinarith)
        have hprop := hHW_prop a (p, q₀ + ra • y) ⟨hp, parabLensInt2D_subset_parabLens2D hqy_int, hEq'⟩
        have hy_zero : y = 0 := by
          by_contra hne
          have hqne : q₀ + ra • y ≠ q₀ := fun h => hne (smul_right_injective (Euc 2) hra0.ne' (by simpa using add_left_cancel (h.trans (add_zero q₀).symm)))
          have hgt := hr2_sep (q₀ + ra • y) ⟨(p, q₀ + ra • y), ⟨hp, parabLensInt2D_subset_parabLens2D hqy_int, hEq'⟩, rfl⟩ hqne
          have hdist : dist (q₀ + ra • y) q₀ = ra * ‖y‖ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hra0.le]
          have hyle : ‖y‖ ≤ re := mem_closedBall_zero_iff.mp hy
          have hre_r2 : ra * re ≤ r₂ := by
            have : re ≤ r₂ / ra := (min_le_left _ _).trans (min_le_right _ _)
            exact (le_div_iff₀' hra0).mp this
          rw [hdist] at hgt; nlinarith
        subst hy_zero
        refine ⟨hprop.2.1, rfl, ?_⟩
        -- Transfer transversality from `(W_prev a).wCore` at `q₀` to `surf` at `0`:
        have htr0 := hprop.2.2.2; simp only [smul_zero, add_zero] at htr0
        let invAff : Euc 2 → Euc 2 := fun v => ra⁻¹ • (v - q₀)
        have hinv_q0 : invAff q₀ = 0 := by simp [invAff]
        have hfd_inv : HasFDerivAt invAff (ra⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) q₀ :=
          ((hasFDerivAt_id (𝕜 := ℝ) q₀).sub_const q₀).const_smul ra⁻¹
        have hbij_inv : Function.Bijective (fderiv ℝ invAff q₀) := by
          rw [hfd_inv.fderiv]
          exact ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) (inv_ne_zero hra0.ne') (by simpa using h),
            fun w => ⟨ra • w, by
              simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
                smul_smul, inv_mul_cancel₀ hra0.ne', one_smul]⟩⟩
        have hsurf_eq_ev : (W_prev a).wCore =ᶠ[𝓝 q₀] (surf ∘ invAff) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hra0)] with v hv
          have hnorm : ‖invAff v‖ ≤ 1 := by
            dsimp only [invAff]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hra0.le)]
            have hd : ‖v - q₀‖ < ra := by simpa [Metric.mem_ball, dist_eq_norm] using hv
            exact ((inv_mul_le_iff₀ hra0).mpr (by linarith))
          change (W_prev a).wCore v = surf (invAff v)
          rw [hsurf_aff (invAff v) (mem_closedBall_zero_iff.mpr hnorm)]
          simp [invAff, smul_smul, mul_inv_cancel₀ hra0.ne']
        exact stage3_transverse_transfer_right hinv_q0 hfd_inv.differentiableAt hbij_inv
          hsurf_sm.contMDiffAt hsurf_eq_ev htr0
  choose r_aff extSurf c_ext r_ext hra0 hre0 hext_sm hext_val hext_img hext_hit hext_match using hpatch
  let extDom : Fin N_ext → Set (Euc 2) := fun j => Metric.closedBall (c_ext j) (r_ext j)
  -- 8. Build closed `K_disj` removing the narrow self-guide open strips + isolated external patch balls:
  let V_F_g : Set (Euc 2) := φ_F '' {q : Euc 2 | |q 0| < 1 + a_g ∧ |q 1| < a_g}
  have hVFg_open : IsOpen V_F_g := φ_F.isOpenMap _
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
     (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
  let V_G_g : Set (Euc 2) := φ_G '' {q : Euc 2 | |q 1| < 1 + a_g ∧ |q 0| < a_g}
  have hVGg_open : IsOpen V_G_g := φ_G.isOpenMap _
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
     (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const))
  let B_open (k : Fin N_B) : Set (Euc 2) :=
    (if k = k_self then V_F_g else ∅) ∪
    ⋃ (j : Fin N_ext), if ∃ v₀, tag j = Sum.inl (k, v₀) then Metric.ball (c_ext j) (r_ext j) else ∅
  have hBopen_isOpen : ∀ k, IsOpen (B_open k) := fun k =>
    IsOpen.union (by split_ifs; exact hVFg_open; exact isOpen_empty)
      (isOpen_iUnion fun j => by split_ifs; exact Metric.isOpen_ball; exact isOpen_empty)
  let B_out (k : Fin N_B) : Set M := B_surf k '' (Metric.closedBall (0 : Euc 2) 1 \ B_open k)
  have hBout_cl : ∀ k, IsClosed (B_out k) := fun k =>
    (((isCompact_closedBall (0 : Euc 2) 1).diff (hBopen_isOpen k)).image (hB_sm k).continuous).isClosed
  let T_open (t : Fin N_T) : Set (Euc 2) :=
    (if t = t_self then V_G_g else ∅) ∪
    ⋃ (j : Fin N_ext), if ∃ u₀, tag j = Sum.inr (Sum.inl (t, u₀)) then Metric.ball (c_ext j) (r_ext j) else ∅
  have hTopen_isOpen : ∀ t, IsOpen (T_open t) := fun t =>
    IsOpen.union (by split_ifs; exact hVGg_open; exact isOpen_empty)
      (isOpen_iUnion fun j => by split_ifs; exact Metric.isOpen_ball; exact isOpen_empty)
  let T_out (t : Fin N_T) : Set M := T_surf t '' (Metric.closedBall (0 : Euc 2) 1 \ T_open t)
  have hTout_cl : ∀ t, IsClosed (T_out t) := fun t =>
    (((isCompact_closedBall (0 : Euc 2) 1).diff (hTopen_isOpen t)).image (hT_sm t).continuous).isClosed
  let W_open (a : Fin N_W) : Set (Euc 2) :=
    ⋃ (j : Fin N_ext), match tag j with
      | Sum.inr (Sum.inr (a', q₀)) => if a' = a then Metric.ball q₀ (r_aff j * r_ext j) else ∅
      | _ => ∅
  have hWopen_isOpen : ∀ a, IsOpen (W_open a) := fun a =>
    isOpen_iUnion fun j => by
      cases tag j with
      | inl _ => exact isOpen_empty
      | inr x => cases x with
        | inl _ => exact isOpen_empty
        | inr aq => dsimp only; split_ifs; exact Metric.isOpen_ball; exact isOpen_empty
  let W_out (a : Fin N_W) : Set M := (W_prev a).wCore '' (parabLens2D \ W_open a)
  have hWout_cl : ∀ a, IsClosed (W_out a) := fun a => by
    obtain ⟨U_a, _, hUa_sub, hWa_sm⟩ := v6_wCore_contMDiffOn_open (W_prev a)
    exact ((isCompact_parabLens2D.diff (hWopen_isOpen a)).image_of_continuousOn
      ((hWa_sm.continuousOn.mono hUa_sub).mono Set.sdiff_subset)).isClosed
  let K_disj : Set M :=
    K_full ∪ (P_bad \ (Φ_col '' parabLensBdry4D)) ∪ (⋃ k, B_out k) ∪ (⋃ t, T_out t) ∪ (⋃ a, W_out a)
  have hKdisj_cl : IsClosed K_disj :=
    (((hK_full.union (hPbad_fin.subset Set.sdiff_subset).isClosed).union
      (isClosed_iUnion_of_finite hBout_cl)).union
      (isClosed_iUnion_of_finite hTout_cl)).union (isClosed_iUnion_of_finite hWout_cl)
  -- Verify `W_raw.wCore p ∉ K_disj` for all `p ∈ parabLens2D`:
  have hW_disj_K : ∀ p ∈ parabLens2D, W_raw.wCore p ∉ K_disj := by
    intro p hp hmem
    by_cases hp_int : p ∈ parabLensInt2D
    · rcases hmem with (((hK | hP) | hB) | hT) | hW
      · exact Set.disjoint_left.mp W_raw.disj_K
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], Metric.self_subset_thickening W_raw.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩ hK
      · exact hAll_off_Pbad p hp_int hP.1
      · obtain ⟨k, v, ⟨hv_cb, hv_no⟩, hEq⟩ := Set.mem_iUnion.mp hB
        have hstag : Sum.inl (k, v) ∈ S_tag :=
          Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, ⟨v, ⟨(p, v), ⟨hp_int, hv_cb, hEq.symm⟩, rfl⟩, rfl⟩⟩))
        let j : Fin N_ext := e_tag.symm ⟨Sum.inl (k, v), hStag_fin.mem_toFinset.mpr hstag⟩
        have htj : tag j = Sum.inl (k, v) := by simp [tag, j]
        have hm := hext_match j; rw [htj] at hm
        exact hv_no (Or.inr (Set.mem_iUnion.mpr ⟨j, by
          rw [if_pos ⟨v, htj⟩, hm.2.1]; exact Metric.mem_ball_self (hre0 j)⟩))
      · obtain ⟨t, u, ⟨hu_cb, hu_no⟩, hEq⟩ := Set.mem_iUnion.mp hT
        have hstag : Sum.inr (Sum.inl (t, u)) ∈ S_tag :=
          Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, ⟨u, ⟨(p, u), ⟨hp_int, hu_cb, hEq.symm⟩, rfl⟩, rfl⟩⟩))
        let j : Fin N_ext := e_tag.symm ⟨Sum.inr (Sum.inl (t, u)), hStag_fin.mem_toFinset.mpr hstag⟩
        have htj : tag j = Sum.inr (Sum.inl (t, u)) := by simp [tag, j]
        have hm := hext_match j; rw [htj] at hm
        exact hu_no (Or.inr (Set.mem_iUnion.mpr ⟨j, by
          rw [if_pos ⟨u, htj⟩, hm.2.1]; exact Metric.mem_ball_self (hre0 j)⟩))
      · obtain ⟨a, q, ⟨hq_l, hq_no⟩, hEq⟩ := Set.mem_iUnion.mp hW
        have hstag : Sum.inr (Sum.inr (a, q)) ∈ S_tag :=
          Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨q, ⟨(p, q), ⟨hp, hq_l, hEq.symm⟩, rfl⟩, rfl⟩⟩)
        let j : Fin N_ext := e_tag.symm ⟨Sum.inr (Sum.inr (a, q)), hStag_fin.mem_toFinset.mpr hstag⟩
        have htj : tag j = Sum.inr (Sum.inr (a, q)) := by simp [tag, j]
        exact hq_no (Set.mem_iUnion.mpr ⟨j, by
          simp only [htj, ↓reduceIte]; exact Metric.mem_ball_self (mul_pos (hra0 j) (hre0 j))⟩)
    · have hpb : p ∈ parabLensBdry2D := by
        refine ⟨hp.1, ?_⟩
        by_contra hnor; push Not at hnor
        have hs1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun heq1 => by
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          exact hnor.1 (by linarith [hp.2.1, hp.2.2])
        exact hp_int ⟨hs1, lt_of_le_of_ne hp.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hp.2.2 hnor.2⟩
      have h4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hpb.1, hpb.2⟩
      have hbd : W_raw.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        change W_raw.Ψ_W _ = _
        rw [W_raw.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_raw.hrtop_pos _ h4),
          topTwistDiffeo_fixes_parabLensBdry4D _ h4]
      rcases hmem with (((hK | hP) | hB) | hT) | hW
      · exact Set.disjoint_left.mp W_raw.disj_K
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], Metric.self_subset_thickening W_raw.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩ hK
      · exact hP.2 ⟨_, h4, hbd.symm⟩
      · obtain ⟨k, v, ⟨hv_cb, hv_no⟩, hEq⟩ := Set.mem_iUnion.mp hB
        obtain ⟨rfl, s, t, _, _, hz_eq, hv_eq⟩ :=
          hCol_iso_B _ (Metric.self_subset_thickening hρ10 _ h4) k v hv_cb (hbd.symm.trans hEq.symm)
        have ht0 : t = 0 := by
          have h3 := congrArg (fun z : Euc4 => z 3) hz_eq
          change (0 : ℝ) = t at h3; exact h3.symm
        have hs1 : |s| ≤ 1 := by
          have hs_eq : p 0 = s := by
            have h1 := congrArg (fun z : Euc4 => z 1) hz_eq
            change p 0 = s at h1; exact h1
          rw [← hs_eq]; exact hp.1
        exact hv_no (Or.inl (by
          rw [ite_eq_left rfl]; exact ⟨WithLp.toLp 2 ![s, t], ⟨by change |s| < 1 + a_g; linarith,
            by change |t| < a_g; rw [ht0, abs_zero]; exact hag0⟩, hv_eq.symm⟩))
      · obtain ⟨t, u, ⟨hu_cb, hu_no⟩, hEq⟩ := Set.mem_iUnion.mp hT
        obtain ⟨rfl, t', s, _, _, hz_eq, hu_eq⟩ :=
          hCol_iso_T _ (Metric.self_subset_thickening hρ10 _ h4) t u hu_cb (hbd.symm.trans hEq.symm)
        have ht0 : t' = 0 := by
          have h0 := congrArg (fun z : Euc4 => z 0) hz_eq
          change (0 : ℝ) = t' at h0; exact h0.symm
        have hs1 : |s| ≤ 1 := by
          have hs_eq : p 0 = s := by
            have h1 := congrArg (fun z : Euc4 => z 1) hz_eq
            change p 0 = s at h1; exact h1
          rw [← hs_eq]; exact hp.1
        exact hu_no (Or.inl (by
          rw [ite_eq_left rfl]; exact ⟨WithLp.toLp 2 ![t', s], ⟨by change |s| < 1 + a_g; linarith,
            by change |t'| < a_g; rw [ht0, abs_zero]; exact hag0⟩, hu_eq.symm⟩))
      · obtain ⟨a, q, ⟨hq_l, _⟩, hEq⟩ := Set.mem_iUnion.mp hW
        exact Set.disjoint_left.mp (hW_col_disj a) ⟨q, hq_l, hEq.trans hbd⟩
          ⟨_, Metric.self_subset_thickening hρ10 _ h4, rfl⟩
  -- 9. Construct `CleanWhitneyState` with `r_top_C := min W_raw.r_top a_g`:
  let r_top_C : ℝ := min W_raw.r_top a_g
  have hrtopC0 : 0 < r_top_C := lt_min W_raw.hrtop_pos hag0
  have hrtopC_le_W : r_top_C ≤ W_raw.r_top := min_le_left _ _
  have hrtopC_le_ag : r_top_C ≤ a_g := min_le_right _ _
  have hrtopC_lt : r_top_C < 1 / 4 := lt_of_le_of_lt hrtopC_le_W (by linarith [W_raw.hrtop_lt, W_raw.hlam_lt])
  let C : CleanWhitneyState W_raw.m W_raw.r_W r_top_C Φ_col K_disj extSurf extDom :=
    { rW_pos := W_raw.hrW_pos
      rtop_pos := hrtopC0
      rtop_le := hrtopC_le_W.trans W_raw.hrtop_le
      rtop_lt := hrtopC_lt
      Ψ_W := W_raw.Ψ_W
      sm := W_raw.contMDiffOn_Ψ
      bij := W_raw.bij_fderiv_Ψ
      eq_top := fun z hz => W_raw.eq_topTwist_near_bdry z (Metric.thickening_mono hrtopC_le_W _ hz)
      img_sub := W_raw.Ψ_W '' Metric.thickening W_raw.r_W parabLens4D
      img_in := subset_rfl
      disj_K := hW_disj_K
      F_disj_int := fun p hp q hq0 hq1 hEq => by
        have hq_rec : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> rfl
        have hmem_AF : Φ_col (parabSheetF q) ∈ A_F := by
          refine ⟨q, ⟨by linarith, by linarith⟩, ?_⟩
          have := hΦ_sheetF (q 0) (q 1) (by linarith) (by linarith)
          rw [hq_rec] at this; exact this.symm
        have hEq' : W_raw.wCore p = Φ_col (parabSheetF q) := hEq
        exact hInt_off_Lkeep p hp (Or.inl (Or.inl (Or.inl (Or.inl (hEq'.symm ▸ hmem_AF)))))
      self_tr := W_raw.core_self_transv
      dp_fin := W_raw.core_finite_dp
      dp_int := W_raw.core_dp_int
      ext_int := fun j p hp y hy hEq => (hext_hit j p hp y hy hEq).1
      ext_dom_int := fun j p hp y hy hEq => by
        rw [(hext_hit j p hp y hy hEq).2.1]
        exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hre0 j))
      ext_tr := fun j p hp y hy hEq => (hext_hit j p hp y hy hEq).2.2 hEq
      ext_fin := fun j => by
        cases htj : tag j with
        | inl kv =>
          rcases kv with ⟨k, v₀⟩
          have hm := hext_match j; rw [htj] at hm
          refine (hHB_fin k).subset fun py hpy => ?_
          have h1 := hext_hit j py.1 hpy.1 py.2 hpy.2.1 hpy.2.2
          have hy_b : py.2 ∈ Metric.closedBall v₀ (r_ext j) := by
            have := hpy.2.1; dsimp only [extDom] at this; rwa [hm.2.1] at this
          exact ⟨h1.1, Metric.ball_subset_closedBall (hm.2.2 hy_b), by rw [← hm.1]; exact hpy.2.2⟩
        | inr tuw =>
          cases tuw with
          | inl tu =>
            rcases tu with ⟨t, u₀⟩
            have hm := hext_match j; rw [htj] at hm
            refine (hHT_fin t).subset fun py hpy => ?_
            have h1 := hext_hit j py.1 hpy.1 py.2 hpy.2.1 hpy.2.2
            have hy_b : py.2 ∈ Metric.closedBall u₀ (r_ext j) := by
              have := hpy.2.1; dsimp only [extDom] at this; rwa [hm.2.1] at this
            exact ⟨h1.1, Metric.ball_subset_closedBall (hm.2.2 hy_b), by rw [← hm.1]; exact hpy.2.2⟩
          | inr aq =>
            rcases aq with ⟨a, q₀⟩
            have hm := hext_match j; rw [htj] at hm
            refine (((hHW_fin a).image Prod.fst).prod (Set.finite_singleton (0 : Euc 2))).subset fun py hpy => ?_
            have h1 := hext_hit j py.1 hpy.1 py.2 hpy.2.1 hpy.2.2
            have hy0 : py.2 = 0 := h1.2.1.trans hm.1
            have hEq' : W_raw.wCore py.1 = (W_prev a).wCore q₀ := by
              have h0 : W_raw.wCore py.1 = extSurf j py.2 := hpy.2.2
              rw [hy0, hm.2.2.2 0 (Metric.mem_closedBall_self zero_le_one)] at h0
              simpa only [smul_zero, add_zero] using h0
            exact ⟨⟨(py.1, q₀), ⟨hpy.1, parabLensInt2D_subset_parabLens2D (by have := htag_dom j; rwa [htj] at this), hEq'⟩, rfl⟩, hy0⟩
      ext_no_dp_on_W := fun j₁ j₂ y₁ hy₁ y₂ hy₂ hne hEq p _ _ => by
        by_cases hj : j₁ = j₂
        · subst hj
          have hyne : y₁ ≠ y₂ := hne.resolve_left (not_not.mpr rfl)
          have hmem_ball := hext_img j₁ ⟨y₁, hy₁, rfl⟩
          have hnotP : extSurf j₁ y₁ ∉ P_bad := fun hP =>
            Set.disjoint_left.mp (hδsep_forbid j₁) hmem_ball (Or.inr hP)
          have hm := hext_match j₁
          dsimp only [extDom] at hy₁ hy₂
          cases htj : tag j₁ with
          | inl kv =>
            rcases kv with ⟨k, v₀⟩; rw [htj] at hm
            rw [hm.1] at hEq hnotP
            rw [hm.2.1] at hy₁ hy₂
            exact hnotP (hPbad_B_dp k y₁ (Metric.ball_subset_closedBall (hm.2.2 hy₁))
              y₂ (Metric.ball_subset_closedBall (hm.2.2 hy₂)) hyne hEq)
          | inr tuw =>
            cases tuw with
            | inl tu =>
              rcases tu with ⟨t, u₀⟩; rw [htj] at hm
              rw [hm.1] at hEq hnotP
              rw [hm.2.1] at hy₁ hy₂
              exact hnotP (hPbad_T_dp t y₁ (Metric.ball_subset_closedBall (hm.2.2 hy₁))
                y₂ (Metric.ball_subset_closedBall (hm.2.2 hy₂)) hyne hEq)
            | inr aq =>
              rcases aq with ⟨a, q₀⟩; rw [htj] at hm
              rw [hm.1] at hy₁ hy₂
              have hy1_1 : y₁ ∈ Metric.closedBall (0 : Euc 2) 1 :=
                Metric.closedBall_subset_closedBall (by linarith [hm.2.1]) hy₁
              have hy2_1 : y₂ ∈ Metric.closedBall (0 : Euc 2) 1 :=
                Metric.closedBall_subset_closedBall (by linarith [hm.2.1]) hy₂
              rw [hm.2.2.2 y₁ hy1_1, hm.2.2.2 y₂ hy2_1] at hEq
              rw [hm.2.2.2 y₁ hy1_1] at hnotP
              have hq1_l : q₀ + r_aff j₁ • y₁ ∈ parabLens2D :=
                parabLensInt2D_subset_parabLens2D (hm.2.2.1 (by
                  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hra0 j₁).le]
                  nlinarith [mem_closedBall_zero_iff.mp hy1_1, hra0 j₁]))
              have hq2_l : q₀ + r_aff j₁ • y₂ ∈ parabLens2D :=
                parabLensInt2D_subset_parabLens2D (hm.2.2.1 (by
                  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hra0 j₁).le]
                  nlinarith [mem_closedBall_zero_iff.mp hy2_1, hra0 j₁]))
              have hqne : q₀ + r_aff j₁ • y₁ ≠ q₀ + r_aff j₁ • y₂ := fun h =>
                hyne (smul_right_injective (Euc 2) (hra0 j₁).ne' (add_left_cancel h))
              exact hnotP (hPbad_W_dp a _ hq1_l _ hq2_l hqne hEq)
        · have hb1 : extSurf j₁ y₁ ∈ Metric.ball (valOfTag (tag j₁)) δ_sep := hext_img j₁ ⟨y₁, hy₁, rfl⟩
          have hb2 : extSurf j₁ y₁ ∈ Metric.ball (valOfTag (tag j₂)) δ_sep := hEq ▸ hext_img j₂ ⟨y₂, hy₂, rfl⟩
          have h1 : dist (extSurf j₁ y₁) (valOfTag (tag j₁)) < δ_sep := Metric.mem_ball.mp hb1
          have h2 : dist (extSurf j₁ y₁) (valOfTag (tag j₂)) < δ_sep := Metric.mem_ball.mp hb2
          have htri := dist_triangle (valOfTag (tag j₁)) (extSurf j₁ y₁) (valOfTag (tag j₂))
          rw [dist_comm (valOfTag (tag j₁)) (extSurf j₁ y₁)] at htri
          linarith [hδsep_pair j₁ j₂ hj] }
  -- 10. Package everything + prove exact post-cleaning patch recovery!
  refine ⟨r_top_C, K_disj, L_keep, N_ext, tag, extSurf, extDom, r_aff, C, hrtopC_le_W, hKdisj_cl,
    fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))),
    fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))),
    hLkeep_cl, ?_, hInt_off_Lkeep, hBdry_sub_Lkeep,
    fun c_i x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c_i, hx⟩))),
    fun s hs => Or.inl (Or.inr ⟨WithLp.toLp 2 ![s, 0], ⟨by change |s| ≤ 1 + δ_strip; exact hs, rfl⟩,
      (hΦ_sheetF s 0 hs (by simp [hδ0.le])).symm⟩),
    fun s hs => Or.inr ⟨WithLp.toLp 2 ![0, s], ⟨by change |s| ≤ 1 + δ_strip; exact hs, rfl⟩,
      (hΦ_sheetG 0 s hs (by simp [hδ0.le])).symm⟩,
    hext_sm, fun j => isCompact_closedBall (c_ext j) (r_ext j), rfl, rfl, ?_⟩
  · intro p hp
    have hpair : ∃ q ∈ parabLens2D, p ≠ q ∧ W_raw.wCore p = W_raw.wCore q := by
      rcases hp.2 with ⟨q, hq, _, _, hne, _, _, hEq, _⟩ | ⟨q, hq, hne, hEq, _⟩
      · exact ⟨q, hq, hne, hEq⟩
      · exact ⟨q, hq, hne, hEq⟩
    obtain ⟨q, hq, hne, hEq⟩ := hpair
    exact hInt_off_Lkeep p (W_raw.core_dp_int p hp.1 q hq hne hEq).1
  · intro y hyK hyL
    refine ⟨?_, ?_, ?_⟩
    · intro k v hv hEq
      have hv_open : v ∈ B_open k := by
        by_contra hno
        exact hyK (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨v, ⟨hv, hno⟩, hEq.symm⟩⟩))))
      rcases hv_open with hself | hjU
      · by_cases hks : k = k_self
        · rw [if_pos hks] at hself; subst hks
          rcases hself with ⟨q, ⟨hq0, hq1⟩, rfl⟩
          exact absurd (Or.inl (Or.inl (Or.inl (Or.inl ⟨q, ⟨hq0.le, hq1.le⟩, hEq.symm⟩)))) hyL
        · rw [if_neg hks] at hself; exact hself.elim
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hjU
        by_cases hcond : ∃ v₀, tag j = Sum.inl (k, v₀)
        · rw [if_pos hcond] at hj
          rcases hcond with ⟨v₀, htj⟩
          have hm := hext_match j; rw [htj] at hm
          exact ⟨j, ⟨v₀, htj⟩, Metric.ball_subset_closedBall hj, hm.1⟩
        · rw [if_neg hcond] at hj; exact hj.elim
    · intro t u hu hEq
      have hu_open : u ∈ T_open t := by
        by_contra hno
        exact hyK (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, ⟨u, ⟨hu, hno⟩, hEq.symm⟩⟩)))
      rcases hu_open with hself | hjU
      · by_cases hts : t = t_self
        · rw [if_pos hts] at hself; subst hts
          rcases hself with ⟨q, ⟨hq1, hq0⟩, rfl⟩
          exact absurd (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, ⟨hq1.le, hq0.le⟩, hEq.symm⟩)))) hyL
        · rw [if_neg hts] at hself; exact hself.elim
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hjU
        by_cases hcond : ∃ u₀, tag j = Sum.inr (Sum.inl (t, u₀))
        · rw [if_pos hcond] at hj
          rcases hcond with ⟨u₀, htj⟩
          have hm := hext_match j; rw [htj] at hm
          exact ⟨j, ⟨u₀, htj⟩, Metric.ball_subset_closedBall hj, hm.1⟩
        · rw [if_neg hcond] at hj; exact hj.elim
    · intro a q hq hEq
      have hq_open : q ∈ W_open a := by
        by_contra hno
        exact hyK (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨q, ⟨hq, hno⟩, hEq.symm⟩⟩))
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq_open
      cases htj : tag j with
      | inl _ => rw [htj] at hj; exact hj.elim
      | inr x => cases x with
        | inl _ => rw [htj] at hj; exact hj.elim
        | inr aq =>
          rcases aq with ⟨a', q₀⟩; rw [htj] at hj; dsimp only at hj
          by_cases ha : a' = a
          · rw [ite_eq_left ha] at hj; subst ha
            have hm := hext_match j; rw [htj] at hm
            let u : Euc 2 := (r_aff j)⁻¹ • (q - q₀)
            have hu_lt : ‖u‖ < r_ext j := by
              dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hra0 j).le)]
              have hd : ‖q - q₀‖ < r_aff j * r_ext j := by simpa [Metric.mem_ball, dist_eq_norm] using hj
              exact (inv_mul_lt_iff₀ (hra0 j)).mpr hd
            have hu_dom : u ∈ extDom j := by
              dsimp only [extDom]; rw [hm.1, Metric.mem_closedBall, dist_zero_right]; exact hu_lt.le
            have hq_eq : q = q₀ + r_aff j • u := by
              dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hra0 j).ne', one_smul, add_sub_cancel]
            have hq_int : q ∈ parabLensInt2D := hm.2.2.1 (by
              rw [Metric.mem_closedBall, dist_eq_norm, hq_eq, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (hra0 j).le]
              nlinarith [hu_lt, hm.2.1, hra0 j])
            have hev : extSurf j =ᶠ[𝓝 u] fun v => (W_prev a').wCore (q₀ + r_aff j • v) := by
              have hu_b1 : u ∈ Metric.ball (0 : Euc 2) 1 := by
                rw [Metric.mem_ball, dist_zero_right]; linarith [hm.2.1]
              filter_upwards [Metric.isOpen_ball.mem_nhds hu_b1] with v hv
              exact hm.2.2.2 v (Metric.ball_subset_closedBall hv)
            exact ⟨j, q₀, u, hu_dom, htj, hq_int, hra0 j, hq_eq, hev⟩
          · rw [ite_eq_right ha] at hj; exact hj.elim

end RawToCleanState

#print axioms v6attack_collar_sheet_isolation_4d
#print axioms v6attack_build_clean_state_of_raw_4d

end Poincare4DModern.Core
