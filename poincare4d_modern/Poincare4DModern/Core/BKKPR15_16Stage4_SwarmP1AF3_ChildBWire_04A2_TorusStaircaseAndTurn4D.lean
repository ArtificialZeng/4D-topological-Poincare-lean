import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A0_Torus3DHelpers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02B_LogCollarStraighten4D

/-!
# ChildB Wire — Module 04A2: Vertical-First 4-Leg Stage-1 Torus Staircase & Quarter-Turn
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A2_TorusStaircaseAndTurn4D`)

Builds the vertical-first 4-leg staircase + final 90° `+α → +r` quarter-turn
`childBWire_torus_staircase_and_turn4D : Cdx25B2RegularAnnulus Euc4` using the compiled
`s31c_smooth_staircase_2d` (4 strictly positive legs) and `s31c_quarter_turn_2d`:
- Leg 1 (`-r` at `(τ, φ)`): `r_flat → 1 + 3*μ/16` (inside `cdxUltra25_radialDescentBand` above `1 + μ/4`
  and `cdx25B2_torusBox4D (τ_m/2) (1/2) (1/8) (1 + μ/8) (1 + μ/4)` below `1 + μ/4`).
- Leg 2 (`+α` at `r = 1 + 3*μ/16`, `ψ : φ → 0`): `τ → 3/8` (inside `cdx25B2_horizReserve`).
- Leg 3 (`-r` at `(3/8, 0)`): `1 + 3*μ/16 → 1 + e_seam` (inside `cdx25B2_farReserve`).
- Leg 4 (`+α` at `r = 1 + e_seam`, `ψ = 0`): `3/8 → α_seam + (3/4) * L_push`.
- Quarter-turn (`+α → +r`): lands at `(α_exit, 0, r_end)` with `α_exit ∈ [α_seam + 3/4*L_push, α_seam + 5/4*L_push]`
  and `r_end ∈ [1 + 3/2*e_seam, 1 + 2*e_seam]`, matching `Cdx25B_90.cdx25B_linear_seam_budget` verbatim.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StaircaseAndTurn

/-- **Vertical-First 4-Leg Torus Staircase & Quarter-Turn (`childBWire_torus_staircase_and_turn4D`)**:
Connects the seam-side vertical collar `(α_exit + sgnVal * δ_w * w 1, δ_w * w 0, r_end • u)`
at `‖u‖ = 1` to the flat top slice `(τ - sgnVal * δ_w * w 1, φ + δ_w * w 0, r_flat • u)` at `‖u‖ = 3/2`,
staying inside the exact 4 corridor boxes (`radialDescentBand`, `horizReserve`, `farReserve`,
and the low-radius far/seam box `α ≥ 2, r ≤ r_end`). -/
theorem childBWire_torus_staircase_and_turn4D
    {τ φ μ τ_m r_flat δ_desc e_seam L_push δ_w_max : ℝ} (sgn : Bool)
    (hμ0 : 0 < μ) (hμ16 : μ ≤ 1 / 16)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 16)
    (hφ_hi : |φ| ≤ 1 / 16)
    (hrflat_lo : 1 + μ / 2 < r_flat) (hrflat_hi : r_flat ≤ 1 + 1 / 32)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hLp0 : 0 < L_push) (hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 8)
    (hLp_eps : L_push ≤ e_seam / 2)
    (hδwmax0 : 0 < δ_w_max) :
    ∃ (α_exit r_end δ_w : ℝ) (A : Cdx25B2RegularAnnulus Euc4),
      s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit ∧
      α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push ∧
      1 + (3 / 2 : ℝ) * e_seam ≤ r_end ∧
      r_end ≤ 1 + 2 * e_seam ∧
      0 < δ_w ∧ δ_w ≤ δ_w_max ∧ δ_w < δ_desc ∧ δ_w ≤ e_seam / 8 ∧ δ_w ≤ L_push / 8 ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![α_exit + childBWireSgnVal sgn * δ_w * q.1.2.1 1,
                             δ_w * q.1.2.1 0],
             r_end • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1,
                             φ + δ_w * q.1.2.1 0],
             r_flat • q.1.1.1))) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus, ‖torusThickInvV z‖ < r_flat) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) r_flat ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hseam_ang := s31cMerTubeSeamAngle_bounds
  have hαseam_lo : (9 / 4 : ℝ) < s31cMerTubeSeamAlpha := by
    unfold s31cMerTubeSeamAlpha; linarith
  have hαseam_hi : s31cMerTubeSeamAlpha < Real.pi := by
    unfold s31cMerTubeSeamAlpha; linarith
  let α_ch : ℝ := 3 / 8
  let r_br : ℝ := 1 + 3 * μ / 16
  let α_q0 : ℝ := s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push
  let r_q0 : ℝ := 1 + e_seam
  let L : Fin 4 → ℝ := ![r_flat - r_br, α_ch - τ, r_br - r_q0, α_q0 - α_ch]
  have hL0_pos : 0 < L 0 := by dsimp only [L, r_br]; simp; linarith
  have hL1_pos : 0 < L 1 := by dsimp only [L, α_ch]; simp; linarith [(abs_le.mp hτ_hi).2]
  have hL2_pos : 0 < L 2 := by dsimp only [L, r_br, r_q0]; simp; linarith
  have hL3_pos : 0 < L 3 := by dsimp only [L, α_ch, α_q0]; simp; linarith
  let L_min : ℝ := min (min (L 0) (L 1)) (min (L 2) (L 3))
  have hLmin_pos : 0 < L_min := lt_min (lt_min hL0_pos hL1_pos) (lt_min hL2_pos hL3_pos)
  let ρ : ℝ := min (L_min / 8) (min (min (δ_desc / 4) (μ / 64)) (min (e_seam / 4) (L_push / 4)))
  have hρ_pos : 0 < ρ :=
    lt_min (by positivity) (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hρ_L : ∀ k : Fin 4, 4 * ρ ≤ L k := fun k => by
    have h1 : ρ ≤ L_min / 8 := min_le_left _ _
    have h2 : L_min ≤ L k := by
      fin_cases k
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hρ_L8 : ∀ k : Fin 4, 8 * ρ ≤ L k := fun k => by
    have h1 : ρ ≤ L_min / 8 := min_le_left _ _
    have h2 : L_min ≤ L k := by
      fin_cases k
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hρ_δdesc : ρ ≤ δ_desc / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_μ : ρ ≤ μ / 64 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_e : ρ ≤ e_seam / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_Lp : ρ ≤ L_push / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- 1. Build 4-leg smooth staircase from `s31c_smooth_staircase_2d`:
  have hSt := s31c_smooth_staircase_2d (n := 4) (by norm_num) hρ_pos L hρ_L τ r_flat
  obtain ⟨α_s, r_s, χ, hαs_cd, hrs_cd, hχ_cd, hχ_01, hαs_d, hrs_d, hαr_sub,
    hSt_first, hSt_last, hSt_legs⟩ := hSt
  set T : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, if h : i < 4 then L ⟨i, h⟩ else 0
  set A_v : ℕ → ℝ := fun k => τ + ∑ i ∈ Finset.range k, if h : i < 4 then (if i % 2 = 1 then L ⟨i, h⟩ else 0) else 0
  set R_v : ℕ → ℝ := fun k => r_flat - ∑ i ∈ Finset.range k, if h : i < 4 then (if i % 2 = 0 then L ⟨i, h⟩ else 0) else 0
  have hT0 : T 0 = 0 := by simp [T]
  have hT1 : T 1 = L 0 := by simp [T, Finset.sum_range_succ]
  have hT2 : T 2 = L 0 + L 1 := by simp [T, Finset.sum_range_succ]
  have hT3 : T 3 = L 0 + L 1 + L 2 := by simp [T, Finset.sum_range_succ]
  have hT4 : T 4 = L 0 + L 1 + L 2 + L 3 := by simp [T, Finset.sum_range_succ]
  have hAv0 : A_v 0 = τ := by simp [A_v]
  have hAv1 : A_v 1 = τ := by simp [A_v]
  have hAv2 : A_v 2 = α_ch := by simp [A_v, Finset.sum_range_succ, L]
  have hAv3 : A_v 3 = α_ch := by simp [A_v, Finset.sum_range_succ, L]
  have hAv4 : A_v 4 = α_q0 := by simp [A_v, Finset.sum_range_succ, L]
  have hRv0 : R_v 0 = r_flat := by simp [R_v]
  have hRv1 : R_v 1 = r_br := by simp [R_v, L]
  have hRv2 : R_v 2 = r_br := by simp [R_v, Finset.sum_range_succ, L]
  have hRv3 : R_v 3 = r_q0 := by simp [R_v, Finset.sum_range_succ, L]
  have hRv4 : R_v 4 = r_q0 := by simp [R_v, Finset.sum_range_succ, L]
  have hSt_last' : ∀ t, T 3 + ρ ≤ t → α_s t = α_q0 + (t - T 4) ∧ r_s t = r_q0 := fun t ht => by
    have h := hSt_last t ht
    simp only [show (4 - 1) % 2 = 1 by norm_num, ↓reduceIte, show 4 - 1 = 3 by norm_num] at h
    rw [hAv3, hRv4] at h
    refine ⟨?_, h.2⟩
    rw [h.1, hT4, hT3]
    have : L 3 = α_q0 - α_ch := rfl
    linarith
  have hαs_mono : Monotone α_s :=
    monotone_of_deriv_nonneg (hαs_cd.differentiable (by simp)) fun t => by rw [(hαs_d t).deriv]; exact (hχ_01 t).1
  have hrs_anti : Antitone r_s :=
    antitone_of_deriv_nonpos (hrs_cd.differentiable (by simp)) fun t => by
      rw [(hrs_d t).deriv]; linarith [(hχ_01 t).2]
  -- 2. Build final 90° `+α → +r` quarter-turn from `s31c_quarter_turn_2d`:
  let L_q : ℝ := min (L_push / 2) (e_seam / 2)
  have hLq_pos : 0 < L_q := lt_min (by positivity) (by positivity)
  have hLq_Lp : L_q ≤ L_push / 2 := min_le_left _ _
  have hLq_e : L_q ≤ e_seam / 2 := min_le_right _ _
  have hQt := s31c_quarter_turn_2d α_q0 r_q0 (T 4) hLq_pos
  obtain ⟨M_q, hMq_pos, hθq_cd, hαq_cd, hrq_cd, hθqd_bd, hθq_bd, hαq_d, hrq_d,
    hQt_le, hQt_ge, hαq_end, hrq_end, hFq_props⟩ := hQt
  set θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - T 4) / L_q)
  set α_q : ℝ → ℝ := fun t => α_q0 + ∫ s in T 4..t, Real.cos (θ_q s)
  set r_q : ℝ → ℝ := fun t => r_q0 + ∫ s in T 4..t, Real.sin (θ_q s)
  let α_exit : ℝ := α_q (T 4 + L_q)
  let r_end : ℝ := r_q (T 4 + L_q) + e_seam / 2
  let t_end : ℝ := T 4 + L_q + e_seam / 2
  have htend_pos : 0 < t_end := by dsimp only [t_end]; linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hL3_pos]
  have hαexit_lo : s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit := hαq_end.1
  have hαexit_hi : α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push := by
    dsimp only [α_exit, α_q0] at hαq_end ⊢; linarith [hαq_end.2, hLq_Lp]
  have hrend_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end := by
    dsimp only [r_end, r_q0] at hrq_end ⊢; linarith [hrq_end.1]
  have hrend_hi : r_end ≤ 1 + 2 * e_seam := by
    dsimp only [r_end, r_q0] at hrq_end ⊢; linarith [hrq_end.2, hLq_e]
  -- 3. Smooth transition derivative bound and uniform tube width `δ_w`:
  obtain ⟨M_st0, hMst0_pos, hMst0_bd⟩ := SwarmV5Close.v5c_deriv_smoothTransition_bound
  let M_st : ℝ := max 1 M_st0
  have hMst1 : 1 ≤ M_st := le_max_left _ _
  have hMst_pos : 0 < M_st := by linarith
  have hMst_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st := fun t => (hMst0_bd t).trans (le_max_right _ _)
  let δ_w : ℝ := min δ_w_max (min (ρ / (8 * M_st)) (min (1 / (4 * M_q))
    (min (δ_desc / 4) (min (μ / 64) (min (e_seam / 8) (L_push / 8))))))
  have hδw_pos : 0 < δ_w :=
    lt_min hδwmax0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hδw_max : δ_w ≤ δ_w_max := min_le_left _ _
  have hδw_ρM : δ_w ≤ ρ / (8 * M_st) := (min_le_right _ _).trans (min_le_left _ _)
  have hδw_Mq : δ_w ≤ 1 / (4 * M_q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδw_δdesc : δ_w ≤ δ_desc / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδw_μ : δ_w ≤ μ / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδw_e : δ_w ≤ e_seam / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδw_Lp : δ_w ≤ L_push / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hδw_ρ : δ_w ≤ ρ / 8 := hδw_ρM.trans (div_le_div_of_nonneg_left hρ_pos.le (by norm_num) (by linarith))
  have hFq := hFq_props hδw_pos hδw_Mq
  -- 4. Define the two normal-frame transition bumps `μ_top`, `μ_bot` and `ψ_c`:
  let μ_top : ℝ → ℝ := fun t => Real.smoothTransition ((t - ρ) / ρ)
  let μ_bot : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - (T 4 - 2 * ρ)) / ρ)
  let ψ_c : ℝ → ℝ := fun t => φ * (1 - Real.smoothTransition ((t - (T 1 + ρ)) / (L 1 - 2 * ρ)))
  have hL1_sub : 0 < L 1 - 2 * ρ := by linarith [hρ_L 1, hρ_pos]
  have hμtop_cd : ContDiff ℝ ∞ μ_top :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ρ)
  have hμbot_cd : ContDiff ℝ ∞ μ_bot :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ρ))
  have hψc_cd : ContDiff ℝ ∞ ψ_c :=
    contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (L 1 - 2 * ρ))))
  have hμtop_01 : ∀ t, 0 ≤ μ_top t ∧ μ_top t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hμbot_01 : ∀ t, 0 ≤ μ_bot t ∧ μ_bot t ≤ 1 := fun t =>
    ⟨by linarith [Real.smoothTransition.le_one ((t - (T 4 - 2 * ρ)) / ρ)],
     by linarith [Real.smoothTransition.nonneg ((t - (T 4 - 2 * ρ)) / ρ)]⟩
  have hμtop_0 : ∀ t, t ≤ ρ → μ_top t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ_pos.le)
  have hμtop_1 : ∀ t, 2 * ρ ≤ t → μ_top t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hρ_pos).mpr (by linarith))
  have hμbot_1 : ∀ t, t ≤ T 4 - 2 * ρ → μ_bot t = 1 := fun t ht => by
    dsimp only [μ_bot]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ_pos.le), sub_zero]
  have hμbot_0 : ∀ t, T 4 - ρ ≤ t → μ_bot t = 0 := fun t ht => by
    dsimp only [μ_bot]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hρ_pos).mpr (by linarith)), sub_self]
  have hψc_lo : ∀ t, t ≤ T 1 + ρ → ψ_c t = φ := fun t ht => by
    dsimp only [ψ_c]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL1_sub.le), sub_zero, mul_one]
  have hψc_hi : ∀ t, T 2 - ρ ≤ t → ψ_c t = 0 := fun t ht => by
    dsimp only [ψ_c]
    have h2 : T 2 - T 1 = L 1 := by rw [hT2, hT1]; ring
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hL1_sub).mpr (by linarith)), sub_self, mul_zero]
  have hψc_abs : ∀ t, |ψ_c t| ≤ |φ| := fun t => by
    dsimp only [ψ_c]
    have h01 : 0 ≤ Real.smoothTransition ((t - (T 1 + ρ)) / (L 1 - 2 * ρ)) ∧
        Real.smoothTransition ((t - (T 1 + ρ)) / (L 1 - 2 * ρ)) ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h01.2)]
    exact mul_le_of_le_one_right (abs_nonneg φ) (by linarith only [h01.1])
  have hμtop_deriv : ∀ t, |deriv μ_top t| ≤ M_st / ρ := fun t => by
    have hd : HasDerivAt μ_top (deriv Real.smoothTransition ((t - ρ) / ρ) * (1 / ρ)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x - ρ) / ρ) (1 / ρ) t :=
        ((hasDerivAt_id t).sub_const ρ).div_const ρ
      have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((t - ρ) / ρ)) ((t - ρ) / ρ) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      exact hst.comp t h1
    rw [hd.deriv, abs_mul, abs_of_pos (by positivity : 0 < 1 / ρ)]
    calc |deriv Real.smoothTransition ((t - ρ) / ρ)| * (1 / ρ)
        ≤ M_st * (1 / ρ) := mul_le_mul_of_nonneg_right (hMst_bd _) (by positivity)
      _ = M_st / ρ := by ring
  have hμbot_deriv : ∀ t, |deriv μ_bot t| ≤ M_st / ρ := fun t => by
    have hd : HasDerivAt μ_bot (-(deriv Real.smoothTransition ((t - (T 4 - 2 * ρ)) / ρ) * (1 / ρ))) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x - (T 4 - 2 * ρ)) / ρ) (1 / ρ) t :=
        ((hasDerivAt_id t).sub_const _).div_const ρ
      have hst : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((t - (T 4 - 2 * ρ)) / ρ)) ((t - (T 4 - 2 * ρ)) / ρ) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      exact (hst.comp t h1).const_sub 1
    rw [hd.deriv, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / ρ)]
    calc |deriv Real.smoothTransition ((t - (T 4 - 2 * ρ)) / ρ)| * (1 / ρ)
        ≤ M_st * (1 / ρ) := mul_le_mul_of_nonneg_right (hMst_bd _) (by positivity)
      _ = M_st / ρ := by ring
  -- 5. Assemble the unified 2D `(α, r)` map `F_2(t, u)` across `[0, t_end]`:
  let A_2 : ℝ → ℝ → ℝ := fun t u =>
    if t ≤ T 4 then α_s t + δ_w * μ_bot t * u else α_q t - δ_w * u * Real.sin (θ_q t)
  let R_2 : ℝ → ℝ → ℝ := fun t u =>
    if t ≤ T 4 then r_s t + δ_w * μ_top t * u else r_q t + δ_w * u * Real.cos (θ_q t)
  have hA2_le : ∀ t u, t ≤ T 4 → A_2 t u = α_s t + δ_w * μ_bot t * u := fun t u ht => by
    dsimp only [A_2]; split_ifs; rfl
  have hR2_le : ∀ t u, t ≤ T 4 → R_2 t u = r_s t + δ_w * μ_top t * u := fun t u ht => by
    dsimp only [R_2]; split_ifs; rfl
  have hA2_ge : ∀ t u, T 4 - ρ ≤ t → A_2 t u = α_q t - δ_w * u * Real.sin (θ_q t) := fun t u ht => by
    dsimp only [A_2]
    split_ifs with hle
    · have h1 := hSt_last' t (by linarith [hT4, hT3, hρ_L 3])
      have h2 := hQt_le t hle
      rw [h1.1, hμbot_0 t ht, h2.1, h2.2.1, Real.sin_zero]; ring
    · rfl
  have hR2_ge : ∀ t u, T 4 - ρ ≤ t → R_2 t u = r_q t + δ_w * u * Real.cos (θ_q t) := fun t u ht => by
    dsimp only [R_2]
    split_ifs with hle
    · have h1 := hSt_last' t (by linarith [hT4, hT3, hρ_L 3])
      have h2 := hQt_le t hle
      rw [h1.2, hμtop_1 t (by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3]),
        h2.1, h2.2.2, Real.cos_zero]; ring
    · rfl
  -- 6. Reparameterize `t(r_u) = t_end * (3 - 2 * r_u)` and `u(w₁) = -sgnVal * w₁` into `G : Euc 3 → Euc 3`:
  let t_of : ℝ → ℝ := fun r_u => t_end * (3 - 2 * r_u)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![A_2 (t_of (p 0)) (-(childBWireSgnVal sgn) * p 2),
                    ψ_c (t_of (p 0)) + δ_w * p 1,
                    R_2 (t_of (p 0)) (-(childBWireSgnVal sgn) * p 2)]
  let ε_t : ℝ := min (1 / 16) (ρ / (4 * t_end))
  have hεt_pos : 0 < ε_t := lt_min (by norm_num) (by positivity)
  have hεt_ρ : 2 * t_end * ε_t ≤ ρ / 2 := by
    have h1 : ε_t ≤ ρ / (4 * t_end) := min_le_right _ _
    have h2 := (le_div_iff₀ (show 0 < 4 * t_end by positivity)).mp h1
    linarith
  let U_3 : Set (Euc 3) :=
    {p : Euc 3 | 1 - ε_t < p 0 ∧ p 0 < 3 / 2 + ε_t ∧ |p 1| < 3 / 2 ∧ |p 2| < 3 / 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
       (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hp
    have h1 : |p 1| ≤ 1 := by nlinarith only [sq_abs (p 1), sq_nonneg (p 2), hp.2.2]
    have h2 : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hp.2.2]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith, by linarith⟩
  have htof_cd : ContDiff ℝ ∞ t_of := contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))
  -- Smoothness of `A_2` and `R_2` on `ℝ × ℝ`:
  have hA2_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => A_2 q.1 q.2) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hlt : q.1 < T 4
    · have hev : (fun x : ℝ × ℝ => A_2 x.1 x.2) =ᶠ[𝓝 q] fun x => α_s x.1 + δ_w * μ_bot x.1 * x.2 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)
          fun x hx => hA2_le x.1 x.2 (le_of_lt hx)
      exact ((hαs_cd.comp contDiff_fst).add
        (((contDiff_const.mul (hμbot_cd.comp contDiff_fst)).mul contDiff_snd))).contDiffAt.congr_of_eventuallyEq hev
    · have hgt : T 4 - ρ < q.1 := by linarith
      have hev : (fun x : ℝ × ℝ => A_2 x.1 x.2) =ᶠ[𝓝 q] fun x => α_q x.1 - δ_w * x.2 * Real.sin (θ_q x.1) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hgt)
          fun x hx => hA2_ge x.1 x.2 (le_of_lt hx)
      exact ((hαq_cd.comp contDiff_fst).sub
        ((contDiff_const.mul contDiff_snd).mul (Real.contDiff_sin.comp (hθq_cd.comp contDiff_fst)))).contDiffAt.congr_of_eventuallyEq hev
  have hR2_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => R_2 q.1 q.2) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hlt : q.1 < T 4
    · have hev : (fun x : ℝ × ℝ => R_2 x.1 x.2) =ᶠ[𝓝 q] fun x => r_s x.1 + δ_w * μ_top x.1 * x.2 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)
          fun x hx => hR2_le x.1 x.2 (le_of_lt hx)
      exact ((hrs_cd.comp contDiff_fst).add
        (((contDiff_const.mul (hμtop_cd.comp contDiff_fst)).mul contDiff_snd))).contDiffAt.congr_of_eventuallyEq hev
    · have hgt : T 4 - ρ < q.1 := by linarith
      have hev : (fun x : ℝ × ℝ => R_2 x.1 x.2) =ᶠ[𝓝 q] fun x => r_q x.1 + δ_w * x.2 * Real.cos (θ_q x.1) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hgt)
          fun x hx => hR2_ge x.1 x.2 (le_of_lt hx)
      exact ((hrq_cd.comp contDiff_fst).add
        ((contDiff_const.mul contDiff_snd).mul (Real.contDiff_cos.comp (hθq_cd.comp contDiff_fst)))).contDiffAt.congr_of_eventuallyEq hev
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hpair : ContDiff ℝ ∞ (fun p : Euc 3 => (t_of (p 0), -(childBWireSgnVal sgn) * p 2)) :=
      (htof_cd.comp hp0).prodMk (contDiff_const.mul hp2)
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact hA2_cd.comp hpair
    · exact (hψc_cd.comp (htof_cd.comp hp0)).add (contDiff_const.mul hp1)
    · exact hR2_cd.comp hpair
  -- 7. Jacobian bijectivity on `U_3`:
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hp => by
    set t := t_of (p 0)
    set u := -(childBWireSgnVal sgn) * p 2
    have hu_abs : |u| < 3 / 2 := by
      dsimp only [u]; rw [abs_mul, abs_neg, childBWireSgnVal_abs, one_mul]; exact hp.2.2.2
    have htd : HasFDerivAt (fun x : Euc 3 => t_of (x 0))
        ((-(2 * t_end)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
      have h := (((childBWire_proj3_hasFDerivAt 0 p).const_mul 2).const_sub 3).const_mul t_end
      refine h.congr_fderiv ?_; ext v; simp [smul_apply]; ring
    have hud : HasFDerivAt (fun x : Euc 3 => -(childBWireSgnVal sgn) * x 2)
        ((-(childBWireSgnVal sgn)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      (childBWire_proj3_hasFDerivAt 2 p).const_mul (-(childBWireSgnVal sgn))
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        ((-(2 * t_end) * deriv ψ_c t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         δ_w • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have hψd := ((hψc_cd.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt p htd
      have h := hψd.add ((childBWire_proj3_hasFDerivAt 1 p).const_mul δ_w)
      refine h.congr_fderiv ?_; ext v; simp [smul_apply, add_apply]; ring
    have hδM_lt : δ_w * (M_st / ρ) ≤ 1 / 8 := by
      have := (le_div_iff₀ (show 0 < 8 * M_st by positivity)).mp hδw_ρM
      rw [mul_div_assoc', div_le_iff₀ hρ_pos]; linarith
    by_cases ht_lt : t < T 4
    · have h0eq : (fun x : Euc 3 => (G x) 0) =ᶠ[𝓝 p] fun x => α_s (t_of (x 0)) + δ_w * μ_bot (t_of (x 0)) * (-(childBWireSgnVal sgn) * x 2) :=
        Filter.eventually_of_mem ((isOpen_lt (htof_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous) continuous_const).mem_nhds ht_lt)
          fun x hx => hA2_le _ _ (le_of_lt hx)
      have h2eq : (fun x : Euc 3 => (G x) 2) =ᶠ[𝓝 p] fun x => r_s (t_of (x 0)) + δ_w * μ_top (t_of (x 0)) * (-(childBWireSgnVal sgn) * x 2) :=
        Filter.eventually_of_mem ((isOpen_lt (htof_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous) continuous_const).mem_nhds ht_lt)
          fun x hx => hR2_le _ _ (le_of_lt hx)
      have hαd := (hαs_d t).comp_hasFDerivAt p htd
      have hrd := (hrs_d t).comp_hasFDerivAt p htd
      have hμbd := ((hμbot_cd.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt p htd
      have hμtd := ((hμtop_cd.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt p htd
      set A_t : ℝ := χ t + δ_w * deriv μ_bot t * u
      set A_u : ℝ := δ_w * μ_bot t
      set R_t : ℝ := -(1 - χ t) + δ_w * deriv μ_top t * u
      set R_u : ℝ := δ_w * μ_top t
      have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
          (((-(2 * t_end)) * A_t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
           ((-(childBWireSgnVal sgn)) * A_u) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
        have h0_aux : HasFDerivAt (fun x : Euc 3 => α_s (t_of (x 0)) + δ_w * μ_bot (t_of (x 0)) * (-(childBWireSgnVal sgn) * x 2)) _ p :=
          hαd.add ((hμbd.const_mul δ_w).mul hud)
        have h := h0_aux.congr_of_eventuallyEq h0eq
        refine h.congr_fderiv ?_
        ext v; simp [smul_apply, add_apply, A_t, A_u, u]; ring
      have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
          (((-(2 * t_end)) * R_t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
           ((-(childBWireSgnVal sgn)) * R_u) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
        have h2_aux : HasFDerivAt (fun x : Euc 3 => r_s (t_of (x 0)) + δ_w * μ_top (t_of (x 0)) * (-(childBWireSgnVal sgn) * x 2)) _ p :=
          hrd.add ((hμtd.const_mul δ_w).mul hud)
        have h := h2_aux.congr_of_eventuallyEq h2eq
        refine h.congr_fderiv ?_
        ext v; simp [smul_apply, add_apply, R_t, R_u, u]; ring
      have hdet_inner : 0 < A_t * R_u - A_u * R_t := by
        by_cases ht1 : t < 2 * ρ
        · have hχ0 : χ t = 0 := by
            have hev : α_s =ᶠ[𝓝 t] fun _ => τ :=
              Filter.eventually_of_mem (Iio_mem_nhds (show t < T 1 - ρ by linarith [hT1, hρ_L 0]))
                fun s hs => (hSt_first s (le_of_lt hs)).1
            have := (hαs_d t).unique ((hasDerivAt_const t τ).congr_of_eventuallyEq hev)
            exact this
          have hmb1 : μ_bot t = 1 := hμbot_1 t (by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3])
          have hmbd0 : deriv μ_bot t = 0 := by
            have hev : μ_bot =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds (show t < T 4 - 2 * ρ by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3]))
                fun s hs => hμbot_1 s (le_of_lt hs)
            rw [hev.deriv_eq, deriv_const]
          have hprod : |δ_w * deriv μ_top t * u| ≤ 3 / 16 := by
            rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
            have h1 := hμtop_deriv t
            have h2 : δ_w * |deriv μ_top t| ≤ 1 / 8 :=
              (mul_le_mul_of_nonneg_left h1 hδw_pos.le).trans hδM_lt
            nlinarith only [h2, hu_abs, abs_nonneg u, hδw_pos, abs_nonneg (deriv μ_top t)]
          dsimp only [A_t, A_u, R_t, R_u]
          rw [hχ0, hmb1, hmbd0]
          nlinarith only [(abs_le.mp hprod).2, hδw_pos]
        · push Not at ht1
          by_cases ht2 : t ≤ T 4 - 2 * ρ
          · have hmt1 : μ_top t = 1 := hμtop_1 t ht1
            have hmb1 : μ_bot t = 1 := hμbot_1 t ht2
            have hmtd0 : deriv μ_top t = 0 := by
              have hgt : ρ < t := by linarith
              have hge : 2 * ρ ≤ t := ht1
              by_cases hgt2 : 2 * ρ < t
              · have hev : μ_top =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
                  Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun s hs => hμtop_1 s (le_of_lt hs)
                rw [hev.deriv_eq, deriv_const]
              · have heq : t = 2 * ρ := le_antisymm (not_lt.mp hgt2) hge
                -- At `t = 2 * ρ`, `Real.smoothTransition` has `deriv = 0` since it's `= 1` on `[1, ∞)`!
                have hloc : HasDerivWithinAt μ_top 0 (Set.Ici t) t :=
                  (hasDerivWithinAt_const t _ (1 : ℝ)).congr (fun s hs => hμtop_1 s (by linarith [mem_Ici.mp hs])) hmt1
                have hdw := ((hμtop_cd.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt (s := Set.Ici t)
                rw [← hdw.derivWithin (uniqueDiffWithinAt_Ici t), hloc.derivWithin (uniqueDiffWithinAt_Ici t)]
            have hmbd0 : deriv μ_bot t = 0 := by
              by_cases hlt2 : t < T 4 - 2 * ρ
              · have hev : μ_bot =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
                  Filter.eventually_of_mem (Iio_mem_nhds hlt2) fun s hs => hμbot_1 s (le_of_lt hs)
                rw [hev.deriv_eq, deriv_const]
              · have heq : t = T 4 - 2 * ρ := le_antisymm ht2 (not_lt.mp hlt2)
                have hloc : HasDerivWithinAt μ_bot 0 (Set.Iic t) t :=
                  (hasDerivWithinAt_const t _ (1 : ℝ)).congr (fun s hs => hμbot_1 s (by linarith [mem_Iic.mp hs])) hmb1
                have hdw := ((hμbot_cd.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt (s := Set.Iic t)
                rw [← hdw.derivWithin (uniqueDiffWithinAt_Iic t), hloc.derivWithin (uniqueDiffWithinAt_Iic t)]
            dsimp only [A_t, A_u, R_t, R_u]
            rw [hmt1, hmb1, hmtd0, hmbd0]
            linarith
          · push Not at ht2
            have hχ1 : χ t = 1 := by
              have hev : α_s =ᶠ[𝓝 t] fun s => α_q0 + (s - T 4) :=
                Filter.eventually_of_mem (Ioi_mem_nhds (show T 3 + ρ < t by linarith [hT4, hT3, hρ_L 3]))
                  fun s hs => (hSt_last' s (le_of_lt hs)).1
              have hlin : HasDerivAt (fun s => α_q0 + (s - T 4)) 1 t :=
                (((hasDerivAt_id t).sub_const (T 4)).const_add α_q0)
              exact (hαs_d t).unique (hlin.congr_of_eventuallyEq hev)
            have hmt1 : μ_top t = 1 := hμtop_1 t (by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3])
            have hmtd0 : deriv μ_top t = 0 := by
              have hev : μ_top =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
                Filter.eventually_of_mem (Ioi_mem_nhds (show 2 * ρ < t by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3]))
                  fun s hs => hμtop_1 s (le_of_lt hs)
              rw [hev.deriv_eq, deriv_const]
            have hprod : |δ_w * deriv μ_bot t * u| ≤ 3 / 16 := by
              rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
              have h1 := hμbot_deriv t
              have h2 : δ_w * |deriv μ_bot t| ≤ 1 / 8 :=
                (mul_le_mul_of_nonneg_left h1 hδw_pos.le).trans hδM_lt
              nlinarith only [h2, hu_abs, abs_nonneg u, hδw_pos, abs_nonneg (deriv μ_bot t)]
            dsimp only [A_t, A_u, R_t, R_u]
            rw [hχ1, hmt1, hmtd0]
            nlinarith only [(abs_le.mp hprod).1, hδw_pos]
      have hdet : (-(2 * t_end)) * A_t * ((-(childBWireSgnVal sgn)) * R_u) -
          ((-(childBWireSgnVal sgn)) * A_u) * ((-(2 * t_end)) * R_t) ≠ 0 := by
        have heq : (-(2 * t_end)) * A_t * ((-(childBWireSgnVal sgn)) * R_u) -
            ((-(childBWireSgnVal sgn)) * A_u) * ((-(2 * t_end)) * R_t) =
            (2 * t_end) * childBWireSgnVal sgn * (A_t * R_u - A_u * R_t) := by ring
        rw [heq]
        exact mul_ne_zero (mul_ne_zero (by positivity) (childBWireSgnVal_ne_zero sgn)) hdet_inner.ne'
      exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hp)).differentiableAt (by simp))
        h0d h1d h2d hδw_pos.ne' hdet
    · -- `t ≥ T 4`: exact quarter-turn map `F_q` from `s31c_quarter_turn_2d`!
      have ht_gt : T 4 - ρ < t := by linarith
      have h0eq : (fun x : Euc 3 => (G x) 0) =ᶠ[𝓝 p] fun x => α_q (t_of (x 0)) - δ_w * (-(childBWireSgnVal sgn) * x 2) * Real.sin (θ_q (t_of (x 0))) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (htof_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mem_nhds ht_gt)
          fun x hx => hA2_ge _ _ (le_of_lt hx)
      have h2eq : (fun x : Euc 3 => (G x) 2) =ᶠ[𝓝 p] fun x => r_q (t_of (x 0)) + δ_w * (-(childBWireSgnVal sgn) * x 2) * Real.cos (θ_q (t_of (x 0))) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (htof_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mem_nhds ht_gt)
          fun x hx => hR2_ge _ _ (le_of_lt hx)
      have hαqd := (hαq_d t).comp_hasFDerivAt p htd
      have hrqd := (hrq_d t).comp_hasFDerivAt p htd
      have hθqd := ((hθq_cd.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt p htd
      have hsind := ((Real.hasDerivAt_sin (θ_q t)).comp_hasFDerivAt p hθqd)
      have hcosd := ((Real.hasDerivAt_cos (θ_q t)).comp_hasFDerivAt p hθqd)
      set scale : ℝ := 1 - δ_w * u * deriv θ_q t
      have hscale_pos : 0 < scale := by
        dsimp only [scale]
        have h1 : |δ_w * u * deriv θ_q t| ≤ 3 / 8 := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hθqd_bd t).1]
          have h2 : δ_w * deriv θ_q t ≤ 1 / 4 := by
            have hMq' := (le_div_iff₀ (show 0 < 4 * M_q by positivity)).mp hδw_Mq
            nlinarith only [hMq', (hθqd_bd t).2, hδw_pos]
          rw [mul_right_comm]
          calc δ_w * deriv θ_q t * |u| ≤ (1 / 4) * (3 / 2) := by
                exact mul_le_mul h2 hu_abs.le (abs_nonneg u) (by norm_num)
            _ = 3 / 8 := by norm_num
        linarith [(abs_le.mp h1).2]
      have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
          (((-(2 * t_end)) * (scale * Real.cos (θ_q t))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
           ((-(childBWireSgnVal sgn)) * (-(δ_w * Real.sin (θ_q t)))) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
        have h0_aux : HasFDerivAt (fun x : Euc 3 => α_q (t_of (x 0)) - δ_w * (-(childBWireSgnVal sgn) * x 2) * Real.sin (θ_q (t_of (x 0)))) _ p :=
          hαqd.sub ((hud.const_mul δ_w).mul hsind)
        have h := h0_aux.congr_of_eventuallyEq h0eq
        refine h.congr_fderiv ?_
        ext v; simp [smul_apply, add_apply, scale, u]; ring
      have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
          (((-(2 * t_end)) * (scale * Real.sin (θ_q t))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
           ((-(childBWireSgnVal sgn)) * (δ_w * Real.cos (θ_q t))) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
        have h2_aux : HasFDerivAt (fun x : Euc 3 => r_q (t_of (x 0)) + δ_w * (-(childBWireSgnVal sgn) * x 2) * Real.cos (θ_q (t_of (x 0)))) _ p :=
          hrqd.add ((hud.const_mul δ_w).mul hcosd)
        have h := h2_aux.congr_of_eventuallyEq h2eq
        refine h.congr_fderiv ?_
        ext v; simp [smul_apply, add_apply, scale, u]; ring
      have hdet : (-(2 * t_end)) * (scale * Real.cos (θ_q t)) * ((-(childBWireSgnVal sgn)) * (δ_w * Real.cos (θ_q t))) -
          ((-(childBWireSgnVal sgn)) * (-(δ_w * Real.sin (θ_q t)))) * ((-(2 * t_end)) * (scale * Real.sin (θ_q t))) ≠ 0 := by
        have hsc := Real.cos_sq_add_sin_sq (θ_q t)
        have heq : (-(2 * t_end)) * (scale * Real.cos (θ_q t)) * ((-(childBWireSgnVal sgn)) * (δ_w * Real.cos (θ_q t))) -
            ((-(childBWireSgnVal sgn)) * (-(δ_w * Real.sin (θ_q t)))) * ((-(2 * t_end)) * (scale * Real.sin (θ_q t))) =
            (2 * t_end) * childBWireSgnVal sgn * scale * δ_w := by
          linear_combination ((2 * t_end) * childBWireSgnVal sgn * scale * δ_w) * hsc
        rw [heq]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (childBWireSgnVal_ne_zero sgn)) hscale_pos.ne') hδw_pos.ne'
      exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hp)).differentiableAt (by simp))
        h0d h1d h2d hδw_pos.ne' hdet
  -- 8. Global injectivity of `G` on `{1 ≤ p 0 ≤ 3/2, (p 1)^2 + (p 2)^2 ≤ 1}`:
  have hδM_lt : δ_w * (M_st / ρ) ≤ 1 / 8 := by
    have := (le_div_iff₀ (show 0 < 8 * M_st by positivity)).mp hδw_ρM
    rw [mul_div_assoc', div_le_iff₀ hρ_pos]; linarith
  have hTop_strictAnti : ∀ u : ℝ, |u| ≤ 1 → StrictAntiOn (fun t => r_flat - t + δ_w * μ_top t * u) (Set.Icc 0 (T 1 - ρ)) := by
    intro u hu
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuous_const.sub continuous_id).add ((continuous_const.mul hμtop_cd.continuous).mul continuous_const)).continuousOn ?_
    intro t _
    have hd : HasDerivAt (fun x => r_flat - x + δ_w * μ_top x * u) (-1 + δ_w * deriv μ_top t * u) t := by
      have h1 := (hasDerivAt_id t).const_sub r_flat
      have h2 := (((hμtop_cd.differentiable (by simp) t).hasDerivAt).const_mul δ_w).mul_const u
      exact (h1.add h2).congr_deriv (by ring)
    rw [hd.deriv]
    have hprod : |δ_w * deriv μ_top t * u| ≤ 1 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
      have h2 : δ_w * |deriv μ_top t| ≤ 1 / 8 := (mul_le_mul_of_nonneg_left (hμtop_deriv t) hδw_pos.le).trans hδM_lt
      nlinarith only [h2, hu, abs_nonneg u, hδw_pos, abs_nonneg (deriv μ_top t)]
    linarith [(abs_le.mp hprod).2]
  have hBot_strictMono : ∀ u : ℝ, |u| ≤ 1 → StrictMonoOn (fun t => α_q0 + (t - T 4) + δ_w * μ_bot t * u) (Set.Icc (T 3 + ρ) (T 4)) := by
    intro u hu
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_const.add (continuous_id.sub continuous_const)).add ((continuous_const.mul hμbot_cd.continuous).mul continuous_const)).continuousOn ?_
    intro t _
    have hd : HasDerivAt (fun x => α_q0 + (x - T 4) + δ_w * μ_bot x * u) (1 + δ_w * deriv μ_bot t * u) t := by
      have h1 := ((hasDerivAt_id t).sub_const (T 4)).const_add α_q0
      have h2 := (((hμbot_cd.differentiable (by simp) t).hasDerivAt).const_mul δ_w).mul_const u
      exact (h1.add h2).congr_deriv (by ring)
    rw [hd.deriv]
    have hprod : |δ_w * deriv μ_bot t * u| ≤ 1 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
      have h2 : δ_w * |deriv μ_bot t| ≤ 1 / 8 := (mul_le_mul_of_nonneg_left (hμbot_deriv t) hδw_pos.le).trans hδM_lt
      nlinarith only [h2, hu, abs_nonneg u, hδw_pos, abs_nonneg (deriv μ_bot t)]
    linarith [(abs_le.mp hprod).1]
  have hA2_le_αq0 : ∀ t u : ℝ, 0 ≤ t → t ≤ T 4 → |u| ≤ 1 → A_2 t u ≤ α_q0 := fun t u ht0 ht4 hu => by
    rw [hA2_le t u ht4]
    by_cases h1 : T 3 + ρ ≤ t
    · have hst := hSt_last' t h1
      rw [hst.1]
      have hm := (hBot_strictMono u hu).monotoneOn ⟨h1, ht4⟩ ⟨by linarith [hT4, hT3, hρ_L 3], le_rfl⟩ ht4
      rw [sub_self, add_zero, hμbot_0 (T 4) (by linarith), mul_zero, zero_mul, add_zero] at hm
      exact hm
    · push Not at h1
      have hle : α_s t ≤ α_s (T 3 + ρ) := hαs_mono h1.le
      have hval := (hSt_last' (T 3 + ρ) le_rfl).1
      have hmb : |δ_w * μ_bot t * u| ≤ δ_w := by
        rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t).1]
        calc δ_w * μ_bot t * |u| ≤ δ_w * 1 * 1 := by gcongr; exact (hμbot_01 t).2
          _ = δ_w := by ring
      have hT34 : T 3 + ρ - T 4 = ρ - L 3 := by rw [hT4, hT3]; ring
      linarith [hρ_L 3, hδw_ρ, (abs_le.mp hmb).2]
  have h2D_inj : ∀ t₁ t₂ u₁ u₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t_end → 0 ≤ t₂ → t₂ ≤ t_end →
      |u₁| ≤ 1 → |u₂| ≤ 1 → A_2 t₁ u₁ = A_2 t₂ u₂ → R_2 t₁ u₁ = R_2 t₂ u₂ →
      t₁ = t₂ ∧ u₁ = u₂ := by
    intro t₁ t₂ u₁ u₂ ht10 ht1e ht20 ht2e hu1 hu2 hAeq hReq
    by_cases h1 : t₁ ≤ T 4 <;> by_cases h2 : t₂ ≤ T 4
    · -- Both in `[0, T 4]`:
      rw [hA2_le t₁ u₁ h1, hA2_le t₂ u₂ h2] at hAeq
      rw [hR2_le t₁ u₁ h1, hR2_le t₂ u₂ h2] at hReq
      -- Helper: split into `t < 2*ρ`, `2*ρ ≤ t ≤ T 4 - 2*ρ`, `T 4 - 2*ρ < t`:
      by_cases ha1 : t₁ ≤ 2 * ρ
      · by_cases ha2 : t₂ ≤ T 1 - ρ
        · have hs1 := hSt_first t₁ (by linarith [hT1, hρ_L 0])
          have hs2 := hSt_first t₂ ha2
          have hb1 := hμbot_1 t₁ (by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3])
          have hb2 := hμbot_1 t₂ (by linarith [hT4, hT1, hL1_pos, hL2_pos, hρ_L 3])
          rw [hs1.1, hs2.1, hb1, hb2] at hAeq
          have hu_eq : u₁ = u₂ := mul_left_cancel₀ hδw_pos.ne' (by linarith)
          rw [hs1.2, hs2.2, hu_eq] at hReq
          exact ⟨(hTop_strictAnti u₂ hu2).injOn ⟨ht10, by linarith [hT1, hρ_L 0]⟩ ⟨ht20, ha2⟩ hReq, hu_eq⟩
        · exfalso
          push Not at ha2
          have hr1 : r_flat - 2 * ρ - δ_w ≤ r_s t₁ + δ_w * μ_top t₁ * u₁ := by
            have hs1 := (hSt_first t₁ (by linarith [hT1, hρ_L 0])).2
            have hm : |δ_w * μ_top t₁ * u₁| ≤ δ_w := by
              rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t₁).1]
              calc δ_w * μ_top t₁ * |u₁| ≤ δ_w * 1 * 1 := by gcongr; exact (hμtop_01 t₁).2
                _ = δ_w := by ring
            linarith [(abs_le.mp hm).1]
          have hr2 : r_s t₂ + δ_w * μ_top t₂ * u₂ ≤ r_br + ρ + δ_w := by
            have hle : r_s t₂ ≤ r_s (T 1 - ρ) := hrs_anti ha2.le
            have hval := (hSt_first (T 1 - ρ) le_rfl).2
            have hm : |δ_w * μ_top t₂ * u₂| ≤ δ_w := by
              rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t₂).1]
              calc δ_w * μ_top t₂ * |u₂| ≤ δ_w * 1 * 1 := by gcongr; exact (hμtop_01 t₂).2
                _ = δ_w := by ring
            have : r_flat - (T 1 - ρ) = r_br + ρ := by rw [hT1]; dsimp only [L]; simp; ring
            linarith [(abs_le.mp hm).2]
          have hL0 := hρ_L8 0; dsimp only [L] at hL0; simp at hL0
          linarith [hδw_ρ]
      · push Not at ha1
        by_cases ha2 : t₂ ≤ 2 * ρ
        · exfalso
          by_cases hb1 : t₁ ≤ T 1 - ρ
          · have hs1 := hSt_first t₁ hb1
            have hs2 := hSt_first t₂ (by linarith [hT1, hρ_L 0])
            have hmb1 := hμbot_1 t₁ (by linarith [hT4, hT1, hL1_pos, hL2_pos, hρ_L 3])
            have hmb2 := hμbot_1 t₂ (by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3])
            rw [hs1.1, hs2.1, hmb1, hmb2] at hAeq
            have hu_eq : u₁ = u₂ := mul_left_cancel₀ hδw_pos.ne' (by linarith)
            rw [hs1.2, hs2.2, hu_eq] at hReq
            have ht_eq := (hTop_strictAnti u₂ hu2).injOn ⟨ht10, hb1⟩ ⟨ht20, by linarith [hT1, hρ_L 0]⟩ hReq
            linarith
          · push Not at hb1
            have hr2 : r_flat - 2 * ρ - δ_w ≤ r_s t₂ + δ_w * μ_top t₂ * u₂ := by
              have hs2 := (hSt_first t₂ (by linarith [hT1, hρ_L 0])).2
              have hm : |δ_w * μ_top t₂ * u₂| ≤ δ_w := by
                rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t₂).1]
                calc δ_w * μ_top t₂ * |u₂| ≤ δ_w * 1 * 1 := by gcongr; exact (hμtop_01 t₂).2
                _ = δ_w := by ring
              linarith [(abs_le.mp hm).1]
            have hr1 : r_s t₁ + δ_w * μ_top t₁ * u₁ ≤ r_br + ρ + δ_w := by
              have hle : r_s t₁ ≤ r_s (T 1 - ρ) := hrs_anti hb1.le
              have hval := (hSt_first (T 1 - ρ) le_rfl).2
              have hm : |δ_w * μ_top t₁ * u₁| ≤ δ_w := by
                rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t₁).1]
                calc δ_w * μ_top t₁ * |u₁| ≤ δ_w * 1 * 1 := by gcongr; exact (hμtop_01 t₁).2
                _ = δ_w := by ring
              have : r_flat - (T 1 - ρ) = r_br + ρ := by rw [hT1]; dsimp only [L]; simp; ring
              linarith [(abs_le.mp hm).2]
            have hL0 := hρ_L8 0; dsimp only [L] at hL0; simp at hL0
            linarith [hδw_ρ]
        · push Not at ha2
          -- Now both `t₁, t₂ > 2*ρ`, so `μ_top t₁ = μ_top t₂ = 1`!
          rw [hμtop_1 t₁ ha1.le, hμtop_1 t₂ ha2.le] at hReq
          by_cases hc1 : T 4 - 2 * ρ ≤ t₁
          · by_cases hc2 : T 3 + ρ ≤ t₂
            · have hs1 := hSt_last' t₁ (by linarith [hT4, hT3, hρ_L 3])
              have hs2 := hSt_last' t₂ hc2
              rw [hs1.2, hs2.2] at hReq
              have hu_eq : u₁ = u₂ := mul_left_cancel₀ hδw_pos.ne' (by linarith)
              rw [hs1.1, hs2.1, hu_eq] at hAeq
              exact ⟨(hBot_strictMono u₂ hu2).injOn ⟨by linarith [hT4, hT3, hρ_L 3], h1⟩ ⟨hc2, h2⟩ hAeq, hu_eq⟩
            · exfalso
              push Not at hc2
              have hlo1 : α_q0 - 2 * ρ - δ_w ≤ α_s t₁ + δ_w * μ_bot t₁ * u₁ := by
                have hs1 := (hSt_last' t₁ (by linarith [hT4, hT3, hρ_L 3])).1
                have hm : |δ_w * μ_bot t₁ * u₁| ≤ δ_w := by
                  rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t₁).1]
                  calc δ_w * μ_bot t₁ * |u₁| ≤ δ_w * 1 * 1 := by gcongr; exact (hμbot_01 t₁).2
                    _ = δ_w := by ring
                linarith [(abs_le.mp hm).1]
              have hhi2 : α_s t₂ + δ_w * μ_bot t₂ * u₂ ≤ α_ch + ρ + δ_w := by
                have hle : α_s t₂ ≤ α_s (T 3 + ρ) := hαs_mono hc2.le
                have hval := (hSt_last' (T 3 + ρ) le_rfl).1
                have hm : |δ_w * μ_bot t₂ * u₂| ≤ δ_w := by
                  rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t₂).1]
                  calc δ_w * μ_bot t₂ * |u₂| ≤ δ_w * 1 * 1 := by gcongr; exact (hμbot_01 t₂).2
                    _ = δ_w := by ring
                have : α_q0 + (T 3 + ρ - T 4) = α_ch + ρ := by
                  rw [hT4, hT3]; dsimp only [L]; simp; ring
                linarith [(abs_le.mp hm).2]
              have hL3 := hρ_L8 3; dsimp only [L] at hL3; simp at hL3
              linarith [hδw_ρ]
          · push Not at hc1
            by_cases hc2 : T 4 - 2 * ρ ≤ t₂
            · exfalso
              by_cases hd1 : T 3 + ρ ≤ t₁
              · have hs1 := hSt_last' t₁ hd1
                have hs2 := hSt_last' t₂ (by linarith [hT4, hT3, hρ_L 3])
                rw [hs1.2, hs2.2] at hReq
                have hu_eq : u₁ = u₂ := mul_left_cancel₀ hδw_pos.ne' (by linarith)
                rw [hs1.1, hs2.1, hu_eq] at hAeq
                have ht_eq := (hBot_strictMono u₂ hu2).injOn ⟨hd1, h1⟩ ⟨by linarith [hT4, hT3, hρ_L 3], h2⟩ hAeq
                linarith
              · push Not at hd1
                have hlo2 : α_q0 - 2 * ρ - δ_w ≤ α_s t₂ + δ_w * μ_bot t₂ * u₂ := by
                  have hs2 := (hSt_last' t₂ (by linarith [hT4, hT3, hρ_L 3])).1
                  have hm : |δ_w * μ_bot t₂ * u₂| ≤ δ_w := by
                    rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t₂).1]
                    calc δ_w * μ_bot t₂ * |u₂| ≤ δ_w * 1 * 1 := by gcongr; exact (hμbot_01 t₂).2
                    _ = δ_w := by ring
                  linarith [(abs_le.mp hm).1]
                have hhi1 : α_s t₁ + δ_w * μ_bot t₁ * u₁ ≤ α_ch + ρ + δ_w := by
                  have hle : α_s t₁ ≤ α_s (T 3 + ρ) := hαs_mono hd1.le
                  have hval := (hSt_last' (T 3 + ρ) le_rfl).1
                  have hm : |δ_w * μ_bot t₁ * u₁| ≤ δ_w := by
                    rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t₁).1]
                    calc δ_w * μ_bot t₁ * |u₁| ≤ δ_w * 1 * 1 := by gcongr; exact (hμbot_01 t₁).2
                    _ = δ_w := by ring
                  have : α_q0 + (T 3 + ρ - T 4) = α_ch + ρ := by
                    rw [hT4, hT3]; dsimp only [L]; simp; ring
                  linarith [(abs_le.mp hm).2]
                have hL3 := hρ_L8 3; dsimp only [L] at hL3; simp at hL3
                linarith [hδw_ρ]
            · push Not at hc2
              -- Both in `(2*ρ, T 4 - 2*ρ)`: `μ_bot = 1` AND `μ_top = 1`, so `A_2 - R_2 = α_s t - r_s t = τ - r_flat + t`!
              rw [hμbot_1 t₁ hc1.le, hμbot_1 t₂ hc2.le] at hAeq
              have ht_eq : t₁ = t₂ := by linarith [hαr_sub t₁, hαr_sub t₂, hAeq, hReq]
              rw [ht_eq] at hAeq
              exact ⟨ht_eq, mul_left_cancel₀ hδw_pos.ne' (by linarith)⟩
    · -- `t₁ ≤ T 4 < t₂`: separated by `α_q0`!
      exfalso
      have hle1 := hA2_le_αq0 t₁ u₁ ht10 h1 hu1
      have hgt2 : α_q0 < A_2 t₂ u₂ := by
        rw [hA2_ge t₂ u₂ (by linarith)]
        exact hFq.2.2.2 t₂ u₂ (not_le.mp h2) hu2
      linarith
    · -- `t₂ ≤ T 4 < t₁`: separated by `α_q0`!
      exfalso
      have hle2 := hA2_le_αq0 t₂ u₂ ht20 h2 hu2
      have hgt1 : α_q0 < A_2 t₁ u₁ := by
        rw [hA2_ge t₁ u₁ (by linarith)]
        exact hFq.2.2.2 t₁ u₁ (not_le.mp h1) hu1
      linarith
    · -- Both `> T 4`: exact injectivity `hFq.2.2.1` from `s31c_quarter_turn_2d`!
      rw [hA2_ge t₁ u₁ (by linarith), hA2_ge t₂ u₂ (by linarith)] at hAeq
      rw [hR2_ge t₁ u₁ (by linarith), hR2_ge t₂ u₂ (by linarith)] at hReq
      let p₁ : Euc 2 := WithLp.toLp 2 ![t₁, u₁]
      let p₂ : Euc 2 := WithLp.toLp 2 ![t₂, u₂]
      have hEq2 : (WithLp.toLp 2 ![α_q (p₁ 0) - δ_w * p₁ 1 * Real.sin (θ_q (p₁ 0)),
          r_q (p₁ 0) + δ_w * p₁ 1 * Real.cos (θ_q (p₁ 0))] : Euc 2) =
          WithLp.toLp 2 ![α_q (p₂ 0) - δ_w * p₂ 1 * Real.sin (θ_q (p₂ 0)),
          r_q (p₂ 0) + δ_w * p₂ 1 * Real.cos (θ_q (p₂ 0))] := by
        ext i; fin_cases i
        · simpa [p₁, p₂] using hAeq
        · simpa [p₁, p₂] using hReq
      have hp_eq := hFq.2.2.1 (by simpa [p₁] using hu1) (by simpa [p₂] using hu2) hEq2
      exact ⟨by simpa [p₁, p₂] using congrArg (fun v : Euc 2 => v 0) hp_eq,
             by simpa [p₁, p₂] using congrArg (fun v : Euc 2 => v 1) hp_eq⟩
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hp q hq hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp2_abs : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hp.2.2]
    have hq2_abs : |q 2| ≤ 1 := by nlinarith only [sq_abs (q 2), sq_nonneg (q 1), hq.2.2]
    have hu1 : |-(childBWireSgnVal sgn) * p 2| ≤ 1 := by
      rw [abs_mul, abs_neg, childBWireSgnVal_abs, one_mul]; exact hp2_abs
    have hu2 : |-(childBWireSgnVal sgn) * q 2| ≤ 1 := by
      rw [abs_mul, abs_neg, childBWireSgnVal_abs, one_mul]; exact hq2_abs
    have ht1 : 0 ≤ t_of (p 0) ∧ t_of (p 0) ≤ t_end := by
      dsimp only [t_of]; constructor <;> nlinarith only [hp.1, hp.2.1, htend_pos]
    have ht2 : 0 ≤ t_of (q 0) ∧ t_of (q 0) ≤ t_end := by
      dsimp only [t_of]; constructor <;> nlinarith only [hq.1, hq.2.1, htend_pos]
    obtain ⟨ht_eq, hu_eq⟩ := h2D_inj _ _ _ _ ht1.1 ht1.2 ht2.1 ht2.2 hu1 hu2 h0 h2
    have hp0 : p 0 = q 0 := by
      dsimp only [t_of] at ht_eq
      have : t_end * (2 * (q 0 - p 0)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left htend_pos.ne'
      linarith
    have hp2 : p 2 = q 2 := mul_left_cancel₀ (neg_ne_zero.mpr (childBWireSgnVal_ne_zero sgn)) hu_eq
    rw [ht_eq] at h1
    have hp1 : p 1 = q 1 := mul_left_cancel₀ hδw_pos.ne' (by linarith)
    ext i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  -- 9. Coordinate box bounds on `U_3`:
  have hαq_mono : Monotone α_q :=
    monotone_of_deriv_nonneg (hαq_cd.differentiable (by simp)) fun t => by
      rw [(hαq_d t).deriv]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθq_bd t).1], (hθq_bd t).2⟩
  have hrq_mono : Monotone r_q :=
    monotone_of_deriv_nonneg (hrq_cd.differentiable (by simp)) fun t => by
      rw [(hrq_d t).deriv]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (hθq_bd t).1 (by linarith [(hθq_bd t).2, Real.pi_pos])
  have hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2 := fun p hp' => by
    set t := t_of (p 0)
    set u := -(childBWireSgnVal sgn) * p 2
    have hu_abs : |u| < 3 / 2 := by
      dsimp only [u]; rw [abs_mul, abs_neg, childBWireSgnVal_abs, one_mul]; exact hp'.2.2.2
    have ht_lo : -(ρ / 2) < t := by
      dsimp only [t, t_of]; nlinarith only [hp'.2.1, hεt_ρ, htend_pos]
    have ht_hi : t < t_end + ρ / 2 := by
      dsimp only [t, t_of]; nlinarith only [hp'.1, hεt_ρ, htend_pos]
    have hψ_bd : |ψ_c t + δ_w * p 1| < 1 / 2 := by
      have h1 := hψc_abs t
      have h2 : |δ_w * p 1| < 3 / 2 * δ_w := by
        rw [abs_mul, abs_of_pos hδw_pos]; nlinarith only [hp'.2.2.1, hδw_pos]
      exact (abs_add_le _ _).trans_lt (by linarith [h1, h2, hφ_hi, hδw_μ, hμ16])
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨?_, ?_, hψ_bd, ?_, ?_⟩
    · by_cases hle : t ≤ T 4
      · rw [hA2_le t u hle]
        have hlo : α_s (-(ρ / 2)) ≤ α_s t := hαs_mono ht_lo.le
        have hval := (hSt_first (-(ρ / 2)) (by linarith [hT1, hρ_L 0])).1
        have hm : |δ_w * μ_bot t * u| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t).1]
          calc δ_w * μ_bot t * |u| ≤ δ_w * 1 * (3 / 2) := by gcongr; exact (hμbot_01 t).2
            _ = 3 / 2 * δ_w := by ring
        linarith [(abs_le.mp hτ_hi).1, (abs_le.mp hm).1, hδw_μ, hμ16]
      · rw [hA2_ge t u (by linarith)]
        have hlo : α_q (T 4) ≤ α_q t := hαq_mono (le_of_not_ge hle)
        have hval := (hQt_le (T 4) le_rfl).2.1
        have hm : |δ_w * u * Real.sin (θ_q t)| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          calc δ_w * |u| * |Real.sin (θ_q t)| ≤ δ_w * (3 / 2) * 1 := by
                gcongr; exact Real.abs_sin_le_one (θ_q t)
            _ = 3 / 2 * δ_w := by ring
        linarith [hαseam_lo, (abs_le.mp hm).2, hδw_μ, hμ16]
    · by_cases hle : t ≤ T 4
      · rw [hA2_le t u hle]
        have hhi : α_s t ≤ α_s (T 4) := hαs_mono hle
        have hval := (hSt_last' (T 4) (by linarith [hT4, hT3, hρ_L 3])).1
        have hm : |δ_w * μ_bot t * u| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t).1]
          calc δ_w * μ_bot t * |u| ≤ δ_w * 1 * (3 / 2) := by gcongr; exact (hμbot_01 t).2
            _ = 3 / 2 * δ_w := by ring
        have hαq0_eq : α_q0 = Real.pi - s31cMerTubeSeamAngle + (3 / 4 : ℝ) * L_push := rfl
        linarith [hhi, hval, hαq0_eq, (abs_le.mp hm).2, hδw_Lp, hLp_ang, hseam_ang.1]
      · rw [hA2_ge t u (by linarith)]
        have hhi : α_q t ≤ α_q (t_end + ρ / 2) := hαq_mono ht_hi.le
        have hval := (hQt_ge (t_end + ρ / 2) (by dsimp only [t_end]; linarith [he0, hρ_pos])).2.1
        have hm : |δ_w * u * Real.sin (θ_q t)| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          calc δ_w * |u| * |Real.sin (θ_q t)| ≤ δ_w * (3 / 2) * 1 := by
                gcongr; exact Real.abs_sin_le_one (θ_q t)
            _ = 3 / 2 * δ_w := by ring
        have hαexit_hi' : α_exit ≤ Real.pi - s31cMerTubeSeamAngle + (5 / 4 : ℝ) * L_push := hαexit_hi
        linarith [hhi, hval, hαexit_hi', (abs_le.mp hm).1, hδw_Lp, hLp_ang, hseam_ang.1]
    · by_cases hle : t ≤ T 4
      · rw [hR2_le t u hle]
        have hlo : r_s (T 4) ≤ r_s t := hrs_anti hle
        have hval := (hSt_last' (T 4) (by linarith [hT4, hT3, hρ_L 3])).2
        have hm : |δ_w * μ_top t * u| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t).1]
          calc δ_w * μ_top t * |u| ≤ δ_w * 1 * (3 / 2) := by gcongr; exact (hμtop_01 t).2
            _ = 3 / 2 * δ_w := by ring
        linarith [(abs_le.mp hm).1, hδw_e, he0]
      · rw [hR2_ge t u (by linarith)]
        have hlo : r_q (T 4) ≤ r_q t := hrq_mono (le_of_not_ge hle)
        have hval := (hQt_le (T 4) le_rfl).2.2
        have hm : |δ_w * u * Real.cos (θ_q t)| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          calc δ_w * |u| * |Real.cos (θ_q t)| ≤ δ_w * (3 / 2) * 1 := by
                gcongr; exact Real.abs_cos_le_one (θ_q t)
            _ = 3 / 2 * δ_w := by ring
        linarith [(abs_le.mp hm).1, hδw_e, he0]
    · by_cases hle : t ≤ T 4
      · rw [hR2_le t u hle]
        have hhi : r_s t ≤ r_s (-(ρ / 2)) := hrs_anti ht_lo.le
        have hval := (hSt_first (-(ρ / 2)) (by linarith [hT1, hρ_L 0])).2
        have hm : |δ_w * μ_top t * u| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t).1]
          calc δ_w * μ_top t * |u| ≤ δ_w * 1 * (3 / 2) := by gcongr; exact (hμtop_01 t).2
            _ = 3 / 2 * δ_w := by ring
        linarith [hrflat_hi, hρ_μ, hδw_μ, hμ16, (abs_le.mp hm).2]
      · rw [hR2_ge t u (by linarith)]
        have hhi : r_q t ≤ r_q (t_end + ρ / 2) := hrq_mono ht_hi.le
        have hval := (hQt_ge (t_end + ρ / 2) (by dsimp only [t_end]; linarith [he0, hρ_pos])).2.2
        have hm : |δ_w * u * Real.cos (θ_q t)| ≤ 3 / 2 * δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          calc δ_w * |u| * |Real.cos (θ_q t)| ≤ δ_w * (3 / 2) * 1 := by
                gcongr; exact Real.abs_cos_le_one (θ_q t)
            _ = 3 / 2 * δ_w := by ring
        have hsub : t_end + ρ / 2 - (T 4 + L_q) = e_seam / 2 + ρ / 2 := by dsimp only [t_end]; ring
        linarith [hrend_hi, hρ_e, hδw_e, he_hi, hμ16, (abs_le.mp hm).2]
  -- 10. Lift `G` with `lam ≡ 0` via `childBWire_regAnn_of_3D`:
  let A := childBWire_regAnn_of_3D 0 hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
    contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  refine ⟨α_exit, r_end, δ_w, A, hαexit_lo, hαexit_hi, hrend_lo, hrend_hi,
    hδw_pos, hδw_max, by linarith [hδw_δdesc, hδdesc0], hδw_e, hδw_Lp, ?_, ?_, ?_, ?_⟩
  · -- Inner boundary `‖u‖ = 1` (`t = t_end`):
    intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hq : handleToEuc4 q.1 = euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) := by simp [handleToEuc4]
    rw [hq, childBWire_regAnn_of_3D_apply 0 hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ zero_lt_one q.1.1.1 q.1.2.1 hu]
    have ht1 : t_of 1 = t_end := by dsimp only [t_of]; ring
    have hge_qt : T 4 + L_q ≤ t_end := by dsimp only [t_end]; linarith
    have hge_T4 : T 4 - ρ ≤ t_end := by dsimp only [t_end]; linarith
    have hqt := hQt_ge t_end hge_qt
    have hA_end : A_2 t_end (-(childBWireSgnVal sgn) * q.1.2.1 1) =
        α_exit + childBWireSgnVal sgn * δ_w * q.1.2.1 1 := by
      rw [hA2_ge _ _ hge_T4, hqt.1, hqt.2.1, Real.sin_pi_div_two]; dsimp only [α_exit]; ring
    have hR_end : R_2 t_end (-(childBWireSgnVal sgn) * q.1.2.1 1) = r_end := by
      rw [hR2_ge _ _ hge_T4, hqt.1, hqt.2.2, Real.cos_pi_div_two, mul_zero, add_zero]
      dsimp only [r_end, t_end]; ring
    have hψ_end : ψ_c t_end = 0 := hψc_hi t_end (by dsimp only [t_end]; linarith [hT4, hT2, hL2_pos, hL3_pos])
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ht1, hA_end, hR_end, hψ_end, zero_add, s31cCircleIso_zero]
  · -- Outer boundary `‖u‖ = 3/2` (`t = 0`):
    intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [childBWire_regAnn_of_3D_apply 0 hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ (by norm_num : (0 : ℝ) < 3 / 2) q.1.1.1 q.1.2.1 hu]
    have ht0 : t_of (3 / 2) = 0 := by dsimp only [t_of]; ring
    have hT4_nn : 0 ≤ T 4 := by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hL3_pos]
    have hst0 := hSt_first 0 (by linarith [hT1, hρ_L 0])
    have hA_0 : A_2 0 (-(childBWireSgnVal sgn) * q.1.2.1 1) =
        τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1 := by
      rw [hA2_le _ _ hT4_nn, hst0.1, hμbot_1 0 (by linarith [hT4, hL0_pos, hL1_pos, hL2_pos, hρ_L 3])]; ring
    have hR_0 : R_2 0 (-(childBWireSgnVal sgn) * q.1.2.1 1) = r_flat := by
      rw [hR2_le _ _ hT4_nn, hst0.2, hμtop_0 0 hρ_pos.le]; ring
    have hψ_0 : ψ_c 0 = φ := hψc_lo 0 (by linarith [hT1, hL0_pos])
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ht0, hA_0, hR_0, hψ_0, s31cCircleIso_zero]
  · -- Strict radial separation `< r_flat` on `cdx25B_openAnnulus` (`t > 0`):
    rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u < 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]; rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply 0 hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    set p : Euc 3 := WithLp.toLp 2 ![r_u, w 0, w 1]
    have hp_mem : p ∈ U_3 := hU3_sub ⟨hru1, hru32.le, by
      have hsq := EuclideanSpace.norm_sq_eq w; rw [Fin.sum_univ_two] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; nlinarith only [hsq, norm_nonneg w, hw1]⟩
    have hbox := hG_box p hp_mem
    have hInv := childBWire_merTubeChart4D_false_inv (α := (G p) 0) (ψ := (G p) 1) (r := (G p) 2)
      (θ := θ_u) (by linarith [hbox.2.2.2.1]) hbox.2.2.2.2 hθu
    rw [s31cCircleIso_zero]
    change ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![(G p) 0, (G p) 1], (G p) 2 • θ_u)))‖ < r_flat
    rw [hInv.2.2.2]
    set t := t_of r_u
    set u1 := -(childBWireSgnVal sgn) * w 1
    have ht_pos : 0 < t := by dsimp only [t, t_of]; nlinarith only [hru32, htend_pos]
    have ht_le : t ≤ t_end := by dsimp only [t, t_of]; nlinarith only [hru1, htend_pos]
    have hu1_abs : |u1| ≤ 1 := by
      dsimp only [u1]; rw [abs_mul, abs_neg, childBWireSgnVal_abs, one_mul]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    change R_2 t u1 < r_flat
    by_cases hle1 : t ≤ T 1 - ρ
    · rw [hR2_le t u1 (by linarith [hT4, hT1, hL1_pos, hL2_pos, hL3_pos]), (hSt_first t hle1).2]
      have hlt := hTop_strictAnti u1 hu1_abs ⟨le_rfl, by linarith [hT1, hρ_L 0]⟩ ⟨ht_pos.le, hle1⟩ ht_pos
      dsimp only at hlt
      rw [sub_zero, hμtop_0 0 hρ_pos.le, mul_zero, zero_mul, add_zero] at hlt
      exact hlt
    · push Not at hle1
      by_cases hle4 : t ≤ T 4
      · rw [hR2_le t u1 hle4]
        have hle : r_s t ≤ r_s (T 1 - ρ) := hrs_anti hle1.le
        have hval := (hSt_first (T 1 - ρ) le_rfl).2
        have hm : |δ_w * μ_top t * u1| ≤ δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t).1]
          calc δ_w * μ_top t * |u1| ≤ δ_w * 1 * 1 := by gcongr; exact (hμtop_01 t).2
            _ = δ_w := by ring
        linarith [hT1, hρ_L 0, hδw_ρ, (abs_le.mp hm).2]
      · rw [hR2_ge t u1 (by linarith)]
        have hle : r_q t ≤ r_q t_end := hrq_mono ht_le
        have hval := (hQt_ge t_end (by dsimp only [t_end]; linarith)).2.2
        have hm : |δ_w * u1 * Real.cos (θ_q t)| ≤ δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          calc δ_w * |u1| * |Real.cos (θ_q t)| ≤ δ_w * 1 * 1 := by
                gcongr; exact Real.abs_cos_le_one (θ_q t)
            _ = δ_w := by ring
        have hsub : t_end - (T 4 + L_q) = e_seam / 2 := by dsimp only [t_end]; ring
        linarith [hrend_hi, hδw_e, he_hi, hrflat_lo, (abs_le.mp hm).2]
  · -- 4-box corridor containment of `A.F '' cdx25B_annulus`:
    rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u ≤ 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]; rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply 0 hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    set t := t_of r_u
    set u1 := -(childBWireSgnVal sgn) * w 1
    set α_z := A_2 t u1
    set ψ_z := ψ_c t + δ_w * w 0
    set rad_z := R_2 t u1
    have ht0 : 0 ≤ t := by dsimp only [t, t_of]; nlinarith only [hru32, htend_pos]
    have hte : t ≤ t_end := by dsimp only [t, t_of]; nlinarith only [hru1, htend_pos]
    have hw0_abs : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw1
    have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    have hu1_abs : |u1| ≤ 1 := by
      dsimp only [u1]; rw [abs_mul, abs_neg, childBWireSgnVal_abs, one_mul]; exact hw1_abs
    have hG_eq : G (WithLp.toLp 2 ![r_u, w 0, w 1]) = WithLp.toLp 2 ![α_z, ψ_z, rad_z] := rfl
    simp only [hG_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, s31cCircleIso_zero]
    have hmk_box : ∀ {a_lo a_hi p_lim r_lo r_hi : ℝ},
        a_lo ≤ α_z → α_z ≤ a_hi → |ψ_z| ≤ p_lim → 0 < r_lo → r_lo ≤ rad_z → rad_z ≤ r_hi →
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α_z, ψ_z], rad_z • θ_u)) ∈
          cdx25B2_torusBox4D a_lo a_hi p_lim r_lo r_hi := fun h1 h2 h3 hr0 h4 h5 => by
      refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![α_z, ψ_z], rad_z • θ_u), ?_, rfl⟩
      have h0' : euc2ProdToEuc4 (WithLp.toLp 2 ![α_z, ψ_z], rad_z • θ_u) 0 = α_z := rfl
      have h1' : euc2ProdToEuc4 (WithLp.toLp 2 ![α_z, ψ_z], rad_z • θ_u) 1 = ψ_z := rfl
      have h2' : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![α_z, ψ_z], rad_z • θ_u)) = rad_z • θ_u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hn : ‖rad_z • θ_u‖ = rad_z := by
        rw [norm_smul, Real.norm_of_nonneg (hr0.le.trans h4), hθu, mul_one]
      exact ⟨by rwa [h0'], by rwa [h0'], by rwa [h1'], by rw [h2', hn]; exact h4, by rw [h2', hn]; exact h5⟩
    have hψ_le8 : |ψ_z| ≤ 1 / 8 := by
      have h1 := hψc_abs t
      have h2 : |δ_w * w 0| ≤ δ_w := by rw [abs_mul, abs_of_pos hδw_pos]; nlinarith only [hw0_abs, hδw_pos]
      exact (abs_add_le _ _).trans (by linarith [h1, h2, hφ_hi, hδw_μ, hμ16])
    by_cases hle4 : t ≤ T 4
    · have hmb_bd : |δ_w * μ_bot t * u1| ≤ δ_w := by
        rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμbot_01 t).1]
        calc δ_w * μ_bot t * |u1| ≤ δ_w * 1 * 1 := by gcongr; exact (hμbot_01 t).2
          _ = δ_w := by ring
      have hmt_bd : |δ_w * μ_top t * u1| ≤ δ_w := by
        rw [abs_mul, abs_mul, abs_of_pos hδw_pos, abs_of_nonneg (hμtop_01 t).1]
        calc δ_w * μ_top t * |u1| ≤ δ_w * 1 * 1 := by gcongr; exact (hμtop_01 t).2
          _ = δ_w := by ring
      have hαz_eq : α_z = α_s t + δ_w * μ_bot t * u1 := hA2_le t u1 hle4
      have hrz_eq : rad_z = r_s t + δ_w * μ_top t * u1 := hR2_le t u1 hle4
      obtain ⟨k, hk⟩ := hSt_legs t ⟨ht0, hle4⟩
      fin_cases k
      · -- Leg 0 (`-r` at `α = τ`, `r ∈ [r_br - ρ, r_flat + ρ]`):
        rcases hk with ⟨_, hα_k, hr_lo, hr_hi⟩ | ⟨hodd, _⟩
        · simp only [hAv0, hRv0, hRv1] at hα_k hr_lo hr_hi
          by_cases hrad_hi : 1 + μ / 4 ≤ rad_z
          · left -- inside `cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ/4) r_flat`!
            have hrad_le_flat : rad_z ≤ r_flat := by
              by_cases ht1 : t ≤ T 1 - ρ
              · rw [hrz_eq, (hSt_first t ht1).2]
                have hm := (hTop_strictAnti u1 hu1_abs).antitoneOn ⟨le_rfl, by linarith [hT1, hρ_L 0]⟩ ⟨ht0, ht1⟩ ht0
                rw [sub_zero, hμtop_0 0 hρ_pos.le, mul_zero, zero_mul, add_zero] at hm; exact hm
              · push Not at ht1
                have hle : r_s t ≤ r_s (T 1 - ρ) := hrs_anti ht1.le
                have hval := (hSt_first (T 1 - ρ) le_rfl).2
                linarith [hrz_eq, hT1, hρ_L 0, hδw_ρ, (abs_le.mp hmt_bd).2]
            have hα_bd : |α_z - τ| ≤ δ_desc := by
              have : α_z - τ = (α_s t - τ) + δ_w * μ_bot t * u1 := by linarith [hαz_eq]
              rw [this]; exact (abs_add_le _ _).trans (by linarith [hα_k, hmb_bd, hρ_δdesc, hδw_δdesc])
            have hψ_bd : |ψ_z - φ| ≤ δ_desc := by
              have ht_le_T1 : t ≤ T 1 + ρ := by
                by_contra hgt; push Not at hgt
                have hle : r_s t ≤ r_s (T 1 - ρ) := hrs_anti (by linarith)
                have hval := (hSt_first (T 1 - ρ) le_rfl).2
                have hsub1 : r_flat - (T 1 - ρ) = r_br + ρ := by rw [hT1]; dsimp only [L]; simp; ring
                dsimp only [r_br] at hsub1
                linarith [hle, hval, hsub1, hrz_eq, hrad_hi, hρ_μ, hδw_μ, (abs_le.mp hmt_bd).2]
              rw [show ψ_z - φ = δ_w * w 0 by dsimp only [ψ_z]; rw [hψc_lo t ht_le_T1]; ring,
                abs_mul, abs_of_pos hδw_pos]
              nlinarith only [hw0_abs, hδw_pos, hδw_δdesc, hδdesc0]
            have hrad_pos : 0 < rad_z := by linarith
            refine ⟨α_z, ψ_z, rad_z • θ_u, hα_bd, hψ_bd, ?_, ?_, ?_⟩
            · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hθu, mul_one]; exact hrad_hi
            · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hθu, mul_one]; exact hrad_le_flat
            · rw [s31cMerTubeChart4D_apply]; rfl
          · right; left -- inside `cdx25B2_horizReserve`!
            push Not at hrad_hi
            dsimp only [r_br] at hr_lo
            refine hmk_box ?_ ?_ hψ_le8 (by linarith) ?_ hrad_hi.le
            · linarith [(abs_le.mp hα_k).1, (abs_le.mp hmb_bd).1, hαz_eq, hρ_δdesc, hδw_δdesc, hδdesc_le, hτ_lo]
            · linarith [(abs_le.mp hα_k).2, (abs_le.mp hmb_bd).2, hαz_eq, (abs_le.mp hτ_hi).2, hρ_μ, hδw_μ, hμ16]
            · linarith [hr_lo, (abs_le.mp hmt_bd).1, hrz_eq, hρ_μ, hδw_μ]
        · norm_num at hodd
      · -- Leg 1 (`+α` at `r = r_br`, `α ∈ [τ - ρ, α_ch + ρ]`): inside `cdx25B2_horizReserve`!
        rcases hk with ⟨heven, _⟩ | ⟨_, hr_k, hα_lo, hα_hi⟩
        · norm_num at heven
        · simp only [hAv1, hAv2, hRv1] at hr_k hα_lo hα_hi
          dsimp only [α_ch, r_br] at hr_k hα_lo hα_hi
          right; left
          refine hmk_box ?_ ?_ hψ_le8 (by linarith) ?_ ?_
          · linarith [hα_lo, (abs_le.mp hmb_bd).1, hαz_eq, hρ_δdesc, hδw_δdesc, hδdesc_le, hτ_lo]
          · linarith [hα_hi, (abs_le.mp hmb_bd).2, hαz_eq, hρ_μ, hδw_μ, hμ16]
          · linarith [(abs_le.mp hr_k).1, (abs_le.mp hmt_bd).1, hrz_eq, hρ_μ, hδw_μ]
          · linarith [(abs_le.mp hr_k).2, (abs_le.mp hmt_bd).2, hrz_eq, hρ_μ, hδw_μ]
      · -- Leg 2 (`-r` at `α = α_ch = 3/8`, `r ∈ [r_q0 - ρ, r_br + ρ]`): inside `cdx25B2_farReserve`!
        rcases hk with ⟨_, hα_k, hr_lo, hr_hi⟩ | ⟨hodd, _⟩
        · simp only [hAv2, hRv2, hRv3] at hα_k hr_lo hr_hi
          dsimp only [α_ch, r_br, r_q0] at hα_k hr_lo hr_hi
          right; right; left
          refine hmk_box ?_ ?_ hψ_le8 (by linarith) ?_ ?_
          · linarith [(abs_le.mp hα_k).1, (abs_le.mp hmb_bd).1, hαz_eq, hρ_μ, hδw_μ, hμ16]
          · linarith [(abs_le.mp hα_k).2, (abs_le.mp hmb_bd).2, hαz_eq, hρ_μ, hδw_μ, hμ16]
          · linarith [hr_lo, (abs_le.mp hmt_bd).1, hrz_eq, hρ_e, hδw_e]
          · linarith [hr_hi, (abs_le.mp hmt_bd).2, hrz_eq, hρ_μ, hδw_μ]
        · norm_num at hodd
      · -- Leg 3 (`+α` at `r = r_q0 = 1 + e_seam`, `α ∈ [3/8 - ρ, α_q0 + ρ]`): split at `α_z ≤ 2` vs `2 ≤ α_z`!
        rcases hk with ⟨heven, _⟩ | ⟨_, hr_k, hα_lo, hα_hi⟩
        · norm_num at heven
        · simp only [hAv3, hAv4, hRv3] at hr_k hα_lo hα_hi
          dsimp only [α_ch, r_q0] at hr_k hα_lo hα_hi
          by_cases hα2 : α_z ≤ 2
          · right; right; left -- inside `cdx25B2_farReserve`!
            refine hmk_box ?_ hα2 hψ_le8 (by linarith) ?_ ?_
            · linarith [hα_lo, (abs_le.mp hmb_bd).1, hαz_eq, hρ_μ, hδw_μ, hμ16]
            · linarith [(abs_le.mp hr_k).1, (abs_le.mp hmt_bd).1, hrz_eq, hρ_e, hδw_e]
            · linarith [(abs_le.mp hr_k).2, (abs_le.mp hmt_bd).2, hrz_eq, hρ_e, hδw_e, he_hi]
          · right; right; right -- inside the low-radius far/seam box `[2, α_seam + 5/4*L_push + δ_w] × [-δ_w, δ_w] × [1 + e_seam/2, r_end]`!
            push Not at hα2
            have ht_ge_T2 : T 2 - ρ ≤ t := by
              by_contra hlt; push Not at hlt
              have hle : α_s t ≤ α_s (T 2) := hαs_mono (by linarith)
              have h2 : α_s (T 2) ≤ α_ch + ρ := by
                obtain ⟨k', hk'⟩ := hSt_legs (T 2) ⟨by linarith [hT2, hL0_pos, hL1_pos], by linarith [hT4, hT2, hL2_pos, hL3_pos]⟩
                fin_cases k'
                · rcases hk' with ⟨_, ha, _⟩ | ⟨ho, _⟩
                  · simp only [hAv0] at ha; dsimp only [α_ch]; linarith [(abs_le.mp ha).2, (abs_le.mp hτ_hi).2]
                  · norm_num at ho
                · rcases hk' with ⟨he, _⟩ | ⟨_, _, _, ha⟩
                  · norm_num at he
                  · simp only [hAv2] at ha; exact ha
                · rcases hk' with ⟨_, ha, _⟩ | ⟨ho, _⟩
                  · simp only [hAv2] at ha; linarith [(abs_le.mp ha).2]
                  · norm_num at ho
                · rcases hk' with ⟨he, _⟩ | ⟨_, _, hlo, _⟩
                  · norm_num at he
                  · simp only [hAv3] at hlo
                    have : α_s (T 2) - r_s (T 2) = τ - r_flat + T 2 := hαr_sub (T 2)
                    have hr2' : r_s (T 2) ≤ r_br + ρ := by
                      have := hrs_anti (show T 1 - ρ ≤ T 2 by linarith [hT2, hT1, hL1_pos])
                      have h1' := (hSt_first (T 1 - ρ) le_rfl).2
                      have : r_flat - (T 1 - ρ) = r_br + ρ := by rw [hT1]; dsimp only [L]; simp; ring
                      linarith
                    have : τ - r_flat + T 2 = α_ch - r_br := by rw [hT2]; dsimp only [L]; simp; ring
                    linarith
              dsimp only [α_ch] at h2
              linarith [hle, h2, hαz_eq, (abs_le.mp hmb_bd).2, hρ_μ, hδw_μ, hμ16]
            have hψ_δw : |ψ_z| ≤ δ_w := by
              rw [show ψ_z = δ_w * w 0 by dsimp only [ψ_z]; rw [hψc_hi t ht_ge_T2, zero_add],
                abs_mul, abs_of_pos hδw_pos]
              nlinarith only [hw0_abs, hδw_pos]
            refine hmk_box hα2.le ?_ hψ_δw (by linarith) ?_ ?_
            · have := hA2_le_αq0 t u1 ht0 hle4 hu1_abs
              dsimp only [α_z, α_q0] at this ⊢; linarith [hLp0, hδw_pos]
            · linarith [(abs_le.mp hr_k).1, (abs_le.mp hmt_bd).1, hrz_eq, hρ_e, hδw_e]
            · linarith [(abs_le.mp hr_k).2, (abs_le.mp hmt_bd).2, hrz_eq, hρ_e, hδw_e, hrend_lo]
    · -- Quarter-turn (`T 4 < t ≤ t_end`): inside the 4th box!
      right; right; right
      have hαz_eq : α_z = α_q t - δ_w * u1 * Real.sin (θ_q t) := hA2_ge t u1 (by linarith)
      have hrz_eq : rad_z = r_q t + δ_w * u1 * Real.cos (θ_q t) := hR2_ge t u1 (by linarith)
      have ht_ge_T2 : T 2 - ρ ≤ t := by linarith [hT4, hT2, hL2_pos, hL3_pos]
      have hψ_δw : |ψ_z| ≤ δ_w := by
        rw [show ψ_z = δ_w * w 0 by dsimp only [ψ_z]; rw [hψc_hi t ht_ge_T2, zero_add],
          abs_mul, abs_of_pos hδw_pos]
        nlinarith only [hw0_abs, hδw_pos]
      have hα_gt : α_q0 < α_z := by rw [hαz_eq]; exact hFq.2.2.2 t u1 (not_le.mp hle4) hu1_abs
      have hα_hi : α_z ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w := by
        have h1 : α_q t ≤ α_q t_end := hαq_mono hte
        have h2 := (hQt_ge t_end (by dsimp only [t_end]; linarith)).2.1
        have hm : |δ_w * u1 * Real.sin (θ_q t)| ≤ δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          have hsin1 := Real.abs_sin_le_one (θ_q t)
          calc δ_w * |u1| * |Real.sin (θ_q t)| ≤ δ_w * 1 * 1 := by gcongr
            _ = δ_w := by ring
        linarith [hαz_eq, hαexit_hi, (abs_le.mp hm).1]
      have hr_lo : 1 + e_seam / 2 ≤ rad_z := by
        have h1 : r_q (T 4) ≤ r_q t := hrq_mono (le_of_not_ge hle4)
        have h2 := (hQt_le (T 4) le_rfl).2.2
        have hm : |δ_w * u1 * Real.cos (θ_q t)| ≤ δ_w := by
          rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
          have hcos1 := Real.abs_cos_le_one (θ_q t)
          calc δ_w * |u1| * |Real.cos (θ_q t)| ≤ δ_w * 1 * 1 := by gcongr
            _ = δ_w := by ring
        linarith [hrz_eq, hδw_e, (abs_le.mp hm).1]
      have hr_hi : rad_z ≤ r_end := by
        by_cases hqt1 : t ≤ T 4 + L_q
        · have h1 : r_q t ≤ r_q (T 4 + L_q) := hrq_mono hqt1
          have hm : |δ_w * u1 * Real.cos (θ_q t)| ≤ δ_w := by
            rw [abs_mul, abs_mul, abs_of_pos hδw_pos]
            have hcos1 := Real.abs_cos_le_one (θ_q t)
            calc δ_w * |u1| * |Real.cos (θ_q t)| ≤ δ_w * 1 * 1 := by gcongr
              _ = δ_w := by ring
          dsimp only [r_end]
          linarith [hrz_eq, hδw_e, (abs_le.mp hm).2]
        · push Not at hqt1
          have hqt := hQt_ge t hqt1.le
          rw [hrz_eq, hqt.1, hqt.2.2, Real.cos_pi_div_two, mul_zero, add_zero]
          dsimp only [r_end, t_end] at hte ⊢; linarith
      refine hmk_box (by dsimp only [α_q0] at hα_gt; linarith [hαseam_lo]) hα_hi hψ_δw (by linarith) hr_lo hr_hi

end StaircaseAndTurn

#print axioms childBWire_torus_staircase_and_turn4D

end Poincare4DModern.Core
