import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02B1_TorusFarStaircase4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 02B: Complete Torus Staircase & Top Connector
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02B_TorusStaircaseConnector4D`)

Compact (~22 KB) second half joining `SwMidJ2_02B1.swMidJ2_farStaircase_4D` (`S1..S5`),
`S6..S8` (`Cdx25B2_50A1` + `Cdx25B2_50A2`), and `SwMidJ2_02A.swMidJ2_topAdapter4D` into ONE
`Cdx25B2RegularAnnulus Euc4` (`swMidJ2_torus_connector4D`) for ANY `α_exit ∈ [5/2, π - 1/16)`
and ANY `0 < δ_w ≤ δ_w_lim`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TorusStaircaseConnector

/-- **Complete Stage-1 Torus Middle Connector (`swMidJ2_torus_connector4D`)**:
Joins `S1..S5` (`SwMidJ2_02B1`), `S6..S8` (`Cdx25B2_50A1/50A2`), and `SwMidJ2_02A.swMidJ2_topAdapter4D`
into ONE `Cdx25B2RegularAnnulus Euc4` for ANY `α_exit ∈ [5/2, π - 1/16)` and ANY `0 < δ_w ≤ δ_w_lim`! -/
theorem swMidJ2_torus_connector4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam α_exit r_end δ_w_max : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 32)
    (hφ_hi : |φ| ≤ 1 / 64)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hα_lo : (5 / 2 : ℝ) ≤ α_exit) (hα_hi : α_exit < Real.pi - 1 / 16)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδwmax0 : 0 < δ_w_max) :
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    ∃ δ_w_lim : ℝ, 0 < δ_w_lim ∧ δ_w_lim ≤ δ_w_max ∧ δ_w_lim < δ_desc ∧ δ_w_lim ≤ e_seam / 8 ∧
      ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_w_lim →
        ∃ T : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            T.F (handleToEuc4 q.1) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1,
                 r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
                  q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
          (∀ z ∈ T.F '' cdx25B_annulus,
            z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
          (∀ z ∈ T.F '' cdx25B_openAnnulus,
            (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
              ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end ∨
            ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
              z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
                  (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  have hδdesc16 : δ_desc ≤ 1 / 16 := by linarith
  have hRbot_eq : 1 + (1 + (1 / 4 : ℝ)) * d = R_bot := by dsimp only [R_bot]; ring
  have hRbot_le : R_bot ≤ 2 := by dsimp only [R_bot]; linarith
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hp.hεt0_le, hp.hεt1_le]
  have hgap : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by
    have hprod : ε_t0 * R_bot ≤ ε_s / 8 := by
      have : ε_t0 * R_bot ≤ (ε_s / 16) * 2 := by gcongr
      linarith
    linarith [hp.hεs0]
  let r_flat : ℝ := (1 + μ / 2 + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrflat_lo : 1 + μ / 2 < r_flat := by dsimp only [r_flat]; linarith
  have hrflat_hi : r_flat < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_flat]; linarith
  have hrflat_lt32 : r_flat < 3 / 2 := by
    have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; dsimp only [R_bot]; positivity
    dsimp only [r_flat]; linarith [hp.hεs_le, hμ_le]
  have hrflat_lt_top : r_flat < 1 + ε_s - (1 + d) * ε_t0 := by
    have h1 : (1 + d) * ε_t0 < ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
    linarith
  obtain ⟨δ_far_lim, hδfar0, hδfar_max, hδfar_e, hδfar_μ, hFar⟩ :=
    swMidJ2_farStaircase_4D sgn hμ0 hμ16 he0 he_hi hα_lo hα_hi hr_lo hr_hi hδwmax0
  let L_q3 : ℝ := min (μ / 64) (δ_desc / 4)
  have hLq3 : 0 < L_q3 := lt_min (by positivity) (by positivity)
  obtain ⟨Q₃⟩ := cdx25B2_exists_quarterTurnData hLq3
  let δ_w_lim : ℝ := min δ_far_lim (min (δ_desc / 4) (min (1 / (4 * Q₃.M_q)) (Q₃.α₁ / 4)))
  have hδlim0 : 0 < δ_w_lim := by
    have := Q₃.hMq; have := Q₃.hα1_pos
    exact lt_min hδfar0 (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨δ_w_lim, hδlim0, (min_le_left _ _).trans hδfar_max,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
    (min_le_left _ _).trans hδfar_e, ?_⟩
  intro δ_w hδw0 hδw_le
  have hδ_far : δ_w ≤ δ_far_lim := hδw_le.trans (min_le_left _ _)
  have hδ_μ : δ_w ≤ μ / 128 := hδ_far.trans hδfar_μ
  have hδ_desc : δ_w ≤ δ_desc / 4 := hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_M3 : δ_w ≤ 1 / (4 * Q₃.M_q) :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_a3 : δ_w ≤ Q₃.α₁ / 4 :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδw_desc : δ_w < δ_desc := by linarith
  let sgn_u : ℝ := -(childBWireSgnVal sgn)
  have hsgn_u : |sgn_u| = 1 := by dsimp only [sgn_u]; rw [abs_neg, childBWireSgnVal_abs]
  let r_horiz : ℝ := 1 + (3 / 16 : ℝ) * μ
  have hr_horiz_eq : r_horiz = 1 + (3 / 16 : ℝ) * μ := rfl
  have hL3_μ : L_q3 ≤ μ / 64 := min_le_left _ _
  have hL3_desc : L_q3 ≤ δ_desc / 4 := min_le_right _ _
  have hQ3_a := Q₃.hα1_pos; have hQ3_a_le := Q₃.hα1_le; have hQ3_r0 := Q₃.hr1_nonneg; have hQ3_r_le := Q₃.hr1_le
  have hmin0φ : -(1 / 64 : ℝ) ≤ min 0 φ := le_min (by norm_num) (abs_le.mp hφ_hi).1
  have hmax0φ : max 0 φ ≤ 1 / 64 := max_le (by norm_num) (abs_le.mp hφ_hi).2
  obtain ⟨α₅, A15, hα5_gt1, hα5_lt, hA15_in, hA15_out, hA15_ann, hA15_open⟩ := hFar hδw0 hδ_far
  let α₆ : ℝ := τ + Q₃.α₁
  let r₇ : ℝ := r_horiz + (Q₃.r₁ + 2 * δ_w)
  have hα6_eq : α₆ = τ + Q₃.α₁ := rfl
  have hr7_eq : r₇ = r_horiz + (Q₃.r₁ + 2 * δ_w) := rfl
  have hα6_lt : α₆ + δ_w < 1 / 2 := by linarith [(abs_le.mp hτ_hi).2]
  have hr7_lt : r₇ < 1 + μ / 4 := by linarith
  -- Build S6, S7, S8, and A_top:
  obtain ⟨S6, hS6_in, hS6_out, hS6_bd⟩ :=
    cdx25B2_horiz_tube4D (α_start := α₅) (α_end := α₆) (ψ_start := 0) (ψ_end := φ)
      (r₀ := r_horiz) (δ_w := δ_w) (sgn_r := sgn_u) (by linarith) hδw0 hsgn_u
      (by linarith) (by linarith)
      (by simp only [abs_zero, max_eq_right (abs_nonneg φ)]; linarith)
      (by linarith) (by linarith)
  obtain ⟨S7, hS7_in, hS7_out, hS7_bd⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q₃ (α_start := α₆) (ψ₀ := φ) (r_start := r_horiz)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M3 hsgn_u
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨S8, hS8_in, hS8_out, hS8_bd⟩ :=
    cdx25B2_vert_tube4D s true (α₀ := τ) (ψ₀ := φ) (r_start := r₇) (r_end := r_flat)
      (δ_1 := δ_w) (δ_2 := δ_w) (sgn_α := sgn_u) (by linarith) hδw0 hδw0 hsgn_u
      (by rw [max_self]; linarith) (by rw [max_self]; linarith [(abs_le.mp hτ_hi).2])
      (by rw [max_self]; linarith) (by linarith) (by linarith)
  have hCos' : (σ / 8) ^ 2 / 2 < min (d / 4) ((1 / 4 : ℝ) * d / 4) := by
    rw [min_eq_right (by linarith)]; linarith
  obtain ⟨A_top, hTop_in, hTop_out, hTop_ann, hTop_open⟩ :=
    swMidJ2_topAdapter4D (d_ex := 1 / 4) hp sgn hμ0
      (hτ_hi.trans (by norm_num)) (hφ_hi.trans (by norm_num)) hd0 hd16 hσ0 hσ1
      (by norm_num) le_rfl hδdesc0 hδdesc16 hδw0 hδw_desc hrflat_lo
      (by rwa [hRbot_eq]) (by rwa [hRbot_eq]) hPhi hCos'
  have hcoord : ∀ {α ψ : ℝ} {v : Euc 2}, 0 < α → α < Real.pi → |ψ| ≤ 1 / 2 → ‖v‖ < 2 →
      Real.arccos (-(torusThickInvTheta (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) 0) = α ∧
      ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))‖ = ‖v‖ :=
    fun h1 h2 h3 h4 => let hc := swMidJ2_merTube_coords h1 h2 h3 h4; ⟨hc.2.2.2.1, hc.2.2.2.2.2⟩
  -- Join A15 ++ S6 in V56:
  let V56 := swMidJ2_torusOpenBox (α₅ - δ_w / 2) (α₅ + δ_w / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4)
  have hSep56 : Disjoint (A15.F '' cdx25B_openAnnulus) (S6.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z6, hz6, rfl⟩
    obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, _, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ := hS6_bd z6 hz6
    have hp6_abs : |p6| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc6 := hcoord (by linarith) (by linarith) hp6_abs (by linarith)
    rw [← hF6] at hc6
    rcases hA15_open _ hz1 with hα | hr
    · linarith [hc6.1]
    · linarith [hc6.2]
  have hSeam56 : ∀ q : attachingRegion, S6.F (handleToEuc4 q.1) ∈ V56 := fun q => by
    rw [hS6_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_horiz + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_horiz + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) ?_ (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A16, hA16_in, hA16_out, hA16_ann, hA16_open⟩ :=
    cdx25B2_join_annuli A15 S6 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA15_out q, hS6_in q]) hSep56 hSeam56
  -- Join A16 ++ S7 in V67:
  let V67 := swMidJ2_torusOpenBox (α₆ - δ_w / 2) (α₆ + δ_w / 2) (1 / 8) (1 + μ / 8) (r_horiz + 2 * δ_w)
  have hSep67 : Disjoint (A16.F '' cdx25B_openAnnulus) (S7.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z7, hz7, rfl⟩
    obtain ⟨a7, p7, v7, hp7, ⟨ha7_lo, ha7_hi, hr7_lo, hr7_hi, _⟩, hF7⟩ := hS7_bd z7 hz7
    have hp7_abs : |p7| ≤ 1 / 2 := by have := abs_add_le (p7 - φ) φ; rw [sub_add_cancel] at this; linarith
    have hc7 := hcoord (by linarith) (by linarith) hp7_abs (by linarith)
    rw [← hF7] at hc7
    rcases hA16_open hz1 with (hz15 | hzV56) | ⟨z6, hz6', hEq⟩
    · linarith [(hA15_ann _ hz15).2.1, hc7.1]
    · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV56
      linarith [haV_eq, hc7.1]
    · obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, hgt6, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ :=
        hS6_bd z6 ⟨hz6'.1, hz6'.2.1.le, hz6'.2.2⟩
      have hp6_abs : |p6| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc6 := hcoord (by linarith) (by linarith) hp6_abs (by linarith)
      rw [← hF6, hEq] at hc6; linarith [hgt6 hz6', hc6.1, hc7.1]
  have hSeam67 : ∀ q : attachingRegion, S7.F (handleToEuc4 q.1) ∈ V67 := fun q => by
    rw [hS7_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_horiz + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_horiz + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hψ_lt : |φ + δ_w * q.1.2.1 0| < 1 / 8 := by
      have h1 : |δ_w * q.1.2.1 0| ≤ δ_w := by rw [abs_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw0
      have := abs_add_le φ (δ_w * q.1.2.1 0); linarith
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) hψ_lt (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
  obtain ⟨A17, hA17_in, hA17_out, hA17_ann, hA17_open⟩ :=
    cdx25B2_join_annuli A16 S7 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA16_out q, hS6_out q, hS7_in q]) hSep67 hSeam67
  -- Join A17 ++ S8 in V78:
  let V78 := swMidJ2_torusOpenBox (τ - 2 * δ_w) (τ + 2 * δ_w) (1 / 8) (r₇ - δ_w) (1 + μ / 4)
  have hSep78 : Disjoint (A17.F '' cdx25B_openAnnulus) (S8.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z8, hz8, rfl⟩
    obtain ⟨a8, p8, v8, ha8, hp8, hr8_lo, hr8_hi, _, hF8⟩ := hS8_bd z8 hz8
    rw [max_self] at ha8 hp8
    have hp8_abs : |p8| ≤ 1 / 2 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
    have hc8 := hcoord (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
      hp8_abs (by linarith)
    rw [← hF8] at hc8
    rcases hA17_open hz1 with (hz16 | hzV67) | ⟨z7, hz7', hEq⟩
    · rcases hA16_ann hz16 with (hz15 | hzV56) | ⟨z6, hz6', hEq⟩
      · linarith [(hA15_ann _ hz15).2.1, hc8.1, (abs_le.mp ha8).2, (abs_le.mp hτ_hi).2]
      · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV56
        linarith [haV_eq, hc8.1, (abs_le.mp ha8).2, (abs_le.mp hτ_hi).2]
      · obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, _, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ := hS6_bd z6 hz6'
        have hp6_abs : |p6| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hc6 := hcoord (by linarith) (by linarith) hp6_abs (by linarith)
        rw [← hF6, hEq] at hc6; linarith [hc6.2, hc8.2]
    · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV67
      linarith [hvV_eq, hc8.2]
    · obtain ⟨a7, p7, v7, hp7, ⟨ha7_lo, ha7_hi, hr7_lo, hr7_hi, hlt7⟩, hF7⟩ :=
        hS7_bd z7 ⟨hz7'.1, hz7'.2.1.le, hz7'.2.2⟩
      have hp7_abs : |p7| ≤ 1 / 2 := by have := abs_add_le (p7 - φ) φ; rw [sub_add_cancel] at this; linarith
      have hc7 := hcoord (by linarith) (by linarith) hp7_abs (by linarith)
      rw [← hF7, hEq] at hc7; linarith [hlt7 hz7', hc7.2, hc8.2]
  have hSeam78 : ∀ q : attachingRegion, S8.F (handleToEuc4 q.1) ∈ V78 := fun q => by
    rw [hS8_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r₇ • q.1.1.1‖ = r₇ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hψ_lt : |φ + δ_w * q.1.2.1 0| < 1 / 8 := by
      have h1 : |δ_w * q.1.2.1 0| ≤ δ_w := by rw [abs_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw0
      have := abs_add_le φ (δ_w * q.1.2.1 0); linarith
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith [(abs_le.mp hτ_hi).2])
      (by norm_num) (by linarith) (by linarith [(abs_le.mp hterm).1]) (by linarith [(abs_le.mp hterm).2])
      hψ_lt (by rw [hrn]; linarith) (by rw [hrn]; exact hr7_lt)
  obtain ⟨A_st, hSt_in, hSt_out, hSt_ann, hSt_open⟩ :=
    cdx25B2_join_annuli A17 S8 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by
        rw [hA17_out q, hS7_out q, hS8_in q]
        dsimp only [α₆, r₇]
        refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ rfl)
        ext i; fin_cases i
        · change (τ + Q₃.α₁) - Q₃.α₁ + sgn_u * δ_w * q.1.2.1 1 = τ + sgn_u * δ_w * q.1.2.1 1; ring
        · rfl) hSep78 hSeam78
  -- Classify `A17`:
  have hA17_class : ∀ z ∈ A17.F '' cdx25B_annulus,
      (z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
       z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
       z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
      ‖torusThickInvV z‖ ≤ 1 + μ / 4 := by
    intro z hz
    rcases hA17_ann hz with (hz16 | hzV67) | ⟨z7, hz7', rfl⟩
    · rcases hA16_ann hz16 with (hz15 | hzV56) | ⟨z6, hz6', rfl⟩
      · obtain ⟨hbox, _, hrv⟩ := hA15_ann z hz15
        exact ⟨hbox.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr), hrv⟩
      · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, _, hv_eq, hEq⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV56
        exact ⟨Or.inr (Or.inl (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
          (by linarith) (by linarith) hpV.le (by linarith) hr2.le)), by rw [hv_eq]; exact hr2.le⟩
      · obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, _, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ := hS6_bd z6 hz6'
        have hp6_abs : |p6| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hc6 := hcoord (by linarith) (by linarith) (by linarith) (by linarith)
        rw [hF6]
        refine ⟨?_, by rw [hc6.2]; linarith⟩
        by_cases hhalf : a6 ≤ 1 / 2
        · exact Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) hhalf hp6_abs (by linarith) (by linarith))
        · exact Or.inr (Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hp6_abs (by linarith) (by linarith)))
    · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, _, hv_eq, hEq⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV67
      exact ⟨Or.inl (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
        (by linarith) (by linarith) hpV.le hr1.le (by linarith)), by rw [hv_eq]; linarith⟩
    · obtain ⟨a7, p7, v7, hp7, ⟨ha7_lo, ha7_hi, hr7_lo, hr7_hi, _⟩, hF7⟩ := hS7_bd z7 hz7'
      have hp7_abs : |p7| ≤ 1 / 8 := by have := abs_add_le (p7 - φ) φ; rw [sub_add_cancel] at this; linarith
      have hc7 := hcoord (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hF7]
      exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hp7_abs (by linarith) (by linarith)),
        by rw [hc7.2]; linarith⟩
  -- Join `A_st ++ A_top` inside `V_join`:
  let V_join : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0)
  have hSep_top : Disjoint (A_st.F '' cdx25B_openAnnulus) (A_top.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    have htop := (hTop_ann z hz2).2
    rcases hSt_open hz1 with (hz17 | hzV78) | ⟨z8, hz8', rfl⟩
    · linarith [(hA17_class z hz17).2]
    · obtain ⟨_, _, _, _, _, _, _, hr2, _, hv_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith [(abs_le.mp hτ_hi).2]) hzV78
      linarith [hv_eq]
    · obtain ⟨a8, p8, v8, ha8, hp8, hr8_lo, hr8_hi, hlt8, hF8⟩ := hS8_bd z8 ⟨hz8'.1, hz8'.2.1.le, hz8'.2.2⟩
      rw [max_self] at ha8 hp8
      have hp8_abs : |p8| ≤ 1 / 2 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
      have hc8 := hcoord (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
        hp8_abs (by linarith)
      rw [hF8] at htop; rw [hc8.2] at htop; linarith [hlt8 hz8']
  have hSeam_top : ∀ q : attachingRegion, A_top.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    rw [hTop_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδw0]
      exact (mul_le_of_le_one_right hδw0.le hw1_abs).trans_lt hδw_desc
    have hψ_lt : |(φ + δ_w * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]
      exact (mul_le_of_le_one_right hδw0.le hw0_abs).trans_lt hδw_desc
    have hα_abs : |τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + δ_w * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + δ_w * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hiso : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 :=
      (s31cCircleIso_norm false s 1 q.1.1.1).trans (mem_sphere_zero_iff_norm.mp q.2)
    have htop2 : 1 + ε_s - (1 + d) * ε_t0 ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hiso hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) (by linarith) hrflat_lt_top htop2
  have hMatch_top : ∀ q : attachingRegion,
      A_st.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_top.F (handleToEuc4 q.1) := fun q => by
    rw [hSt_out q, hS8_out q, hTop_in q]
    simp only [↓reduceIte, s31cCircleIso_one, Bool.false_eq_true]
    refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ rfl)
    ext i; fin_cases i
    · change τ + -(childBWireSgnVal sgn) * δ_w * q.1.2.1 1 = τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1; ring
    · rfl
  obtain ⟨T, hTin, hTout, hTann, hTopen⟩ :=
    cdx25B2_join_annuli A_st A_top (childBWire_descentOpenBox_isOpen _ _ _ _ _) hMatch_top hSep_top hSeam_top
  have hBand_mono : ∀ {a' b' : ℝ}, 1 + μ / 4 ≤ a' → b' ≤ 1 + ε_s - ε_t0 →
      cdxUltra25_radialDescentBand τ φ δ_desc a' b' ⊆
        cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) :=
    fun ha hb z ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ => ⟨α, ψ, v, h1, h2, ha.trans h3, h4.trans hb, h5⟩
  have hTop_lt_sh : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
  have hSt_class : ∀ z ∈ A_st.F '' cdx25B_annulus,
      (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end := by
    intro z hz
    rcases hSt_ann hz with (hz17 | hzV78) | ⟨z8, hz8', rfl⟩
    · exact Or.inr (hA17_class z hz17).1
    · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, _, _, hEq⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith [(abs_le.mp hτ_hi).2]) hzV78
      exact Or.inr (Or.inl (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
        (by linarith) (by linarith [(abs_le.mp hτ_hi).2]) hpV.le (by linarith) hr2.le))
    · obtain ⟨a8, p8, v8, ha8, hp8, hr8_lo, hr8_hi, _, hF8⟩ := hS8_bd z8 hz8'
      rw [max_self] at ha8 hp8; rw [hF8]
      by_cases hr : 1 + μ / 4 ≤ ‖v8‖
      · left
        have hp8_abs : |p8| ≤ 1 / 2 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
        have hc8 := hcoord (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
          hp8_abs (by linarith)
        have hRbot_ge1 : ε_t0 ≤ ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
        exact ⟨⟨a8, p8, v8, by linarith, by linarith, hr, by linarith, by rw [s31cMerTubeChart4D_apply]; rfl⟩,
          by rw [hc8.2]; linarith⟩
      · have hp8_abs : |p8| ≤ 1 / 8 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
        exact Or.inr (Or.inl (swMidJ2_mem_torusBox4D_of_merTube
          (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
          hp8_abs (by linarith) (by linarith)))
  refine ⟨T, fun q => (hTin q).trans ((hSt_in q).trans ((hA17_in q).trans ((hA16_in q).trans (hA15_in q)))),
    fun q => (hTout q).trans (hTop_out q), ?_, ?_⟩
  · intro z hz
    rcases hTann hz with (hzSt | hzV) | hzTop
    · rcases hSt_class z hzSt with ⟨h1, _⟩ | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · exact Or.inl (hBand_mono le_rfl hTop_lt_sh (childBWire_descentOpenBox_subset hzV).1)
    · exact Or.inl (hBand_mono (by linarith) le_rfl (hTop_ann z hzTop).1)
  · intro z hz
    rcases hTopen hz with (hzSt | hzV) | hzTop
    · rcases hSt_class z hzSt with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · left
      obtain ⟨hb, _, hhi⟩ := childBWire_descentOpenBox_subset hzV
      exact ⟨hBand_mono le_rfl hTop_lt_sh hb, hhi⟩
    · rcases hTop_open z hzTop with hlt | hpol
      · exact Or.inl ⟨hBand_mono (by linarith) le_rfl
          (hTop_ann z (Set.image_mono (fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩) hzTop)).1, hlt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rwa [hRbot_eq] at hpol))))

private lemma swMidJ2_torusMap_openDom_and_norm (α ψ : ℝ) {v : Euc 2} (hv2 : ‖v‖ < 2) :
    torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v ∈ torusThickOpenDom ∧
    ‖torusThickInvV (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v)‖ = ‖v‖ := by
  have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv2
  have hI := torusThickInv_leftInverse_open h1 h2 (hv 0) (hv 1)
  exact ⟨hI.2.2.2, by rw [hI.2.2.1]⟩

/-- **Complete Wide-Twisted Stage-1 Torus Middle Connector (`swMidJ2_wide_torus_connector4D`)**:
Post-composes `swMidJ2_torus_connector4D` with `cdxUltra25_radialTaperTwist (π/2 + 1/8) (1 + μ/4) (1 + μ/2)`
via `cdx25B2_postcomp_regular`, keeping the bottom seam & all three low-radius torus boxes **fixed pointwise**
while matching `cdxUltra25_widePinchedA` (i.e. `cdx25p1_nativeExit`) at the top boundary and collar! -/
theorem swMidJ2_wide_torus_connector4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam α_exit r_end δ_w_max : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 32)
    (hφ_hi : |φ| ≤ 1 / 64)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hα_lo : (5 / 2 : ℝ) ≤ α_exit) (hα_hi : α_exit < Real.pi - 1 / 16)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδwmax0 : 0 < δ_w_max) :
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    let tw : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
    ∃ δ_w_lim : ℝ, 0 < δ_w_lim ∧ δ_w_lim ≤ δ_w_max ∧ δ_w_lim < δ_desc ∧ δ_w_lim ≤ e_seam / 8 ∧
      ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_w_lim →
        ∃ T_tw : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            T_tw.F (handleToEuc4 q.1) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1,
                 r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            T_tw.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
                  q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
          (∀ z ∈ T_tw.F '' cdx25B_annulus,
            z ∈ tw '' cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
          (∀ z ∈ T_tw.F '' cdx25B_openAnnulus,
            z ∈ tw '' cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end ∨
            ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
              z = cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
                  (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot tw
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  have hRbot_le : R_bot ≤ 2 := by dsimp only [R_bot]; linarith
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hp.hεt0_le, hp.hεt1_le]
  have hprod : ε_t0 * R_bot ≤ ε_s / 8 := by
    have h1 := mul_le_mul hεt0_le hRbot_le (by dsimp only [R_bot]; positivity) (by linarith [hp.hεs0])
    linarith
  have hgap : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by linarith [hp.hεs0]
  have hlo0 : (0 : ℝ) ≤ 1 + μ / 4 := by linarith
  have hlohi : (1 + μ / 4 : ℝ) < 1 + μ / 2 := by linarith
  have hsh_hi : ∀ {u : Euc 2} {R θ₀ θ₁ : ℝ}, ‖u‖ = 1 → 0 ≤ R → R ≤ R_bot →
      1 + μ / 2 ≤ ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap (rotAngle2D θ₀ torusAntiE0) u (R • rotAngle2D θ₁ torusAntiE0)))‖ := by
    intro u R θ₀ θ₁ hu hR0 hRle
    rw [childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hu hR0 (by dsimp only [R_bot] at hRle; linarith)]
    have hiso : ‖s31cCircleIso false s 1 u‖ = 1 := (s31cCircleIso_norm false s 1 u).trans hu
    have hrad_ge : 1 + μ / 2 ≤ 1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      have h1 : R * Real.cos θ₁ ≤ R_bot := by nlinarith only [Real.cos_le_one θ₁, hR0, hRle]
      have h2 : ε_t0 * R * Real.cos θ₁ ≤ ε_t0 * R_bot := by nlinarith only [h1, hp.hεt0_pos]
      linarith
    have hrad_lt2 : 1 + ε_s - ε_t0 * R * Real.cos θ₁ < 2 := by
      have h1 : -R_bot ≤ R * Real.cos θ₁ := by nlinarith only [Real.neg_one_le_cos θ₁, hR0, hRle]
      have h2 : -(ε_t0 * R_bot) ≤ ε_t0 * R * Real.cos θ₁ := by nlinarith only [h1, hp.hεt0_pos]
      linarith [hp.hεs_le]
    have hv_norm : ‖(1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u‖ =
        1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hiso, mul_one]
    rw [s31cMerTubeChart4D_apply]
    have hinv := (swMidJ2_torusMap_openDom_and_norm _ _ (by rw [hv_norm]; exact hrad_lt2)).2
    rw [hinv, hv_norm]; exact hrad_ge
  obtain ⟨δ_w_lim, hδlim0, hδmax, hδdesc, hδe, hRaw⟩ :=
    swMidJ2_torus_connector4D hp sgn hμ0 hμ_le hτm0 hτm64 hτ_lo hτ_hi hφ_hi hd0 hd16
      hσ0 hσ1 hδdesc0 hδdesc_le hAng hPhi hCos he0 he_hi hα_lo hα_hi hr_lo hr_hi hδwmax0
  refine ⟨δ_w_lim, hδlim0, hδmax, hδdesc, hδe, ?_⟩
  intro δ_w hδw0 hδw_le
  obtain ⟨T, hTin, hTout, hTann, hTopen⟩ := hRaw hδw0 hδw_le
  have hBox_dom_id : ∀ {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4},
      r_hi ≤ 1 + μ / 4 → z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi →
      z ∈ torusThickOpenDom ∧ tw z = z := by
    intro α_lo α_hi ψ_lim r_lo r_hi z hrhi hz
    rw [cdx25B2_torusBox4D_mem_iff] at hz
    rcases hz with ⟨α, ψ, v, _, _, _, _, hvr, rfl⟩
    have hI := swMidJ2_torusMap_openDom_and_norm α ψ (by linarith : ‖v‖ < 2)
    exact ⟨hI.1, cdxUltra25_radialTaperTwist_eq_id _ hlo0 hlohi (by rw [hI.2]; linarith)⟩
  have hSub_dom : T.F '' cdx25B_annulus ⊆ torusThickOpenDom := by
    intro z hz
    rcases hTann z hz with hband | h1 | h2 | h3
    · rcases hband with ⟨α, ψ, v, _, _, _, hrhi, rfl⟩
      exact (swMidJ2_torusMap_openDom_and_norm α ψ
        (by linarith [hp.hεs_le, hp.hεt0_pos] : ‖v‖ < 2)).1
    · exact (hBox_dom_id le_rfl h1).1
    · exact (hBox_dom_id le_rfl h2).1
    · exact (hBox_dom_id (by linarith) h3).1
  let T_tw : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular T isOpen_torusThickOpenDom
      (contMDiffOn_iff_contDiffOn.mpr
        (cdxUltra25_radialTaperTwist_smooth (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)))
      (fun p hp_dom => by
        simpa [chartAt, Function.comp_def] using
          cdxUltra25_radialTaperTwist_bijective_fderiv (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) hp_dom)
      (cdxUltra25_radialTaperTwist_leftInverse (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)).injective.injOn
      hSub_dom
  refine ⟨T_tw, ?_, ?_, ?_, ?_⟩
  · intro q
    change tw (T.F (handleToEuc4 q.1)) = _
    rw [hTin q, s31cMerTubeChart4D_apply]
    have hrn : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact cdxUltra25_radialTaperTwist_eq_id _ hlo0 hlohi
      (by rw [(swMidJ2_torusMap_openDom_and_norm _ _ (by rw [hrn]; linarith : ‖r_end • q.1.1.1‖ < 2)).2, hrn]; linarith)
  · intro q
    change tw (T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hTout q]
    exact cdxUltra25_radialTaperTwist_eq_wide _ hlo0 hlohi
      (hsh_hi (mem_sphere_zero_iff_norm.mp q.2) (by linarith) (by dsimp only [R_bot]; linarith))
  · rintro _ ⟨x, hx, rfl⟩
    change tw (T.F x) ∈ _
    rcases hTann (T.F x) ⟨x, hx, rfl⟩ with hband | h1 | h2 | h3
    · exact Or.inl ⟨T.F x, hband, rfl⟩
    · rw [(hBox_dom_id le_rfl h1).2]; exact Or.inr (Or.inl h1)
    · rw [(hBox_dom_id le_rfl h2).2]; exact Or.inr (Or.inr (Or.inl h2))
    · rw [(hBox_dom_id (by linarith) h3).2]; exact Or.inr (Or.inr (Or.inr h3))
  · rintro _ ⟨x, hx, rfl⟩
    change tw (T.F x) ∈ _
    rcases hTopen (T.F x) ⟨x, hx, rfl⟩ with ⟨hband, hlt⟩ | h1 | h2 | h3 | ⟨u, w, R, hu, hw, hRlo, hRhi, hEq⟩
    · rcases hband with ⟨α, ψ, v, h1, h2, h3, h4, hT_eq⟩
      have hI := (swMidJ2_torusMap_openDom_and_norm α ψ
        (by linarith [hp.hεs_le, hp.hεt0_pos] : ‖v‖ < 2)).2
      rw [hT_eq, hI] at hlt
      exact Or.inl ⟨T.F x, ⟨α, ψ, v, h1, h2, h3, hlt.le, hT_eq⟩, rfl⟩
    · rw [(hBox_dom_id le_rfl h1).2]; exact Or.inr (Or.inl h1)
    · rw [(hBox_dom_id le_rfl h2).2]; exact Or.inr (Or.inr (Or.inl h2))
    · rw [(hBox_dom_id (by linarith) h3).2]; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · rw [hEq]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨u, w, R, hu, hw, hRlo, hRhi, ?_⟩)))
      exact cdxUltra25_radialTaperTwist_eq_wide _ hlo0 hlohi (hsh_hi hu (by linarith) hRhi)

end TorusStaircaseConnector

#print axioms Poincare4DModern.Core.swMidJ2_torus_connector4D
#print axioms Poincare4DModern.Core.swMidJ2_wide_torus_connector4D

end Poincare4DModern.Core
