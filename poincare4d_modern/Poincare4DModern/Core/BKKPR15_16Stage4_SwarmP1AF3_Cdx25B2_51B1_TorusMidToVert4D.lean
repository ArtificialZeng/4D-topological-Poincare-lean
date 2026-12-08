import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A2_Torus3DCornerTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50C_TorusOpenBox4D

/-! Middle-to-vertical torus leg assembly in `Euc4` (`Cdx25B2_51B1_TorusMidToVert4D`):
joins `Corner 3 (upToLeft) → Horiz Leg (-α, ψ: 0 → φ_star) → Corner 4 (leftToUp) →
Vert Leg (+r, doIso = true)` inside tiny open coordinate rooms (`50C`), delivering ONE
`T_mid : Cdx25B2RegularAnnulus Euc4` from `(2 - Q₂.α₁, 0, r_3)` up to `(τ_star, φ_star, r_bot)`
with `r_3 ≤ ‖v‖ ≤ r_bot` (`‖v‖ < r_bot` on `openAnnulus`) and exact containment in
`L_far ∪ L_horiz ∪ radialDescentBand`. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Middle-to-Vertical Torus Leg (`cdx25B2_torus_midToVert_euc4`)**:
joins `Corner 3 (.upToLeft) → Horiz Leg (-α) → Corner 4 (.leftToUp) → Vert Leg (+r, doIso = true)`
in `Euc4`, returning `(r_3, δ_h, T_mid)` ready to connect to `T_low` (`51A`) at `‖u‖ = 1`
and `G_flat` (`50B2`) at `‖u‖ = 3/2`. -/
theorem cdx25B2_torus_midToVert_euc4
    {s_star τ_star φ_star τm μ L_q₂ r_bot δ_v sgn_u : ℝ}
    (hsgn : |sgn_u| = 1)
    (hτm0 : 0 < τm) (hτm_le : τm ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τm < τ_star) (hτ_hi : τ_star ≤ 1 / 16)
    (hφ_le : |φ_star| ≤ 1 / 16)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ 1 / 16)
    (Q₂ : Cdx25B2QuarterTurnData L_q₂) (hLq2_le : L_q₂ ≤ min (μ / 64) (1 / 64))
    (hrbot_lo : 1 + μ / 2 < r_bot) (hrbot_hi : r_bot < 5 / 4)
    (hδv0 : 0 < δ_v) (hδv_le : δ_v ≤ τm / 64) :
    let α_3 : ℝ := 2 - Q₂.α₁
    ∃ (r_3 δ_h : ℝ) (T_mid : Cdx25B2RegularAnnulus Euc4),
      1 + μ / 8 < r_3 ∧ r_3 < 1 + (3 / 16 : ℝ) * μ ∧
      0 < δ_h ∧ δ_h ≤ min (1 / 64) (min (μ / 64) (Q₂.α₁ / 4)) ∧
      (∀ q : attachingRegion, T_mid.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_3 + sgn_u * δ_h * q.1.2.1 1, δ_h * q.1.2.1 0], r_3 • q.1.1.1))) ∧
      (∀ q : attachingRegion, T_mid.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![τ_star + sgn_u * δ_v * q.1.2.1 1, φ_star + δ_v * q.1.2.1 0],
           r_bot • rotAngle2D s_star (s2bPinch2D q.1.1.1)))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        τm / 2 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ r_3 ≤ ‖v‖ ∧ ‖v‖ ≤ r_bot ∧
        (z ∈ cdx25B_openAnnulus → ‖v‖ < r_bot) ∧
        T_mid.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
        ((1 / 4 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
         (τm / 2 ≤ α ∧ α ≤ 1 / 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
         (|α - τ_star| ≤ τm / 64 ∧ |ψ - φ_star| ≤ τm / 64 ∧ 1 + μ / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ r_bot))) := by
  intro α_3
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hminφ : -(1 / 16 : ℝ) ≤ min 0 φ_star := le_min (by norm_num) (abs_le.mp hφ_le).1
  have hmaxφ : max 0 φ_star ≤ 1 / 16 := max_le (by norm_num) (abs_le.mp hφ_le).2
  have hLq2_μ : L_q₂ ≤ μ / 64 := hLq2_le.trans (min_le_left _ _)
  have hLq2_64 : L_q₂ ≤ 1 / 64 := hLq2_le.trans (min_le_right _ _)
  let L_q₃ : ℝ := min (μ / 32) (1 / 32)
  let L_q₄ : ℝ := min (μ / 32) (τm / 256)
  have hLq3_0 : 0 < L_q₃ := lt_min (by positivity) (by norm_num)
  have hLq4_0 : 0 < L_q₄ := lt_min (by positivity) (by positivity)
  have hLq3_μ : L_q₃ ≤ μ / 32 := min_le_left _ _
  have hLq3_32 : L_q₃ ≤ 1 / 32 := min_le_right _ _
  have hLq4_μ : L_q₄ ≤ μ / 32 := min_le_left _ _
  have hLq4_τ : L_q₄ ≤ τm / 256 := min_le_right _ _
  obtain ⟨Q₃⟩ := cdx25B2_exists_quarterTurnData hLq3_0
  obtain ⟨Q₄⟩ := cdx25B2_exists_quarterTurnData hLq4_0
  have hMq3_0 : 0 < Q₃.M_q := Q₃.hMq
  have hMq4_0 : 0 < Q₄.M_q := Q₄.hMq
  let r_h : ℝ := 1 + (3 / 16 : ℝ) * μ
  let r_3 : ℝ := r_h - Q₃.α₁
  let α_4 : ℝ := τ_star + Q₄.α₁
  let δ_h : ℝ := min (1 / 64) (min (μ / 128) (min (Q₂.α₁ / 4) (min (Q₃.α₁ / 4)
    (min (Q₄.α₁ / 4) (min (1 / (4 * Q₃.M_q)) (min (1 / (4 * Q₄.M_q)) (τm / 128)))))))
  have hδh0 : 0 < δ_h := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by linarith [Q₂.hα1_pos])
    (lt_min (by linarith [Q₃.hα1_pos]) (lt_min (by linarith [Q₄.hα1_pos])
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  have hδh_64 : δ_h ≤ 1 / 64 := min_le_left _ _
  have hδh_μ : δ_h ≤ μ / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hδh_Q2 : δ_h ≤ Q₂.α₁ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδh_Q3 : δ_h ≤ Q₃.α₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδh_Q4 : δ_h ≤ Q₄.α₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδh_M3 : δ_h ≤ 1 / (4 * Q₃.M_q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδh_M4 : δ_h ≤ 1 / (4 * Q₄.M_q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδh_τ : δ_h ≤ τm / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  let α_3_out : ℝ := α_3 - (Q₃.r₁ + 2 * δ_h)
  let r_4_out : ℝ := r_h + (Q₄.r₁ + 2 * δ_h)
  have hr3_lo : 1 + μ / 8 < r_3 := by dsimp [r_3, r_h]; linarith [Q₃.hα1_le]
  have hr3_hi : r_3 < 1 + (3 / 16 : ℝ) * μ := by dsimp [r_3, r_h]; linarith [Q₃.hα1_pos]
  have hr4out_lt : r_4_out < 1 + μ / 4 := by dsimp [r_4_out, r_h]; linarith [Q₄.hr1_le]
  have hα3out_gt : α_4 < α_3_out := by
    dsimp [α_3_out, α_3, α_4]; linarith [Q₂.hα1_le, Q₃.hr1_le, Q₄.hα1_le]
  -- Piece 1: Corner 3 (`upToLeft`)
  obtain ⟨C₃, hC3_in, hC3_out, hC3_bd⟩ :=
    cdx25B2_corner_tube4D .upToLeft Q₃ (α_start := α_3) (ψ₀ := 0) (r_start := r_3)
      hδh0 hδh_M3 hsgn (by rw [abs_zero, zero_add]; linarith)
      (by dsimp [α_3]; linarith [Q₂.hα1_le]) (by dsimp [α_3]; linarith [Q₂.hα1_pos])
      (by linarith) (by linarith)
  -- Piece 2: Horiz Leg (`-α` from `α_3_out` to `α_4`, shifting `ψ : 0 → φ_star`)
  obtain ⟨H, hH_in, hH_out, hH_bd⟩ :=
    cdx25B2_horiz_tube4D (α_start := α_3_out) (α_end := α_4) (ψ_start := 0) (ψ_end := φ_star)
      (r₀ := r_h) (δ_w := δ_h) (sgn_r := sgn_u) hα3out_gt hδh0 hsgn
      (by dsimp [α_4]; linarith [Q₄.hα1_pos]) (by dsimp [α_3_out, α_3]; linarith [Q₂.hα1_pos, Q₃.hr1_nonneg])
      (by rw [abs_zero, max_eq_right (abs_nonneg φ_star)]; linarith)
      (by dsimp [r_h]; linarith) (by dsimp [r_h]; linarith)
  -- Piece 3: Corner 4 (`leftToUp` at `α_4`, `r_h`, `ψ₀ = φ_star`)
  obtain ⟨C₄, hC4_in, hC4_out, hC4_bd⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q₄ (α_start := α_4) (ψ₀ := φ_star) (r_start := r_h)
      hδh0 hδh_M4 hsgn (by linarith)
      (by dsimp [α_4]; linarith [Q₄.hα1_pos]) (by dsimp [α_4]; linarith [Q₄.hα1_le])
      (by dsimp [r_h]; linarith) (by dsimp [r_h]; linarith)
  -- Piece 4: Vert Leg (`+r` from `r_4_out` to `r_bot`, `doIso = true`)
  have hmaxδ : max δ_h δ_v ≤ τm / 64 := max_le (by linarith) hδv_le
  obtain ⟨V, hV_in, hV_out, hV_bd⟩ :=
    cdx25B2_vert_tube4D s_star true (α₀ := τ_star) (ψ₀ := φ_star) (r_start := r_4_out) (r_end := r_bot)
      (δ_1 := δ_h) (δ_2 := δ_v) (sgn_α := sgn_u)
      (by linarith) hδh0 hδv0 hsgn
      (by linarith) (by linarith) (by linarith) (by dsimp [r_4_out, r_h]; linarith [Q₄.hr1_nonneg]) (by linarith)
  -- Join 1: `C₃ + H` in `V_a`
  let V_a := cdx25B2_torusOpenBox (α_3_out - δ_h / 2) (α_3_out + δ_h / 2)
    (-2 * δ_h) (2 * δ_h) (r_h - (3 / 2 : ℝ) * δ_h) (r_h + (3 / 2 : ℝ) * δ_h)
  have hSeamA : ∀ q : attachingRegion,
      C₃.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = H.F (handleToEuc4 q.1) := fun q => by
    rw [hC3_out q, hH_in q]; simp only [zero_add, α_3_out, r_3, sub_add_cancel]
  have hSepA : Disjoint (C₃.F '' cdx25B_openAnnulus) (H.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, hψ1, ⟨_, hα1hi, _, hr1hi, hα1open⟩, hF1⟩ :=
      hC3_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α₂, ψ₂, v₂, hα2lo, hα2hi, _, hψ2lo, hψ2hi, _, hr2hi, hF2⟩ := hH_bd z₂ hz₂
    have hψ2 : |ψ₂| < 1 / 2 := abs_lt.mpr ⟨by linarith [hminφ], by linarith [hmaxφ]⟩
    have hc := cdx25B2_merChart_eq_coords
      (by dsimp [α_3] at hα1open; linarith [hα1open hz₁, Q₂.hα1_le, Q₃.hr1_le])
      (by dsimp [α_3] at hα1hi; linarith [Q₂.hα1_pos])
      (by rw [sub_zero] at hψ1; linarith) (by linarith)
      (by dsimp [α_4] at hα2lo; linarith [Q₄.hα1_pos])
      (by dsimp [α_3_out, α_3] at hα2hi; linarith [Q₂.hα1_pos, Q₃.hr1_nonneg])
      hψ2 (by dsimp [r_h] at hr2hi; linarith) (hF1.symm.trans (hEq.symm.trans hF2))
    have hgt := hα1open hz₁; dsimp [α_3_out] at hα2hi; linarith [hc.1]
  have hRoomA : ∀ q : attachingRegion, H.F (handleToEuc4 q.1) ∈ V_a := fun q => by
    rw [hH_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab : |sgn_u * δ_h * q.1.2.1 1| ≤ δ_h := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδh0]; exact mul_le_of_le_one_right hδh0.le hw1
    have hrn : ‖(r_h + sgn_u * δ_h * q.1.2.1 1) • q.1.1.1‖ = r_h + sgn_u * δ_h * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_h]; linarith [(abs_le.mp hab).1]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdx25B2_mem_torusOpenBox
      (by dsimp [α_3_out, α_3]; linarith [Q₂.hα1_le, Q₃.hr1_le])
      (by dsimp [α_3_out, α_3]; linarith [Q₂.hα1_pos, Q₃.hr1_nonneg])
      (by rw [zero_add, abs_mul, abs_of_pos hδh0]; linarith [mul_le_of_le_one_right hδh0.le hw0])
      (by rw [hrn]; dsimp [r_h]; linarith [(abs_le.mp hab).2])
      (by linarith) (by linarith) (by rw [zero_add]; nlinarith [(abs_le.mp hw0).1])
      (by rw [zero_add]; nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; linarith [(abs_le.mp hab).1]) (by rw [hrn]; linarith [(abs_le.mp hab).2])
  obtain ⟨M₁, hM1_in, hM1_out, hM1_sub, hM1_open⟩ :=
    cdx25B2_join_annuli C₃ H (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeamA hSepA hRoomA
  -- Helper extracting coordinates of `M₁` (`r_3 ≤ r < 1 + μ/4`, either `r ≤ r_h + (3/2)*δ_h` or `1 ≤ α`)
  have hM1_eval : ∀ y ∈ M₁.F '' cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
      α_4 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ r_3 ≤ ‖v‖ ∧ (‖v‖ ≤ r_h + (3 / 2 : ℝ) * δ_h ∨ 1 ≤ α) ∧
      ‖v‖ < 1 + μ / 4 ∧ y = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    rintro y hy
    rcases hM1_sub hy with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₂, hz₂, rfl⟩
    · obtain ⟨α, ψ, v, hψ, ⟨hαlo, hαhi, hrlo, hrhi, _⟩, hF⟩ := hC3_bd z₁ hz₁
      exact ⟨α, ψ, v, by dsimp [α_3_out] at hα3out_gt; linarith,
        by dsimp [α_3] at hαhi; linarith, by rw [sub_zero] at hψ; linarith,
        hrlo, Or.inr (by dsimp [α_3] at hαlo; linarith [Q₂.hα1_le, Q₃.hr1_le]),
        by dsimp [r_3, r_h] at hrhi; linarith [Q₃.hα1_pos], hF⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      exact ⟨α, ψ, v, by dsimp [α_3_out, α_3, α_4] at ha1 ⊢; linarith [Q₂.hα1_le, Q₃.hr1_le, Q₄.hα1_le],
        by dsimp [α_3_out, α_3] at ha2; linarith [Q₂.hα1_pos, Q₃.hr1_nonneg],
        abs_le.mpr ⟨by linarith, by linarith⟩, by dsimp [r_3]; linarith [hδh_Q3], Or.inl hr2.le,
        by dsimp [r_h] at hr2; linarith, hF⟩
    · obtain ⟨α, ψ, v, ha1, ha2, _, hp1, hp2, hr1, hr2, hF⟩ := hH_bd z₂ hz₂
      have hψ_le : |ψ| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hminφ], by linarith [hmaxφ]⟩
      exact ⟨α, ψ, v, ha1, by dsimp [α_3_out, α_3] at ha2; linarith [Q₂.hα1_pos, Q₃.hr1_nonneg],
        hψ_le, by dsimp [r_3]; linarith [hδh_Q3], Or.inl (by linarith),
        by dsimp [r_h] at hr2; linarith, hF⟩
  -- Join 2: `M₁ + C₄` in `V_b`
  let V_b := cdx25B2_torusOpenBox (α_4 - δ_h / 2) (α_4 + δ_h / 2)
    (φ_star - 2 * δ_h) (φ_star + 2 * δ_h) (r_h - (3 / 2 : ℝ) * δ_h) (r_h + (3 / 2 : ℝ) * δ_h)
  have hSeamB : ∀ q : attachingRegion,
      M₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = C₄.F (handleToEuc4 q.1) := fun q => by
    rw [hM1_out q, hH_out q, hC4_in q]
  have hSepB : Disjoint (M₁.F '' cdx25B_openAnnulus) (C₄.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hψ2, ⟨hα2lo, hα2hi, _, hr2hi, _⟩, hF2⟩ := hC4_bd z₂ hz₂
    have hi2 := cdx25B2_merChart_eval_inv (α := α₂) (ψ := ψ₂) (v := v₂)
      (by dsimp [α_4] at hα2lo; linarith [Q₄.hα1_pos]) (by dsimp [α_4] at hα2hi; linarith [Q₄.hα1_le])
      (by have := abs_add_le (ψ₂ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
      (by dsimp [r_4_out] at hr4out_lt; linarith)
    have hα2_le : cdx25B2_torusAlpha (C₄.F z₂) ≤ α_4 := by rw [hF2, hi2.2.2.2.1]; exact hα2hi
    rcases hM1_open ⟨z₁, hz₁, rfl⟩ with (⟨w₁, hw₁, hE1⟩ | hV) | ⟨w₂, hw₂, hE2⟩
    · obtain ⟨α₁, ψ₁, v₁, hψ1, ⟨hα1lo, hα1hi, _, hr1hi, _⟩, hF1⟩ := hC3_bd w₁ hw₁
      have hi1 := cdx25B2_merChart_eval_inv (α := α₁) (ψ := ψ₁) (v := v₁)
        (by dsimp [α_3_out] at hα3out_gt; dsimp [α_4] at hα3out_gt; linarith [Q₄.hα1_pos])
        (by dsimp [α_3] at hα1hi; linarith [Q₂.hα1_pos])
        (by rw [sub_zero] at hψ1; linarith) (by linarith)
      have hα1_gt : α_4 < cdx25B2_torusAlpha (C₃.F w₁) := by
        rw [hF1, hi1.2.2.2.1]; dsimp [α_3_out] at hα3out_gt; linarith
      rw [hE1, ← hEq] at hα1_gt; linarith
    · have hαV : α_3_out - δ_h / 2 < cdx25B2_torusAlpha (M₁.F z₁) := hV.2.2.2.1
      rw [← hEq] at hαV; dsimp [α_3_out, α_3, α_4] at hαV hα2_le; linarith [Q₂.hα1_le, Q₃.hr1_le, Q₄.hα1_le]
    · obtain ⟨α₁, ψ₁, v₁, _, hα1hi, hα1open, hψ1lo, hψ1hi, _, hr1hi, hF1⟩ :=
        hH_bd w₂ ⟨hw₂.1, hw₂.2.1.le, hw₂.2.2⟩
      have hψ1 : |ψ₁| < 1 / 2 := abs_lt.mpr ⟨by linarith [hminφ], by linarith [hmaxφ]⟩
      have hi1 := cdx25B2_merChart_eval_inv (α := α₁) (ψ := ψ₁) (v := v₁)
        (by dsimp [α_4] at hα1open; linarith [hα1open hw₂, Q₄.hα1_pos])
        (by dsimp [α_3_out, α_3] at hα1hi; linarith [Q₂.hα1_pos, Q₃.hr1_nonneg])
        hψ1 (by dsimp [r_h] at hr1hi; linarith)
      have hα1_gt : α_4 < cdx25B2_torusAlpha (H.F w₂) := by rw [hF1, hi1.2.2.2.1]; exact hα1open hw₂
      rw [hE2, ← hEq] at hα1_gt; linarith
  have hRoomB : ∀ q : attachingRegion, C₄.F (handleToEuc4 q.1) ∈ V_b := fun q => by
    rw [hC4_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab : |sgn_u * δ_h * q.1.2.1 1| ≤ δ_h := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδh0]; exact mul_le_of_le_one_right hδh0.le hw1
    have hrn : ‖(r_h + sgn_u * δ_h * q.1.2.1 1) • q.1.1.1‖ = r_h + sgn_u * δ_h * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_h]; linarith [(abs_le.mp hab).1]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdx25B2_mem_torusOpenBox
      (by dsimp [α_4]; linarith [Q₄.hα1_pos]) (by dsimp [α_4]; linarith [Q₄.hα1_le])
      (by have := abs_add_le φ_star (δ_h * q.1.2.1 0); rw [abs_mul, abs_of_pos hδh0] at this; linarith [mul_le_of_le_one_right hδh0.le hw0])
      (by rw [hrn]; dsimp [r_h]; linarith [(abs_le.mp hab).2])
      (by linarith) (by linarith) (by nlinarith [(abs_le.mp hw0).1]) (by nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; linarith [(abs_le.mp hab).1]) (by rw [hrn]; linarith [(abs_le.mp hab).2])
  obtain ⟨M₂, hM2_in, hM2_out, hM2_sub, hM2_open⟩ :=
    cdx25B2_join_annuli M₁ C₄ (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeamB hSepB hRoomB
  -- Join 3: `M₂ + V` in `V_c`
  let V_c := cdx25B2_torusOpenBox (τ_star - 2 * δ_h) (τ_star + 2 * δ_h)
    (φ_star - 2 * δ_h) (φ_star + 2 * δ_h) (r_4_out - δ_h / 2) (r_4_out + δ_h / 2)
  have hSeamC : ∀ q : attachingRegion,
      M₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = V.F (handleToEuc4 q.1) := fun q => by
    rw [hM2_out q, hC4_out q, hV_in q]; simp only [α_4, add_sub_cancel_right, r_4_out]
  have hSepC : Disjoint (M₂.F '' cdx25B_openAnnulus) (V.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hα2, hψ2, hr2lo, hr2hi, _, hF2⟩ := hV_bd z₂ hz₂
    have hi2 := cdx25B2_merChart_eval_inv (α := α₂) (ψ := ψ₂) (v := v₂)
      (by linarith [(abs_le.mp hα2).1]) (by linarith [(abs_le.mp hα2).2])
      (by have := abs_add_le (ψ₂ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
      (by linarith)
    have hrad2 : r_4_out ≤ cdx25B2_torusRad (V.F z₂) := by rw [hF2, hi2.2.2.2.2.2.2]; exact hr2lo
    have hα2_lt : cdx25B2_torusAlpha (V.F z₂) < 1 := by rw [hF2, hi2.2.2.2.1]; linarith [(abs_le.mp hα2).2]
    rcases hM2_open ⟨z₁, hz₁, rfl⟩ with (h1 | hV) | ⟨w₄, hw₄, hE4⟩
    · obtain ⟨α₁, ψ₁, v₁, hα1lo, hα1hi, hψ1, _, hr1_or_α, hr1_μ, hF1⟩ := hM1_eval _ h1
      have hi1 := cdx25B2_merChart_eval_inv (α := α₁) (ψ := ψ₁) (v := v₁)
        (by dsimp [α_4] at hα1lo; linarith [Q₄.hα1_pos])
        (by linarith) (by linarith) (by linarith)
      rcases hr1_or_α with hr1hi | hα1_ge1
      · have hrad1 : cdx25B2_torusRad (M₂.F z₁) ≤ r_h + (3 / 2 : ℝ) * δ_h := by rw [hF1, hi1.2.2.2.2.2.2]; exact hr1hi
        rw [← hEq] at hrad1; dsimp [r_4_out] at hrad2; linarith [Q₄.hr1_nonneg]
      · have hα1_ge : 1 ≤ cdx25B2_torusAlpha (M₂.F z₁) := by rw [hF1, hi1.2.2.2.1]; exact hα1_ge1
        rw [← hEq] at hα1_ge; linarith
    · have hradV : cdx25B2_torusRad (M₂.F z₁) < r_h + (3 / 2 : ℝ) * δ_h := hV.2.2.2.2.2.2.2.2
      rw [← hEq] at hradV; dsimp [r_4_out] at hrad2; linarith [Q₄.hr1_nonneg]
    · obtain ⟨α₄, ψ₄, v₄, hψ4, ⟨hα4lo, hα4hi, _, hr4hi, hr4open⟩, hF4⟩ :=
        hC4_bd w₄ ⟨hw₄.1, hw₄.2.1.le, hw₄.2.2⟩
      have hi4 := cdx25B2_merChart_eval_inv (α := α₄) (ψ := ψ₄) (v := v₄)
        (by dsimp [α_4] at hα4lo; linarith [Q₄.hα1_pos]) (by dsimp [α_4] at hα4hi; linarith [Q₄.hα1_le])
        (by have := abs_add_le (ψ₄ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
        (by dsimp [r_4_out] at hr4out_lt; linarith)
      have hrad4 : cdx25B2_torusRad (C₄.F w₄) < r_4_out := by rw [hF4, hi4.2.2.2.2.2.2]; exact hr4open hw₄
      rw [hE4, ← hEq] at hrad4; linarith
  have hRoomC : ∀ q : attachingRegion, V.F (handleToEuc4 q.1) ∈ V_c := fun q => by
    rw [hV_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab : |sgn_u * δ_h * q.1.2.1 1| ≤ δ_h := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδh0]; exact mul_le_of_le_one_right hδh0.le hw1
    have hrn : ‖r_4_out • q.1.1.1‖ = r_4_out := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_4_out, r_h]; linarith [Q₄.hr1_nonneg]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdx25B2_mem_torusOpenBox
      (by linarith [(abs_le.mp hab).1]) (by linarith [(abs_le.mp hab).2])
      (by have := abs_add_le φ_star (δ_h * q.1.2.1 0); rw [abs_mul, abs_of_pos hδh0] at this; linarith [mul_le_of_le_one_right hδh0.le hw0])
      (by rw [hrn]; linarith)
      (by linarith [(abs_le.mp hab).1]) (by linarith [(abs_le.mp hab).2])
      (by nlinarith [(abs_le.mp hw0).1]) (by nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
  obtain ⟨T_mid, hTm_in, hTm_out, hTm_sub, hTm_open⟩ :=
    cdx25B2_join_annuli M₂ V (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeamC hSepC hRoomC
  refine ⟨r_3, δ_h, T_mid, hr3_lo, hr3_hi, hδh0,
    le_min hδh_64 (le_min (by linarith) hδh_Q2),
    fun q => by rw [hTm_in q, hM2_in q, hM1_in q, hC3_in q]; simp only [zero_add],
    fun q => by rw [hTm_out q, hV_out q]; simp only [↓reduceIte], ?_⟩
  have hPartM2 : ∀ y ∈ M₂.F '' cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
      τm / 2 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ r_3 ≤ ‖v‖ ∧ ‖v‖ < 1 + μ / 4 ∧
      y = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    rintro y hy
    rcases hM2_sub hy with (h1 | hV) | ⟨z₄, hz₄, rfl⟩
    · obtain ⟨α, ψ, v, hαlo, hαhi, hψ, hrlo, _, hrhi, hF⟩ := hM1_eval _ h1
      exact ⟨α, ψ, v, by dsimp [α_4] at hαlo; linarith [Q₄.hα1_pos], hαhi, hψ, hrlo, hrhi, hF⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      exact ⟨α, ψ, v, by dsimp [α_4] at ha1; linarith [Q₄.hα1_pos],
        by dsimp [α_4] at ha2; linarith [Q₄.hα1_le],
        abs_le.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩,
        by dsimp [r_3]; linarith [hδh_Q3], by dsimp [r_h] at hr2; linarith, hF⟩
    · obtain ⟨α, ψ, v, hψ, ⟨hαlo, hαhi, hrlo, hrhi, _⟩, hF⟩ := hC4_bd z₄ hz₄
      exact ⟨α, ψ, v, by dsimp [α_4] at hαlo; linarith [Q₄.hα1_pos],
        by dsimp [α_4] at hαhi; linarith [Q₄.hα1_le],
        by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith,
        by dsimp [r_3]; linarith [hδh_Q3], by dsimp [r_4_out] at hr4out_lt; linarith, hF⟩
  have hBand (α ψ : ℝ) (v : Euc 2) (h1 : τm / 2 ≤ α) (h2 : α ≤ 2) (h3 : |ψ| ≤ 1 / 8)
      (h4 : 1 + μ / 8 ≤ ‖v‖) (h5 : ‖v‖ ≤ 1 + μ / 4) :
      (1 / 4 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
      (τm / 2 ≤ α ∧ α ≤ 1 / 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) := by
    by_cases h : α ≤ 1 / 2
    · exact Or.inr ⟨h1, h, h3, h4, h5⟩
    · exact Or.inl ⟨by linarith, h2, h3, h4, h5⟩
  intro z hz
  by_cases ho : z ∈ cdx25B_openAnnulus
  · rcases hTm_open ⟨z, ho, rfl⟩ with (h2 | hV) | ⟨zᵥ, hzᵥ, hEq⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hF⟩ := hPartM2 _ h2
      exact ⟨α, ψ, v, h1, h2, h3, h4, by linarith, fun _ => by linarith, hF,
        (hBand α ψ v h1 h2 h3 (by linarith) h5.le).imp_right Or.inl⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      have hα1 : τm / 2 ≤ α := by linarith
      have hα2 : α ≤ 2 := by linarith
      have hψ : |ψ| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩
      have hrhi : ‖v‖ ≤ 1 + μ / 4 := by dsimp [r_4_out, r_h] at hr2; linarith [Q₄.hr1_le]
      exact ⟨α, ψ, v, hα1, hα2, hψ, by dsimp [r_4_out, r_3, r_h] at hr1 ⊢; linarith [Q₃.hα1_pos, Q₄.hr1_nonneg],
        by linarith, fun _ => by linarith, hF, (hBand α ψ v hα1 hα2 hψ (by dsimp [r_4_out, r_h] at hr1; linarith [Q₄.hr1_nonneg]) hrhi).imp_right Or.inl⟩
    · obtain ⟨α, ψ, v, hα, hψ, hrlo, hrhi, hropen, hF⟩ := hV_bd zᵥ ⟨hzᵥ.1, hzᵥ.2.1.le, hzᵥ.2.2⟩
      have hα1 : τm / 2 ≤ α := by linarith [(abs_le.mp hα).1]
      have hα2 : α ≤ 1 / 2 := by linarith [(abs_le.mp hα).2]
      have hψ8 : |ψ| ≤ 1 / 8 := by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith
      refine ⟨α, ψ, v, hα1, by linarith, hψ8, by dsimp [r_4_out, r_3, r_h] at hrlo ⊢; linarith [Q₃.hα1_pos, Q₄.hr1_nonneg],
        hrhi, fun _ => hropen hzᵥ, hEq.symm.trans hF, ?_⟩
      by_cases h4 : ‖v‖ ≤ 1 + μ / 4
      · exact Or.inr (Or.inl ⟨hα1, hα2, hψ8, by dsimp [r_4_out, r_h] at hrlo; linarith [Q₄.hr1_nonneg], h4⟩)
      · exact Or.inr (Or.inr ⟨hα.trans hmaxδ, hψ.trans hmaxδ, by linarith, hrhi⟩)
  · rcases hTm_sub ⟨z, hz, rfl⟩ with (h2 | hV) | ⟨zᵥ, hzᵥ, hEq⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hF⟩ := hPartM2 _ h2
      exact ⟨α, ψ, v, h1, h2, h3, h4, by linarith, fun h => (ho h).elim, hF,
        (hBand α ψ v h1 h2 h3 (by linarith) h5.le).imp_right Or.inl⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      have hα1 : τm / 2 ≤ α := by linarith
      have hα2 : α ≤ 2 := by linarith
      have hψ : |ψ| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩
      have hrhi : ‖v‖ ≤ 1 + μ / 4 := by dsimp [r_4_out, r_h] at hr2; linarith [Q₄.hr1_le]
      exact ⟨α, ψ, v, hα1, hα2, hψ, by dsimp [r_4_out, r_3, r_h] at hr1 ⊢; linarith [Q₃.hα1_pos, Q₄.hr1_nonneg],
        by linarith, fun h => (ho h).elim, hF, (hBand α ψ v hα1 hα2 hψ (by dsimp [r_4_out, r_h] at hr1; linarith [Q₄.hr1_nonneg]) hrhi).imp_right Or.inl⟩
    · obtain ⟨α, ψ, v, hα, hψ, hrlo, hrhi, _, hF⟩ := hV_bd zᵥ hzᵥ
      have hα1 : τm / 2 ≤ α := by linarith [(abs_le.mp hα).1]
      have hα2 : α ≤ 1 / 2 := by linarith [(abs_le.mp hα).2]
      have hψ8 : |ψ| ≤ 1 / 8 := by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith
      refine ⟨α, ψ, v, hα1, by linarith, hψ8, by dsimp [r_4_out, r_3, r_h] at hrlo ⊢; linarith [Q₃.hα1_pos, Q₄.hr1_nonneg],
        hrhi, fun h => (ho h).elim, hEq.symm.trans hF, ?_⟩
      by_cases h4 : ‖v‖ ≤ 1 + μ / 4
      · exact Or.inr (Or.inl ⟨hα1, hα2, hψ8, by dsimp [r_4_out, r_h] at hrlo; linarith [Q₄.hr1_nonneg], h4⟩)
      · exact Or.inr (Or.inr ⟨hα.trans hmaxδ, hψ.trans hmaxδ, by linarith, hrhi⟩)

#print axioms cdx25B2_torus_midToVert_euc4

end Poincare4DModern.Core
