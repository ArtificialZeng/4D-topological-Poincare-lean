import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A2_Torus3DCornerTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50C_TorusOpenBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C1_SeamConeAndSector4D

/-! Lower torus leg assembly in `Euc4` (`Cdx25B2_51A_TorusLowerLegs4D`):
joins `Corner 1 (downToLeft) → Far Leg (-α) → Corner 2 (leftToUp) → Climb Leg (+r)` in `Euc4`
inside tiny open coordinate rooms (`50C`), delivering ONE `T_low : Cdx25B2RegularAnnulus Euc4`. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Lower Torus Legs Assembly (`cdx25B2_torus_lower_legs_euc4`)**:
joins `Corner 1 (downToLeft) → Far Leg (-α) → Corner 2 (leftToUp) → Climb Leg (+r)` in `Euc4`
from the seam exit `(α_seam + ell * e, 0, r_end)` to `(2 - Q₂.α₁, 0, r_3)`, returning `δ_far ≤ δ_tor_cap`
and ONE `T_low : Cdx25B2RegularAnnulus Euc4` with exact 3-region containment and `‖v‖ < r_3` on `openAnnulus`. -/
theorem cdx25B2_torus_lower_legs_euc4
    {sgn_u μ L_q₂ r_3 δ_h ell e δ_tor_cap δ_sec : ℝ}
    (hsgn : |sgn_u| = 1) (hμ0 : 0 < μ) (hμ_le : μ ≤ 1 / 16)
    (Q₂ : Cdx25B2QuarterTurnData L_q₂) (hLq2_le : L_q₂ ≤ min (μ / 64) (1 / 64))
    (hr3_lo : 1 + μ / 8 < r_3) (hr3_hi : r_3 < 1 + (3 / 16 : ℝ) * μ)
    (hδh0 : 0 < δ_h) (hδh_le : δ_h ≤ min (1 / 64) (min (μ / 64) (Q₂.α₁ / 4)))
    (hell0 : 0 < ell) (hell_8 : ell ≤ 1 / 8)
    (he0 : 0 < e) (he_le : e ≤ min (μ / 128) (1 / 128))
    (hδtc0 : 0 < δ_tor_cap) (_hδsec0 : 0 < δ_sec) (hδsec_le : δ_sec ≤ 1 / 2) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    let α_1 : ℝ := s31cMerTubeSeamAlpha + ell * e
    let r_end : ℝ := 1 + 2 * e
    let α_3 : ℝ := 2 - Q₂.α₁
    ∃ (δ_far : ℝ) (T_low : Cdx25B2RegularAnnulus Euc4),
      0 < δ_far ∧ δ_far ≤ δ_tor_cap ∧ δ_far ≤ ell * e / 4 ∧
      (∀ q : attachingRegion, T_low.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_1 - sgn_u * δ_far * q.1.2.1 1, δ_far * q.1.2.1 0],
           r_end • q.1.1.1))) ∧
      (∀ q : attachingRegion, T_low.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_3 + sgn_u * δ_h * q.1.2.1 1, δ_h * q.1.2.1 0],
           r_3 • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        1 / 4 ≤ α ∧ α < Real.pi ∧ |ψ| ≤ 1 / 8 ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_3 ∧
        (z ∈ cdx25B_openAnnulus → ‖v‖ < r_3) ∧
        T_low.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
        ((WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∧ ‖v‖ ≤ r_end) ∨
         (s31cMerTubeSeamAlpha - δ_sec ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - 4 * ell * e ∧
           |ψ| ≤ δ_far ∧ ‖v‖ ≤ r_end) ∨
         (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - δ_sec ∧ ‖v‖ ≤ r_end) ∨
         (1 / 4 ≤ α ∧ α ≤ 2 ∧ ‖v‖ ≤ r_3))) := by
  intro p₀ α_1 r_end α_3
  obtain ⟨hSeam_sin, _, hSeam_gt2, hSeam_lt3⟩ := cdx25B2_sin_seamAlpha_gt_eighth
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hSeam_gap : s31cMerTubeSeamAlpha < Real.pi - 1 / 8 := by
    have h1 : (1 / 8 : ℝ) < Real.sin (Real.pi - s31cMerTubeSeamAlpha) := by
      rw [Real.sin_pi_sub]; exact hSeam_sin
    have h2 : Real.sin (Real.pi - s31cMerTubeSeamAlpha) ≤ Real.pi - s31cMerTubeSeamAlpha :=
      Real.sin_le (by linarith)
    linarith
  have hSeam_lo : (21 / 8 : ℝ) < s31cMerTubeSeamAlpha := by
    have hsin_eq : Real.sin (Real.pi - s31cMerTubeSeamAlpha) = Real.sqrt (1 - (31 / 32 : ℝ) ^ 2) := by
      unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
      rw [sub_sub_cancel, Real.sin_arccos]
    have hsin_lt : Real.sin (Real.pi - s31cMerTubeSeamAlpha) < 1 / 4 := by
      rw [hsin_eq]
      have hsq : Real.sqrt (1 - (31 / 32 : ℝ) ^ 2) ^ 2 = 1 - (31 / 32 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (1 - (31 / 32 : ℝ) ^ 2)]
    have hle_pi2 : Real.pi - s31cMerTubeSeamAlpha ≤ Real.pi / 2 := by
      have := s31cMerTubeSeamAngle_bounds.2; unfold s31cMerTubeSeamAlpha; linarith
    have hmul := Real.mul_le_sin (by linarith) hle_pi2
    have hlt_pi8 : Real.pi - s31cMerTubeSeamAlpha < Real.pi / 8 := by
      have h1 := mul_lt_mul_of_pos_left (hmul.trans_lt hsin_lt) Real.pi_pos
      rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne'] at h1; linarith
    linarith
  have hLq2_μ : L_q₂ ≤ μ / 64 := hLq2_le.trans (min_le_left _ _)
  have hLq2_64 : L_q₂ ≤ 1 / 64 := hLq2_le.trans (min_le_right _ _)
  have he_μ : e ≤ μ / 128 := he_le.trans (min_le_left _ _)
  have he_128 : e ≤ 1 / 128 := he_le.trans (min_le_right _ _)
  have hδh_64 : δ_h ≤ 1 / 64 := hδh_le.trans (min_le_left _ _)
  have hδh_μ : δ_h ≤ μ / 64 := hδh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδh_Q2 : δ_h ≤ Q₂.α₁ / 4 := hδh_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Q₁⟩ := cdx25B2_exists_quarterTurnData (mul_pos hell0 he0)
  have hMq1_0 : 0 < Q₁.M_q := Q₁.hMq
  have hMq2_0 : 0 < Q₂.M_q := Q₂.hMq
  let δ_far : ℝ := min δ_tor_cap (min (ell * e / 4) (min (1 / (4 * Q₁.M_q))
    (min (1 / (4 * Q₂.M_q)) (min (Q₁.α₁ / 4) (min (Q₂.α₁ / 4) (min δ_h (min (μ / 128) (1 / 128))))))))
  have hδf0 : 0 < δ_far := lt_min hδtc0 (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by linarith [Q₁.hα1_pos]) (lt_min (by linarith [Q₂.hα1_pos])
      (lt_min hδh0 (lt_min (by positivity) (by norm_num))))))))
  have hδf_tc : δ_far ≤ δ_tor_cap := min_le_left _ _
  have hδf_elle : δ_far ≤ ell * e / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδf_M1 : δ_far ≤ 1 / (4 * Q₁.M_q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδf_M2 : δ_far ≤ 1 / (4 * Q₂.M_q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδf_Q1 : δ_far ≤ Q₁.α₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδf_Q2 : δ_far ≤ Q₂.α₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδf_h : δ_far ≤ δ_h :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδf_μ : δ_far ≤ μ / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hδf_128 : δ_far ≤ 1 / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))))
  have helle_le : ell * e ≤ e / 8 := by nlinarith
  let α_1_out : ℝ := α_1 - (Q₁.r₁ + 2 * δ_far)
  let r_2 : ℝ := r_end - Q₁.α₁
  let r_2_out : ℝ := r_2 + (Q₂.r₁ + 2 * δ_far)
  -- Piece 1: Corner 1 (`downToLeft`)
  obtain ⟨A₁, hA1_in, hA1_out, hA1_bd⟩ :=
    cdx25B2_corner_tube4D .downToLeft Q₁ (α_start := α_1) (ψ₀ := 0) (r_start := r_end)
      hδf0 hδf_M1 hsgn (by rw [abs_zero, zero_add]; linarith)
      (by dsimp [α_1]; linarith [Q₁.hα1_pos]) (by dsimp [α_1]; linarith)
      (by dsimp [r_end]; linarith) (by dsimp [r_end]; linarith)
  -- Piece 2: Far Leg (`-α` from `α_1_out` to `2`)
  obtain ⟨A₂, hA2_in, hA2_out, hA2_bd⟩ :=
    cdx25B2_horiz_tube4D (α_start := α_1_out) (α_end := 2) (ψ_start := 0) (ψ_end := 0)
      (r₀ := r_2) (δ_w := δ_far) (sgn_r := sgn_u)
      (by dsimp [α_1_out, α_1]; linarith [Q₁.hr1_le]) hδf0 hsgn
      (by norm_num) (by dsimp [α_1_out, α_1]; linarith [Q₁.hr1_nonneg])
      (by simp; linarith) (by dsimp [r_2, r_end]; linarith [Q₁.hα1_le])
      (by dsimp [r_2, r_end]; linarith [Q₁.hα1_pos])
  -- Piece 3: Corner 2 (`leftToUp` at `α = 2`)
  obtain ⟨A₃, hA3_in, hA3_out, hA3_bd⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q₂ (α_start := 2) (ψ₀ := 0) (r_start := r_2)
      hδf0 hδf_M2 hsgn (by rw [abs_zero, zero_add]; linarith)
      (by linarith) (by linarith)
      (by dsimp [r_2, r_end]; linarith [Q₁.hα1_le]) (by dsimp [r_2, r_end]; linarith [Q₁.hα1_pos])
  -- Piece 4: Climb Leg (`+r` from `r_2_out` to `r_3`)
  have hr2out_lt : r_2_out < r_3 := by dsimp [r_2_out, r_2, r_end]; linarith [Q₁.hα1_pos, Q₂.hr1_le]
  have hr2out_gt_e : 1 + e + δ_far < r_2_out := by dsimp [r_2_out, r_2, r_end]; linarith [Q₁.hα1_le, Q₂.hr1_nonneg]
  obtain ⟨A₄, hA4_in, hA4_out, hA4_bd⟩ :=
    cdx25B2_vert_tube4D 0 false (α₀ := α_3) (ψ₀ := 0) (r_start := r_2_out) (r_end := r_3)
      (δ_1 := δ_far) (δ_2 := δ_h) (sgn_α := sgn_u)
      hr2out_lt hδf0 hδh0 hsgn
      (by dsimp [α_3]; rw [max_eq_right hδf_h]; linarith [Q₂.hα1_le])
      (by dsimp [α_3]; rw [max_eq_right hδf_h]; linarith [Q₂.hα1_pos])
      (by rw [abs_zero, zero_add, max_eq_right hδf_h]; linarith)
      (by dsimp [r_2_out, r_2, r_end]; linarith [Q₁.hα1_le, Q₂.hr1_nonneg])
      (by linarith)
  -- Join 1: `A₁ + A₂` in `V_12`
  let V₁₂ := cdx25B2_torusOpenBox (α_1_out - δ_far / 2) (α_1_out + δ_far / 2)
    (-2 * δ_far) (2 * δ_far) (r_2 - 2 * δ_far) (r_2 + 2 * δ_far)
  have hSeam12 : ∀ q : attachingRegion,
      A₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A₂.F (handleToEuc4 q.1) := fun q => by
    rw [hA1_out q, hA2_in q]
  have hSep12 : Disjoint (A₁.F '' cdx25B_openAnnulus) (A₂.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, hψ1, ⟨_, hα1hi, hr1lo, hr1hi, hα1open⟩, hF1⟩ :=
      hA1_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α₂, ψ₂, v₂, hα2lo, hα2hi, _, hψ2lo, hψ2hi, hr2lo, hr2hi, hF2⟩ := hA2_bd z₂ hz₂
    simp only [min_self, max_self, zero_sub, zero_add] at hψ2lo hψ2hi
    have hc := cdx25B2_merChart_eq_coords
      (by dsimp [α_1_out, α_1] at hα1open; linarith [hα1open hz₁, Q₁.hr1_le])
      (by dsimp [α_1] at hα1hi; linarith)
      (by rw [sub_zero] at hψ1; linarith) (by dsimp [r_end] at hr1hi; linarith)
      (by linarith) (by dsimp [α_1_out, α_1] at hα2hi; linarith [Q₁.hr1_nonneg])
      (abs_lt.mpr ⟨by linarith, by linarith⟩) (by dsimp [r_2, r_end] at hr2hi; linarith [Q₁.hα1_pos])
      (hF1.symm.trans (hEq.symm.trans hF2))
    have hgt := hα1open hz₁; dsimp [α_1_out] at hα2hi; linarith [hc.1]
  have hRoom12 : ∀ q : attachingRegion, A₂.F (handleToEuc4 q.1) ∈ V₁₂ := fun q => by
    rw [hA2_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrn : ‖(r_2 + sgn_u * δ_far * q.1.2.1 1) • q.1.1.1‖ = r_2 + sgn_u * δ_far * q.1.2.1 1 := by
      have hab : |sgn_u * δ_far * q.1.2.1 1| ≤ δ_far := by
        rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδf0]; exact mul_le_of_le_one_right hδf0.le hw1
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_2, r_end]; linarith [(abs_le.mp hab).1, Q₁.hα1_le]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hab : |sgn_u * δ_far * q.1.2.1 1| ≤ δ_far := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδf0]; exact mul_le_of_le_one_right hδf0.le hw1
    refine cdx25B2_mem_torusOpenBox
      (by dsimp [α_1_out, α_1]; linarith [Q₁.hr1_le]) (by dsimp [α_1_out, α_1]; linarith [Q₁.hr1_nonneg])
      (by rw [zero_add, abs_mul, abs_of_pos hδf0]; linarith [mul_le_of_le_one_right hδf0.le hw0])
      (by rw [hrn]; dsimp [r_2, r_end]; linarith [(abs_le.mp hab).2, Q₁.hα1_pos])
      (by linarith) (by linarith) (by rw [zero_add]; nlinarith [(abs_le.mp hw0).1])
      (by rw [zero_add]; nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; linarith [(abs_le.mp hab).1]) (by rw [hrn]; linarith [(abs_le.mp hab).2])
  obtain ⟨B₁₂, hB12_in, hB12_out, hB12_sub, hB12_open⟩ :=
    cdx25B2_join_annuli A₁ A₂ (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeam12 hSep12 hRoom12
  -- Helper extracting coordinates of any `y ∈ B₁₂ '' annulus` (and `2 < α` on `openAnnulus`)
  have hB12_eval : ∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
      2 ≤ α ∧ α ≤ α_1 + δ_far ∧ |ψ| ≤ 2 * δ_far ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
      (z ∈ cdx25B_openAnnulus → 2 < α) ∧
      (α_1_out - δ_far / 2 ≤ α → WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e)) ∧
      B₁₂.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    have hClose (α ψ : ℝ) (h1 : α_1_out - δ_far / 2 ≤ α) (h2 : α ≤ α_1 + δ_far) (hψ : |ψ| ≤ 2 * δ_far) :
        WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          Real.norm_eq_abs, sq_abs]
      have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ 2 * ell * e := by
        dsimp [α_1_out, α_1] at h1 h2; rw [abs_le]; constructor <;> linarith [Q₁.hr1_le]
      have hle : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
        nlinarith only [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ,
          norm_nonneg (WithLp.toLp 2 ![α, ψ] - p₀), abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg ψ]
      linarith
    intro z hz
    by_cases ho : z ∈ cdx25B_openAnnulus
    · rcases hB12_open ⟨z, ho, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
      · obtain ⟨α, ψ, v, hψ, ⟨hαlo, hαhi, hrlo, hrhi, _⟩, hF⟩ := hA1_bd z₁ hz₁
        refine ⟨α, ψ, v, by dsimp [α_1] at hαlo; linarith [Q₁.hr1_le], hαhi,
          by rw [sub_zero] at hψ; linarith, by dsimp [r_end] at hrlo; linarith, hrhi,
          fun _ => by dsimp [α_1] at hαlo; linarith [Q₁.hr1_le],
          fun hge => hClose α ψ hge hαhi (by rw [sub_zero] at hψ; linarith), hEq.symm.trans hF⟩
      · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
        refine ⟨α, ψ, v, by dsimp [α_1_out, α_1] at ha1; linarith [Q₁.hr1_le],
          by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg], abs_le.mpr ⟨by linarith, by linarith⟩,
          by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le], by dsimp [r_2] at hr2; linarith,
          fun _ => by dsimp [α_1_out, α_1] at ha1; linarith [Q₁.hr1_le],
          fun hge => hClose α ψ hge (by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg])
            (abs_le.mpr ⟨by linarith, by linarith⟩), hF⟩
      · obtain ⟨α, ψ, v, ha1, ha2, haopen, hp1, hp2, hr1, hr2, hF⟩ :=
          hA2_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩
        simp only [min_self, max_self, zero_sub, zero_add] at hp1 hp2
        refine ⟨α, ψ, v, ha1, by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg],
          abs_le.mpr ⟨by linarith, by linarith⟩, by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le],
          by dsimp [r_2] at hr2; linarith, fun _ => haopen hz₂,
          fun hge => hClose α ψ hge (by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg])
            (abs_le.mpr ⟨by linarith, by linarith⟩), hEq.symm.trans hF⟩
    · rcases hB12_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
      · obtain ⟨α, ψ, v, hψ, ⟨hαlo, hαhi, hrlo, hrhi, _⟩, hF⟩ := hA1_bd z₁ hz₁
        refine ⟨α, ψ, v, by dsimp [α_1] at hαlo; linarith [Q₁.hr1_le], hαhi,
          by rw [sub_zero] at hψ; linarith, by dsimp [r_end] at hrlo; linarith, hrhi,
          fun h => (ho h).elim, fun hge => hClose α ψ hge hαhi (by rw [sub_zero] at hψ; linarith), hEq.symm.trans hF⟩
      · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
        refine ⟨α, ψ, v, by dsimp [α_1_out, α_1] at ha1; linarith [Q₁.hr1_le],
          by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg], abs_le.mpr ⟨by linarith, by linarith⟩,
          by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le], by dsimp [r_2] at hr2; linarith,
          fun h => (ho h).elim, fun hge => hClose α ψ hge (by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg])
            (abs_le.mpr ⟨by linarith, by linarith⟩), hF⟩
      · obtain ⟨α, ψ, v, ha1, ha2, _, hp1, hp2, hr1, hr2, hF⟩ := hA2_bd z₂ hz₂
        simp only [min_self, max_self, zero_sub, zero_add] at hp1 hp2
        refine ⟨α, ψ, v, ha1, by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg],
          abs_le.mpr ⟨by linarith, by linarith⟩, by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le],
          by dsimp [r_2] at hr2; linarith, fun h => (ho h).elim,
          fun hge => hClose α ψ hge (by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg])
            (abs_le.mpr ⟨by linarith, by linarith⟩), hEq.symm.trans hF⟩
  -- Join 2: `B₁₂ + A₃` in `V_23`
  let V₂₃ := cdx25B2_torusOpenBox (2 - δ_far / 2) (2 + δ_far / 2)
    (-2 * δ_far) (2 * δ_far) (r_2 - (3 / 2 : ℝ) * δ_far) (r_2 + (3 / 2 : ℝ) * δ_far)
  have hSeam23 : ∀ q : attachingRegion,
      B₁₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A₃.F (handleToEuc4 q.1) := fun q => by
    rw [hB12_out q, hA2_out q, hA3_in q]
  have hSep23 : Disjoint (B₁₂.F '' cdx25B_openAnnulus) (A₃.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, _, hα1hi, hψ1, _, hr1hi, hα1open, _, hF1⟩ :=
      hB12_eval z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α₂, ψ₂, v₂, hψ2, ⟨hα2lo, hα2hi, _, hr2hi, _⟩, hF2⟩ := hA3_bd z₂ hz₂
    have hc := cdx25B2_merChart_eq_coords
      (by linarith [hα1open hz₁]) (by dsimp [α_1] at hα1hi; linarith) (by linarith)
      (by dsimp [r_end] at hr1hi; linarith)
      (by linarith) (by linarith) (by rw [sub_zero] at hψ2; linarith)
      (by dsimp [r_2, r_end] at hr2hi; linarith [Q₁.hα1_pos, Q₂.hr1_le])
      (hF1.symm.trans (hEq.symm.trans hF2))
    linarith [hα1open hz₁, hc.1]
  have hRoom23 : ∀ q : attachingRegion, A₃.F (handleToEuc4 q.1) ∈ V₂₃ := fun q => by
    rw [hA3_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab : |sgn_u * δ_far * q.1.2.1 1| ≤ δ_far := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδf0]; exact mul_le_of_le_one_right hδf0.le hw1
    have hrn : ‖(r_2 + sgn_u * δ_far * q.1.2.1 1) • q.1.1.1‖ = r_2 + sgn_u * δ_far * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_2, r_end]; linarith [(abs_le.mp hab).1, Q₁.hα1_le]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdx25B2_mem_torusOpenBox (by norm_num) (by linarith)
      (by rw [zero_add, abs_mul, abs_of_pos hδf0]; linarith [mul_le_of_le_one_right hδf0.le hw0])
      (by rw [hrn]; dsimp [r_2, r_end]; linarith [(abs_le.mp hab).2, Q₁.hα1_pos])
      (by linarith) (by linarith) (by rw [zero_add]; nlinarith [(abs_le.mp hw0).1])
      (by rw [zero_add]; nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; linarith [(abs_le.mp hab).1]) (by rw [hrn]; linarith [(abs_le.mp hab).2])
  obtain ⟨B₁₃, hB13_in, hB13_out, hB13_sub, hB13_open⟩ :=
    cdx25B2_join_annuli B₁₂ A₃ (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeam23 hSep23 hRoom23
  -- Join 3: `B₁₃ + A₄` in `V_34`
  let V₃₄ := cdx25B2_torusOpenBox (α_3 - 2 * δ_far) (α_3 + 2 * δ_far)
    (-2 * δ_far) (2 * δ_far) (r_2_out - δ_far / 2) (r_2_out + δ_far / 2)
  have hSeam34 : ∀ q : attachingRegion,
      B₁₃.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A₄.F (handleToEuc4 q.1) := fun q => by
    rw [hB13_out q, hA3_out q, hA4_in q]
  have hSep34 : Disjoint (B₁₃.F '' cdx25B_openAnnulus) (A₄.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₄, ψ₄, v₄, hα4, hψ4, hr4lo, hr4hi, _, hF4⟩ := hA4_bd z₂ hz₂
    have h4_inv := cdx25B2_merChart_eval_inv (α := α₄) (ψ := ψ₄) (v := v₄)
      (by dsimp [α_3] at hα4; rw [max_eq_right hδf_h] at hα4; linarith [(abs_le.mp hα4).1, Q₂.hα1_le])
      (by dsimp [α_3] at hα4; rw [max_eq_right hδf_h] at hα4; linarith [(abs_le.mp hα4).2, Q₂.hα1_pos])
      (by rw [sub_zero, max_eq_right hδf_h] at hψ4; linarith) (by linarith)
    have hrad4 : r_2_out ≤ cdx25B2_torusRad (A₄.F z₂) := by rw [hF4, h4_inv.2.2.2.2.2.2]; exact hr4lo
    have hα4_lt : cdx25B2_torusAlpha (A₄.F z₂) < 2 := by
      rw [hF4, h4_inv.2.2.2.1]; dsimp [α_3] at hα4; rw [max_eq_right hδf_h] at hα4; linarith [(abs_le.mp hα4).2]
    rcases hB13_open ⟨z₁, hz₁, rfl⟩ with (⟨w₁, hw₁, hE1⟩ | hV) | ⟨w₃, hw₃, hE3⟩
    · obtain ⟨α₁, ψ₁, v₁, hα1lo, hα1hi, hψ1, _, hr1hi, _, _, hF1⟩ := hB12_eval w₁ hw₁
      have hi1 := cdx25B2_merChart_eval_inv (α := α₁) (ψ := ψ₁) (v := v₁)
        (by linarith) (by dsimp [α_1] at hα1hi; linarith)
        (by linarith) (by dsimp [r_end] at hr1hi; linarith)
      have hα1_ge : 2 ≤ cdx25B2_torusAlpha (B₁₂.F w₁) := by rw [hF1, hi1.2.2.2.1]; exact hα1lo
      rw [hE1, ← hEq] at hα1_ge; linarith
    · have hradV : cdx25B2_torusRad (B₁₃.F z₁) < r_2 + (3 / 2 : ℝ) * δ_far := hV.2.2.2.2.2.2.2.2
      rw [← hEq] at hradV; dsimp [r_2_out] at hrad4; linarith [Q₂.hr1_nonneg]
    · obtain ⟨α₃, ψ₃, v₃, hψ3, ⟨hα3lo, hα3hi, _, hr3hi, hr3open⟩, hF3⟩ :=
        hA3_bd w₃ ⟨hw₃.1, hw₃.2.1.le, hw₃.2.2⟩
      have hi3 := cdx25B2_merChart_eval_inv (α := α₃) (ψ := ψ₃) (v := v₃) (by linarith) (by linarith)
        (by rw [sub_zero] at hψ3; linarith) (by dsimp [r_2, r_end] at hr3hi; linarith [Q₁.hα1_pos, Q₂.hr1_le])
      have hrad3 : cdx25B2_torusRad (A₃.F w₃) < r_2_out := by rw [hF3, hi3.2.2.2.2.2.2]; exact hr3open hw₃
      rw [hE3, ← hEq] at hrad3; linarith
  have hRoom34 : ∀ q : attachingRegion, A₄.F (handleToEuc4 q.1) ∈ V₃₄ := fun q => by
    rw [hA4_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab : |sgn_u * δ_far * q.1.2.1 1| ≤ δ_far := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδf0]; exact mul_le_of_le_one_right hδf0.le hw1
    have hrn : ‖r_2_out • q.1.1.1‖ = r_2_out := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_2_out, r_2, r_end]; linarith [Q₁.hα1_le, Q₂.hr1_nonneg]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdx25B2_mem_torusOpenBox
      (by dsimp [α_3]; linarith [(abs_le.mp hab).1, Q₂.hα1_le])
      (by dsimp [α_3]; linarith [(abs_le.mp hab).2, Q₂.hα1_pos])
      (by rw [zero_add, abs_mul, abs_of_pos hδf0]; linarith [mul_le_of_le_one_right hδf0.le hw0])
      (by rw [hrn]; linarith)
      (by linarith [(abs_le.mp hab).1]) (by linarith [(abs_le.mp hab).2])
      (by rw [zero_add]; nlinarith [(abs_le.mp hw0).1]) (by rw [zero_add]; nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
  obtain ⟨T_low, hT_in, hT_out, hT_sub, hT_open⟩ :=
    cdx25B2_join_annuli B₁₃ A₄ (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeam34 hSep34 hRoom34
  -- Assemble final 3-region characterization of `T_low`
  refine ⟨δ_far, T_low, hδf0, hδf_tc, hδf_elle,
    fun q => by rw [hT_in q, hB13_in q, hB12_in q, hA1_in q]; simp only [zero_add],
    fun q => by rw [hT_out q, hA4_out q]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add], ?_⟩
  have hClassify : ∀ α ψ : ℝ, ∀ v : Euc 2,
      2 ≤ α → α ≤ α_1 + δ_far → |ψ| ≤ δ_far → ‖v‖ ≤ r_end →
      (WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∧ ‖v‖ ≤ r_end) ∨
      (s31cMerTubeSeamAlpha - δ_sec ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - 4 * ell * e ∧ |ψ| ≤ δ_far ∧ ‖v‖ ≤ r_end) ∨
      (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - δ_sec ∧ ‖v‖ ≤ r_end) := fun α ψ v h2 hhi hψ hr => by
    by_cases h1 : s31cMerTubeSeamAlpha - 4 * ell * e ≤ α
    · refine Or.inl ⟨?_, hr⟩
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          Real.norm_eq_abs, sq_abs]
      have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ 4 * ell * e := by
        dsimp [α_1] at hhi; rw [abs_le]; constructor <;> linarith
      have hle : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
        nlinarith only [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ,
          norm_nonneg (WithLp.toLp 2 ![α, ψ] - p₀), abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg ψ]
      linarith
    · push Not at h1
      by_cases h2' : s31cMerTubeSeamAlpha - δ_sec ≤ α
      · exact Or.inr (Or.inl ⟨h2', h1.le, hψ, hr⟩)
      · push Not at h2'; exact Or.inr (Or.inr ⟨h2, h2'.le, hr⟩)
  have hPartB13 : ∀ y ∈ B₁₃.F '' cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
      1 / 4 ≤ α ∧ α < Real.pi ∧ |ψ| ≤ 1 / 8 ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ < r_3 ∧
      y = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
      ((WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∧ ‖v‖ ≤ r_end) ∨
       (s31cMerTubeSeamAlpha - δ_sec ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - 4 * ell * e ∧ |ψ| ≤ δ_far ∧ ‖v‖ ≤ r_end) ∨
       (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - δ_sec ∧ ‖v‖ ≤ r_end) ∨
       (1 / 4 ≤ α ∧ α ≤ 2 ∧ ‖v‖ ≤ r_3)) := by
    rintro y hy
    rcases hB13_sub hy with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₃, hz₃, rfl⟩
    · rcases hB12_sub ⟨z₁, hz₁, rfl⟩ with (⟨w₁, hw₁, hEq⟩ | hV12) | ⟨w₂, hw₂, hEq⟩
      · obtain ⟨α, ψ, v, hψ, ⟨hαlo, hαhi, hrlo, hrhi, _⟩, hF⟩ := hA1_bd w₁ hw₁
        have hψ' : |ψ| ≤ δ_far := by rw [sub_zero] at hψ; exact hψ
        have h2le : 2 ≤ α := by dsimp [α_1] at hαlo; linarith [Q₁.hr1_le]
        have hreg := hClassify α ψ v h2le hαhi hψ' hrhi
        exact ⟨α, ψ, v, by linarith, by dsimp [α_1] at hαhi; linarith, by linarith,
          by dsimp [r_end] at hrlo; linarith, by linarith, hEq.symm.trans hF,
          hreg.imp_right (fun h => h.imp_right Or.inl)⟩
      · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV12
        have hBall : WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) := by
          rw [mem_closedBall, dist_eq_norm]
          have hsq : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
              Real.norm_eq_abs, sq_abs]
          have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ 2 * ell * e := by
            dsimp [α_1_out, α_1] at ha1 ha2; rw [abs_le]; constructor <;> linarith [Q₁.hr1_le, Q₁.hr1_nonneg]
          have hψ_abs : |ψ| ≤ 2 * δ_far := abs_le.mpr ⟨by linarith, by linarith⟩
          have hle : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
            nlinarith only [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ,
              norm_nonneg (WithLp.toLp 2 ![α, ψ] - p₀), abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg ψ]
          linarith
        exact ⟨α, ψ, v, by dsimp [α_1_out, α_1] at ha1; linarith [Q₁.hr1_le],
          by dsimp [α_1_out, α_1] at ha2; linarith [Q₁.hr1_nonneg], abs_le.mpr ⟨by linarith, by linarith⟩,
          by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le], by dsimp [r_2] at hr2; linarith, hF,
          Or.inl ⟨hBall, by dsimp [r_2] at hr2; linarith⟩⟩
      · obtain ⟨α, ψ, v, ha1, ha2, _, hp1, hp2, hr1, hr2, hF⟩ := hA2_bd w₂ hw₂
        simp only [min_self, max_self, zero_sub, zero_add] at hp1 hp2
        have hψ' : |ψ| ≤ δ_far := abs_le.mpr ⟨by linarith, by linarith⟩
        have hreg := hClassify α ψ v ha1 (by dsimp [α_1_out] at ha2; linarith [Q₁.hr1_nonneg]) hψ'
          (by dsimp [r_2] at hr2; linarith)
        exact ⟨α, ψ, v, by linarith, by dsimp [α_1_out, α_1] at ha2; linarith [Q₁.hr1_nonneg], by linarith,
          by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le], by dsimp [r_2] at hr2; linarith,
          hEq.symm.trans hF, hreg.imp_right (fun h => h.imp_right Or.inl)⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      refine ⟨α, ψ, v, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        by dsimp [r_2, r_end] at hr1; linarith [Q₁.hα1_le], by dsimp [r_2] at hr2; linarith, hF, ?_⟩
      by_cases h2 : α ≤ 2
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h2, by dsimp [r_2] at hr2; linarith⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by dsimp [r_2] at hr2; linarith⟩))
    · obtain ⟨α, ψ, v, hψ, ⟨hαlo, hαhi, hrlo, hrhi, _⟩, hF⟩ := hA3_bd z₃ hz₃
      exact ⟨α, ψ, v, by linarith, by linarith, by rw [sub_zero] at hψ; linarith,
        by dsimp [r_2, r_end] at hrlo; linarith [Q₁.hα1_le], by dsimp [r_2_out] at hr2out_lt; linarith, hF,
        Or.inr (Or.inr (Or.inr ⟨by linarith, hαhi, by dsimp [r_2_out] at hr2out_lt; linarith⟩))⟩
  intro z hz
  by_cases ho : z ∈ cdx25B_openAnnulus
  · rcases hT_open ⟨z, ho, rfl⟩ with (h13 | hV) | ⟨z₄, hz₄, hEq⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hF, hreg⟩ := hPartB13 _ h13
      exact ⟨α, ψ, v, h1, h2, h3, h4, h5.le, fun _ => h5, hF, hreg⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      exact ⟨α, ψ, v, by dsimp [α_3] at ha1; linarith [Q₂.hα1_le],
        by dsimp [α_3] at ha2; linarith [Q₂.hα1_pos], abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith [hr2out_gt_e], by dsimp [r_2_out, r_2, r_end] at hr2; linarith [Q₁.hα1_pos, Q₂.hr1_le],
        fun _ => by dsimp [r_2_out, r_2, r_end] at hr2; linarith [Q₁.hα1_pos, Q₂.hr1_le], hF,
        Or.inr (Or.inr (Or.inr ⟨by dsimp [α_3] at ha1; linarith [Q₂.hα1_le],
          by dsimp [α_3] at ha2; linarith, by dsimp [r_2_out, r_2, r_end] at hr2; linarith [Q₁.hα1_pos, Q₂.hr1_le]⟩))⟩
    · obtain ⟨α, ψ, v, hα, hψ, hrlo, hrhi, hropen, hF⟩ := hA4_bd z₄ ⟨hz₄.1, hz₄.2.1.le, hz₄.2.2⟩
      rw [max_eq_right hδf_h] at hα hψ
      exact ⟨α, ψ, v, by dsimp [α_3] at hα; linarith [(abs_le.mp hα).1, Q₂.hα1_le],
        by dsimp [α_3] at hα; linarith [(abs_le.mp hα).2, Q₂.hα1_pos], by rw [sub_zero] at hψ; linarith,
        by linarith [hr2out_gt_e], hrhi, fun _ => hropen hz₄, hEq.symm.trans hF,
        Or.inr (Or.inr (Or.inr ⟨by dsimp [α_3] at hα; linarith [(abs_le.mp hα).1, Q₂.hα1_le],
          by dsimp [α_3] at hα; linarith [(abs_le.mp hα).2], hrhi⟩))⟩
  · rcases hT_sub ⟨z, hz, rfl⟩ with (h13 | hV) | ⟨z₄, hz₄, hEq⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hF, hreg⟩ := hPartB13 _ h13
      exact ⟨α, ψ, v, h1, h2, h3, h4, h5.le, fun h => (ho h).elim, hF, hreg⟩
    · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
      exact ⟨α, ψ, v, by dsimp [α_3] at ha1; linarith [Q₂.hα1_le],
        by dsimp [α_3] at ha2; linarith [Q₂.hα1_pos], abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith [hr2out_gt_e], by dsimp [r_2_out, r_2, r_end] at hr2; linarith [Q₁.hα1_pos, Q₂.hr1_le],
        fun h => (ho h).elim, hF,
        Or.inr (Or.inr (Or.inr ⟨by dsimp [α_3] at ha1; linarith [Q₂.hα1_le],
          by dsimp [α_3] at ha2; linarith, by dsimp [r_2_out, r_2, r_end] at hr2; linarith [Q₁.hα1_pos, Q₂.hr1_le]⟩))⟩
    · obtain ⟨α, ψ, v, hα, hψ, hrlo, hrhi, _, hF⟩ := hA4_bd z₄ hz₄
      rw [max_eq_right hδf_h] at hα hψ
      exact ⟨α, ψ, v, by dsimp [α_3] at hα; linarith [(abs_le.mp hα).1, Q₂.hα1_le],
        by dsimp [α_3] at hα; linarith [(abs_le.mp hα).2, Q₂.hα1_pos], by rw [sub_zero] at hψ; linarith,
        by linarith [hr2out_gt_e], hrhi, fun h => (ho h).elim, hEq.symm.trans hF,
        Or.inr (Or.inr (Or.inr ⟨by dsimp [α_3] at hα; linarith [(abs_le.mp hα).1, Q₂.hα1_le],
          by dsimp [α_3] at hα; linarith [(abs_le.mp hα).2], hrhi⟩))⟩

#print axioms cdx25B2_torus_lower_legs_euc4

end Poincare4DModern.Core
