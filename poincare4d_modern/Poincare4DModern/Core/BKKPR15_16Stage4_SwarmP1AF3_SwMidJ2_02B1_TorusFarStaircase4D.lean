import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02A_TorusTopAndHelpers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A2_Torus3DCornerTubes4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 02B1: Far-Torus Staircase (`S1..S5`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02B1_TorusFarStaircase4D`)

Compact (~25 KB) first half of the torus staircase built strictly on already-compiled
`Cdx25B2_50A1`, `Cdx25B2_50A2`, and `SwMidJ2_02A`: joins `S1..S5` from
`(α_exit + sgnVal * δ_w * w 1, δ_w * w 0, r_end • u)` through `Box4 ∪ L_far` up to
`(α₅, δ_w * w 0, (r_horiz + sgn_u * δ_w * w 1) • u)` (`α₅ > 1`, `r_horiz = 1 + 3μ/16`).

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

section FarStaircase

/-- Explicit isometric seam frame map `w ↦ ![childBWireSgnVal sgn * w 1, w 0]`. -/
def swMidJ2_seamFrameCLM (sgn : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma swMidJ2_seamFrameCLM_apply (sgn : Bool) (w : Euc 2) :
    swMidJ2_seamFrameCLM sgn w = WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0] := rfl

lemma swMidJ2_seamFrameCLM_norm (sgn : Bool) (w : Euc 2) :
    ‖swMidJ2_seamFrameCLM sgn w‖ = ‖w‖ := by
  have hsq : ‖swMidJ2_seamFrameCLM sgn w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [swMidJ2_seamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hs := childBWireSgnVal_sq sgn
    linear_combination (w 1 ^ 2) * hs
  nlinarith only [hsq, norm_nonneg (swMidJ2_seamFrameCLM sgn w), norm_nonneg w]

lemma swMidJ2_seamFrameCLM_bijective (sgn : Bool) :
    Function.Bijective (swMidJ2_seamFrameCLM sgn) := by
  refine ⟨fun x y h => ?_, fun y => ⟨WithLp.toLp 2 ![y 1, childBWireSgnVal sgn * y 0], ?_⟩⟩
  · have h0 := congrArg (fun v : Euc 2 => v 0) h
    have h1 := congrArg (fun v : Euc 2 => v 1) h
    simp only [swMidJ2_seamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · exact h1
    · exact mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) h0
  · ext i; fin_cases i
    · change childBWireSgnVal sgn * (childBWireSgnVal sgn * y 0) = y 0
      rw [← mul_assoc]; have hs := childBWireSgnVal_sq sgn; nlinarith only [hs]
    · rfl

lemma swMidJ2_mem_torusBox4D_of_merTube {α_lo α_hi ψ_lim r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (h1 : α_lo ≤ α) (h2 : α ≤ α_hi) (h3 : |ψ| ≤ ψ_lim) (h4 : r_lo ≤ ‖v‖) (h5 : ‖v‖ ≤ r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi := by
  rw [cdx25B2_torusBox4D_mem_iff]
  exact ⟨α, ψ, v, h1, h2, h3, h4, h5, by rw [s31cMerTubeChart4D_apply]; rfl⟩

/-- **First Half of Staircase (`S1..S5`, `swMidJ2_farStaircase_4D`)**:
Connects `(α_exit + sgnVal * δ_w * w 1, δ_w * w 0, r_end • u)` through `Box4 ∪ L_far`
to `(α₅, δ_w * w 0, (1 + 3μ/16 + sgn_u * δ_w * w 1) • u)` with `1 < α₅ < 3/2`,
every point of `A15 '' cdx25B_annulus` having `1 < α` and `‖v‖ ≤ 1 + μ/4`,
and every point of `A15 '' cdx25B_openAnnulus` having `α₅ < α` or `‖v‖ < 1 + 3μ/16 - δ_w`! -/
theorem swMidJ2_farStaircase_4D
    {μ e_seam α_exit r_end δ_w_max : ℝ} (sgn : Bool)
    (hμ0 : 0 < μ) (hμ16 : μ ≤ 1 / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hα_lo : (5 / 2 : ℝ) ≤ α_exit) (hα_hi : α_exit < Real.pi - 1 / 16)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδwmax0 : 0 < δ_w_max) :
    let sgn_u : ℝ := -(childBWireSgnVal sgn)
    let r_horiz : ℝ := 1 + (3 / 16 : ℝ) * μ
    ∃ δ_far_lim : ℝ, 0 < δ_far_lim ∧ δ_far_lim ≤ δ_w_max ∧ δ_far_lim ≤ e_seam / 8 ∧ δ_far_lim ≤ μ / 128 ∧
      ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_far_lim →
        ∃ (α₅ : ℝ) (A15 : Cdx25B2RegularAnnulus Euc4),
          1 < α₅ ∧ α₅ < 3 / 2 ∧
          (∀ q : attachingRegion,
            A15.F (handleToEuc4 q.1) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1,
                 r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A15.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α₅, 0 + δ_w * q.1.2.1 0],
                 (r_horiz + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1))) ∧
          (∀ z ∈ A15.F '' cdx25B_annulus,
            (z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
             z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
            1 < Real.arccos (-(torusThickInvTheta z) 0) ∧
            ‖torusThickInvV z‖ ≤ 1 + μ / 4) ∧
          (∀ z ∈ A15.F '' cdx25B_openAnnulus,
            α₅ < Real.arccos (-(torusThickInvTheta z) 0) ∨ ‖torusThickInvV z‖ < r_horiz - δ_w) := by
  intro sgn_u r_horiz
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hLq1 : 0 < e_seam / 2 := half_pos he0
  have hLq2 : 0 < μ / 32 := by positivity
  obtain ⟨Q₁⟩ := cdx25B2_exists_quarterTurnData hLq1
  obtain ⟨Q₂⟩ := cdx25B2_exists_quarterTurnData hLq2
  let δ_far_lim : ℝ :=
    min δ_w_max (min (e_seam / 8) (min (μ / 128)
      (min (1 / (4 * Q₁.M_q)) (min (1 / (4 * Q₂.M_q)) (min (Q₁.α₁ / 4) (Q₂.α₁ / 4))))))
  have hδlim0 : 0 < δ_far_lim := by
    have := Q₁.hMq; have := Q₂.hMq; have := Q₁.hα1_pos; have := Q₂.hα1_pos
    exact lt_min hδwmax0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  refine ⟨δ_far_lim, hδlim0, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  intro δ_w hδw0 hδw_le
  have hδ_e : δ_w ≤ e_seam / 8 := hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_μ : δ_w ≤ μ / 128 := hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_M1 : δ_w ≤ 1 / (4 * Q₁.M_q) :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_M2 : δ_w ≤ 1 / (4 * Q₂.M_q) :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδ_a1 : δ_w ≤ Q₁.α₁ / 4 :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδ_a2 : δ_w ≤ Q₂.α₁ / 4 :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hsgn_u : |sgn_u| = 1 := by dsimp only [sgn_u]; rw [abs_neg, childBWireSgnVal_abs]
  have hQ1_a := Q₁.hα1_pos; have hQ1_a_le := Q₁.hα1_le; have hQ1_r0 := Q₁.hr1_nonneg; have hQ1_r_le := Q₁.hr1_le
  have hQ2_a := Q₂.hα1_pos; have hQ2_a_le := Q₂.hα1_le; have hQ2_r0 := Q₂.hr1_nonneg; have hQ2_r_le := Q₂.hr1_le
  let α₁ : ℝ := α_exit - (Q₁.r₁ + 2 * δ_w)
  let r₁ : ℝ := r_end - Q₁.α₁
  let α₃ : ℝ := 3 / 2 - Q₂.α₁
  let r₃ : ℝ := r₁ + (Q₂.r₁ + 2 * δ_w)
  let r₄ : ℝ := r_horiz - Q₂.α₁
  let α₅ : ℝ := α₃ - (Q₂.r₁ + 2 * δ_w)
  have hα1_eq : α₁ = α_exit - (Q₁.r₁ + 2 * δ_w) := rfl
  have hr1_eq : r₁ = r_end - Q₁.α₁ := rfl
  have hα3_eq : α₃ = 3 / 2 - Q₂.α₁ := rfl
  have hr3_eq : r₃ = r₁ + (Q₂.r₁ + 2 * δ_w) := rfl
  have hr_horiz_eq : r_horiz = 1 + (3 / 16 : ℝ) * μ := rfl
  have hr4_eq : r₄ = r_horiz - Q₂.α₁ := rfl
  have hα5_eq : α₅ = α₃ - (Q₂.r₁ + 2 * δ_w) := rfl
  have hα1_gt2 : 2 + δ_w < α₁ := by linarith
  have hr1_lo : 1 + e_seam / 2 < r₁ - δ_w := by linarith
  have hr1_hi : r₁ + δ_w < r_end := by linarith
  have hr3_lt_r4 : r₃ + δ_w < r₄ := by linarith
  have hα5_gt1 : 1 < α₅ := by linarith
  have hα5_lt : α₅ < 3 / 2 := by linarith
  -- Build S1..S5:
  obtain ⟨S1, hS1_in, hS1_out, hS1_bd⟩ :=
    cdx25B2_corner_tube4D .downToLeft Q₁ (α_start := α_exit) (ψ₀ := 0) (r_start := r_end)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M1 hsgn_u
      (by simp; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨S2, hS2_in, hS2_out, hS2_bd⟩ :=
    cdx25B2_horiz_tube4D (α_start := α₁) (α_end := 3 / 2) (ψ_start := 0) (ψ_end := 0)
      (r₀ := r₁) (δ_w := δ_w) (sgn_r := sgn_u) (by linarith) hδw0 hsgn_u
      (by norm_num) (by linarith) (by simp; linarith) (by linarith) (by linarith)
  obtain ⟨S3, hS3_in, hS3_out, hS3_bd⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q₂ (α_start := 3 / 2) (ψ₀ := 0) (r_start := r₁)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M2 hsgn_u
      (by simp; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨S4, hS4_in, hS4_out, hS4_bd⟩ :=
    cdx25B2_vert_tube4D 0 false (α₀ := α₃) (ψ₀ := 0) (r_start := r₃) (r_end := r₄)
      (δ_1 := δ_w) (δ_2 := δ_w) (sgn_α := sgn_u) (by linarith) hδw0 hδw0 hsgn_u
      (by rw [max_self]; linarith) (by rw [max_self]; linarith)
      (by rw [max_self]; simp; linarith) (by linarith) (by linarith)
  obtain ⟨S5, hS5_in, hS5_out, hS5_bd⟩ :=
    cdx25B2_corner_tube4D .upToLeft Q₂ (α_start := α₃) (ψ₀ := 0) (r_start := r₄)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M2 hsgn_u
      (by simp; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hcoord : ∀ {α ψ : ℝ} {v : Euc 2}, 0 < α → α < Real.pi → |ψ| ≤ 1 / 2 → ‖v‖ < 2 →
      Real.arccos (-(torusThickInvTheta (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) 0) = α ∧
      ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))‖ = ‖v‖ :=
    fun h1 h2 h3 h4 => let hc := swMidJ2_merTube_coords h1 h2 h3 h4; ⟨hc.2.2.2.1, hc.2.2.2.2.2⟩
  -- Join S1 ++ S2:
  let V12 := swMidJ2_torusOpenBox (α₁ - δ_w / 2) (α₁ + δ_w / 2) (2 * δ_w) (1 + e_seam / 2) r_end
  have hSep12 : Disjoint (S1.F '' cdx25B_openAnnulus) (S2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, hEq⟩
    obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, hgt1⟩, hF1⟩ := hS1_bd z1 ⟨hz1.1, hz1.2.1.le, hz1.2.2⟩
    obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2
    have hc1 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
    have hc2 := hcoord (by linarith) (by linarith)
      (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    rw [← hF1] at hc1; rw [← hF2, hEq] at hc2
    linarith [hgt1 hz1, hc1.1, hc2.1]
  have hSeam12 : ∀ q : attachingRegion, S2.F (handleToEuc4 q.1) ∈ V12 := fun q => by
    rw [hS2_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r₁ + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r₁ + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) ?_ (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
    rw [zero_add, abs_mul, abs_of_pos hδw0]; nlinarith
  obtain ⟨A12, hA12_in, hA12_out, hA12_ann, hA12_open⟩ :=
    cdx25B2_join_annuli S1 S2 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hS1_out q, hS2_in q]) hSep12 hSeam12
  -- Join A12 ++ S3:
  let V23 := swMidJ2_torusOpenBox (3 / 2 - δ_w / 2) (3 / 2 + δ_w / 2) (1 / 8) (1 + e_seam / 2) (r₁ + 2 * δ_w)
  have hSep23 : Disjoint (A12.F '' cdx25B_openAnnulus) (S3.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z3, hz3, rfl⟩
    obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3
    have hc3 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
    rw [← hF3] at hc3
    rcases hA12_open hz1 with (⟨z1, hz1', hEq⟩ | hzV) | ⟨z2, hz2', hEq⟩
    · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
      have hc1 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
      rw [← hF1, hEq] at hc1; linarith [hc1.1, hc3.1]
    · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV
      linarith [haV_eq, hc3.1]
    · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, hgt2, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ :=
        hS2_bd z2 ⟨hz2'.1, hz2'.2.1.le, hz2'.2.2⟩
      have hc2 := hcoord (by linarith) (by linarith)
        (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
      rw [← hF2, hEq] at hc2; linarith [hgt2 hz2', hc2.1, hc3.1]
  have hSeam23 : ∀ q : attachingRegion, S3.F (handleToEuc4 q.1) ∈ V23 := fun q => by
    rw [hS3_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r₁ + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r₁ + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) ?_ (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A13, hA13_in, hA13_out, hA13_ann, hA13_open⟩ :=
    cdx25B2_join_annuli A12 S3 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA12_out q, hS2_out q, hS3_in q]) hSep23 hSeam23
  -- Join A13 ++ S4:
  let V34 := swMidJ2_torusOpenBox (α₃ - 2 * δ_w) (α₃ + 2 * δ_w) (1 / 8) (r₃ - δ_w) (r₃ + δ_w)
  have hSep34 : Disjoint (A13.F '' cdx25B_openAnnulus) (S4.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z4, hz4, rfl⟩
    obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, _, hF4⟩ := hS4_bd z4 hz4
    rw [max_self] at ha4 hp4
    have hc4 := hcoord (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2])
      (by rw [sub_zero] at hp4; linarith) (by linarith)
    rw [← hF4] at hc4
    rcases hA13_open hz1 with (hz12 | hzV23) | ⟨z3, hz3', hEq⟩
    · rcases hA12_ann hz12 with (⟨z1, hz1', hEq⟩ | hzV12) | ⟨z2, hz2', hEq⟩
      · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
        have hc1 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
        rw [← hF1, hEq] at hc1; linarith [(abs_le.mp ha4).2, hc1.1, hc4.1]
      · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
        linarith [(abs_le.mp ha4).2, haV_eq, hc4.1]
      · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
        have hc2 := hcoord (by linarith) (by linarith)
          (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
        rw [← hF2, hEq] at hc2; linarith [(abs_le.mp ha4).2, hc2.1, hc4.1]
    · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
      linarith [hvV_eq, hc4.2]
    · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, hlt3⟩, hF3⟩ :=
        hS3_bd z3 ⟨hz3'.1, hz3'.2.1.le, hz3'.2.2⟩
      have hc3 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
      rw [← hF3, hEq] at hc3; linarith [hlt3 hz3', hc3.2, hc4.2]
  have hSeam34 : ∀ q : attachingRegion, S4.F (handleToEuc4 q.1) ∈ V34 := fun q => by
    rw [hS4_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r₃ • q.1.1.1‖ = r₃ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith [(abs_le.mp hterm).1]) (by linarith [(abs_le.mp hterm).2]) ?_
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A14, hA14_in, hA14_out, hA14_ann, hA14_open⟩ :=
    cdx25B2_join_annuli A13 S4 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA13_out q, hS3_out q, hS4_in q]) hSep34 hSeam34
  -- Join A14 ++ S5:
  let V45 := swMidJ2_torusOpenBox (α₃ - 2 * δ_w) (α₃ + 2 * δ_w) (1 / 8) (r₄ - δ_w) (r₄ + δ_w)
  have hSep45 : Disjoint (A14.F '' cdx25B_openAnnulus) (S5.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z5, hz5, rfl⟩
    obtain ⟨a5, p5, v5, hp5, ⟨ha5_lo, ha5_hi, hr5_lo, hr5_hi, _⟩, hF5⟩ := hS5_bd z5 hz5
    have hc5 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp5; linarith) (by linarith)
    rw [← hF5] at hc5
    rcases hA14_open hz1 with (hz13 | hzV34) | ⟨z4, hz4', hEq⟩
    · rcases hA13_ann hz13 with (hz12 | hzV23) | ⟨z3, hz3', hEq⟩
      · rcases hA12_ann hz12 with (⟨z1, hz1', hEq⟩ | hzV12) | ⟨z2, hz2', hEq⟩
        · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
          have hc1 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
          rw [← hF1, hEq] at hc1; linarith [hc1.1, hc5.1]
        · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
            swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
          linarith [haV_eq, hc5.1]
        · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
          have hc2 := hcoord (by linarith) (by linarith)
            (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
          rw [← hF2, hEq] at hc2; linarith [hc2.1, hc5.1]
      · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
        linarith [hvV_eq, hc5.2]
      · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3'
        have hc3 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
        rw [← hF3, hEq] at hc3; linarith [hc3.2, hc5.2]
    · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV34
      linarith [hvV_eq, hc5.2]
    · obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, hlt4, hF4⟩ :=
        hS4_bd z4 ⟨hz4'.1, hz4'.2.1.le, hz4'.2.2⟩
      rw [max_self] at ha4 hp4
      have hc4 := hcoord (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2])
        (by rw [sub_zero] at hp4; linarith) (by linarith)
      rw [← hF4, hEq] at hc4; linarith [hlt4 hz4', hc4.2, hc5.2]
  have hSeam45 : ∀ q : attachingRegion, S5.F (handleToEuc4 q.1) ∈ V45 := fun q => by
    rw [hS5_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r₄ • q.1.1.1‖ = r₄ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith [(abs_le.mp hterm).1]) (by linarith [(abs_le.mp hterm).2]) ?_
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A15, hA15_in, hA15_out, hA15_ann, hA15_open⟩ :=
    cdx25B2_join_annuli A14 S5 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA14_out q, hS4_out q, hS5_in q]; simp only [Bool.false_eq_true, ↓reduceIte]) hSep45 hSeam45
  refine ⟨α₅, A15, hα5_gt1, hα5_lt, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hA15_in q, hA14_in q, hA13_in q, hA12_in q, hS1_in q]
    refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ rfl)
    ext i; fin_cases i
    · change α_exit - -(childBWireSgnVal sgn) * δ_w * q.1.2.1 1 =
        α_exit + δ_w * (childBWireSgnVal sgn * q.1.2.1 1); ring
    · change 0 + δ_w * q.1.2.1 0 = 0 + δ_w * q.1.2.1 0; rfl
  · intro q
    rw [hA15_out q, hS5_out q]
    dsimp only [α₅, r₄]
    exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
      (Prod.ext rfl (congrArg (· • q.1.1.1) (by ring)))
  · intro z hz
    rcases hA15_ann hz with (hz14 | hzV45) | ⟨z5, hz5', rfl⟩
    · rcases hA14_ann hz14 with (hz13 | hzV34) | ⟨z4, hz4', rfl⟩
      · rcases hA13_ann hz13 with (hz12 | hzV23) | ⟨z3, hz3', rfl⟩
        · rcases hA12_ann hz12 with (⟨z1, hz1', rfl⟩ | hzV12) | ⟨z2, hz2', rfl⟩
          · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
            rw [sub_zero] at hp1
            have hc1 := hcoord (by linarith) (by linarith) (by linarith) (by linarith)
            rw [hF1]
            exact ⟨Or.inr (swMidJ2_mem_torusBox4D_of_merTube (by linarith) ha1_hi (by linarith) (by linarith) hr1_b),
              by rw [hc1.1]; linarith, by rw [hc1.2]; linarith⟩
          · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
              swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
            exact ⟨Or.inr (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
              (by linarith) (by linarith) hpV.le hr1.le hr2.le),
              by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
          · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
            simp only [min_self, max_self] at hp2_lo hp2_hi
            have hp2_abs : |p2| ≤ δ_w := abs_le.mpr ⟨by linarith, by linarith⟩
            have hc2 := hcoord (by linarith) (by linarith) (by linarith) (by linarith)
            rw [hF2]
            refine ⟨?_, by rw [hc2.1]; linarith, by rw [hc2.2]; linarith⟩
            by_cases h2 : 2 ≤ a2
            · exact Or.inr (swMidJ2_mem_torusBox4D_of_merTube h2 (by linarith) (by linarith) (by linarith) (by linarith))
            · exact Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
        · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
            swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
          exact ⟨Or.inl (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
            (by linarith) (by linarith) hpV.le hr1.le (by linarith)),
            by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
        · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3'
          rw [sub_zero] at hp3
          have hc3 := hcoord (by linarith) (by linarith) (by linarith) (by linarith)
          rw [hF3]
          exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith)), by rw [hc3.1]; linarith, by rw [hc3.2]; linarith⟩
      · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV34
        exact ⟨Or.inl (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
          (by linarith) (by linarith) hpV.le (by linarith) (by linarith)),
          by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
      · obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, _, hF4⟩ := hS4_bd z4 hz4'
        rw [max_self] at ha4 hp4; rw [sub_zero] at hp4
        have hc4 := hcoord (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2]) (by linarith) (by linarith)
        rw [hF4]
        exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith [(abs_le.mp ha4).1])
          (by linarith [(abs_le.mp ha4).2]) (by linarith) (by linarith) (by linarith)),
          by rw [hc4.1]; linarith [(abs_le.mp ha4).1], by rw [hc4.2]; linarith⟩
    · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV45
      exact ⟨Or.inl (by rw [hEq]; exact swMidJ2_mem_torusBox4D_of_merTube
        (by linarith) (by linarith) hpV.le (by linarith) (by linarith)),
        by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
    · obtain ⟨a5, p5, v5, hp5, ⟨ha5_lo, ha5_hi, hr5_lo, hr5_hi, _⟩, hF5⟩ := hS5_bd z5 hz5'
      rw [sub_zero] at hp5
      have hc5 := hcoord (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hF5]
      exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)), by rw [hc5.1]; linarith, by rw [hc5.2]; linarith⟩
  · intro z hz
    rcases hA15_open hz with (hz14 | hzV45) | ⟨z5, hz5', rfl⟩
    · rcases hA14_ann hz14 with (hz13 | hzV34) | ⟨z4, hz4', rfl⟩
      · rcases hA13_ann hz13 with (hz12 | hzV23) | ⟨z3, hz3', rfl⟩
        · rcases hA12_ann hz12 with (⟨z1, hz1', rfl⟩ | hzV12) | ⟨z2, hz2', rfl⟩
          · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
            have hc1 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
            left; rw [hF1, hc1.1]; linarith
          · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
              swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
            left; rw [haV_eq]; linarith
          · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
            have hc2 := hcoord (by linarith) (by linarith)
              (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
            left; rw [hF2, hc2.1]; linarith
        · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
            swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
          right; rw [hvV_eq]; linarith
        · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3'
          have hc3 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
          right; rw [hF3, hc3.2]; linarith
      · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV34
        right; rw [hvV_eq]; linarith
      · obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, _, hF4⟩ := hS4_bd z4 hz4'
        rw [max_self] at ha4 hp4
        have hc4 := hcoord (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2])
          (by rw [sub_zero] at hp4; linarith) (by linarith)
        left; rw [hF4, hc4.1]; linarith [(abs_le.mp ha4).1]
    · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV45
      left; rw [haV_eq]; linarith
    · obtain ⟨a5, p5, v5, hp5, ⟨ha5_lo, ha5_hi, hr5_lo, hr5_hi, hgt5⟩, hF5⟩ :=
        hS5_bd z5 ⟨hz5'.1, hz5'.2.1.le, hz5'.2.2⟩
      have hc5 := hcoord (by linarith) (by linarith) (by rw [sub_zero] at hp5; linarith) (by linarith)
      left; rw [hF5, hc5.1]; linarith [hgt5 hz5']

end FarStaircase

#print axioms Poincare4DModern.Core.swMidJ2_seamFrameCLM_bijective
#print axioms Poincare4DModern.Core.swMidJ2_farStaircase_4D

end Poincare4DModern.Core
