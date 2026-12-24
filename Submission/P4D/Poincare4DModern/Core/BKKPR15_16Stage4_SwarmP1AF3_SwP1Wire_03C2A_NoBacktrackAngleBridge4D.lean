/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A1_ExactSlideAndTurn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# No-Backtrack General-Angle Euclidean Bridge (`SwP1Wire_03C2A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A_NoBacktrackAngleBridge4D`)

Compact (`≤ 26 KB`) Euclidean bridge `A_turn + A_0 (a_mid → p₀_far) + A_1..A_4 (in K_far)`
over `SwP1Wire_03C2A0`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **No-Backtrack General-Angle Euclidean Bridge (`swP1Wire03C2A_noBacktrack_angleBridge_euc4`)**. -/
theorem swP1Wire03C2A_noBacktrack_angleBridge_euc4
    (isB sgn : Bool) (θ_exit φ_exit : ℝ) (a_tgt : Euc 2) {r_turn_cap : ℝ}
    (hrturn0 : 0 < r_turn_cap)
    (hθ_lo : -Real.pi + 3 / 8 ≤ θ_exit) (hθ_hi : θ_exit ≤ 7 / 16)
    (hφ_lt : |φ_exit| < Real.pi - 1 / 4)
    (hNoBack :
      (isB = false → (sgn = true → φ_exit ≤ -(3 / 4)) ∧ (sgn = false → (3 / 4) ≤ φ_exit)) ∧
      (isB = true → (sgn = true → θ_exit ≤ -(3 / 4)) ∧ (sgn = false → -(1 / 2) ≤ θ_exit ∧ (3 / 4) ≤ |φ_exit|)))
    (ht0 : |a_tgt 0| ≤ 7 / 16) (ht1 : |a_tgt 1| ≤ 7 / 16)
    (ht_out : (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2)
    (O_extra : Set (Euc 2)) (hOex_open : IsOpen O_extra)
    (hOex_cor : ∀ a ∈ swP1Wire03C2A0Corridor isB sgn θ_exit φ_exit,
      |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 → a ∈ O_extra) :
    let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit, φ_exit]
    let s_dir : ℝ := if sgn then 1 else -1
    let exitAng : ℝ := if isB then θ_exit else φ_exit
    let otherAng : ℝ := if isB then φ_exit else θ_exit
    ∃ (K_ang K_far : Set (Euc 2)) (q_max δ_max : ℝ),
      IsCompact K_ang ∧ IsCompact K_far ∧ K_far ⊆ K_ang ∧ 0 < q_max ∧ 0 < δ_max ∧
      (∀ a ∈ K_ang, |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8 ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
        (⟨rotAngle2D (a 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl ∧ a ∈ O_extra) ∧
      (∀ a ∈ K_far, 0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
        (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|) ∧
      ∀ {R_v δ_r q₁ δ_qb R_hi : ℝ},
        1 < R_v - 2 * δ_r → R_v + δ_r < R_hi → R_hi < 3 / 2 →
        0 < δ_r → δ_r ≤ min (1 / 16) δ_max →
        0 < q₁ → q₁ ≤ q_max → 0 < δ_qb → δ_qb ≤ δ_r / 8 →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            sub24Prot_torAngleChart (A.F (handleToEuc4 q.1)) =
              if isB then
                torusThickMap (rotAngle2D θ_exit torusBaseE0)
                  (rotAngle2D (q₁ * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
                  ((R_v + δ_qb * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
                  (rotAngle2D φ_exit torusBaseE0)
                  ((R_v + δ_qb * q.1.2.1 1) • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              euc2ProdToEuc4 (a_tgt +
                (if isB then WithLp.toLp 2 ![-s_dir * δ_qb * q.1.2.1 1, q₁ * q.1.2.1 0]
                 else WithLp.toLp 2 ![q₁ * q.1.2.1 0, -s_dir * δ_qb * q.1.2.1 1]),
                R_hi • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            a_tgt + (if isB then WithLp.toLp 2 ![-s_dir * δ_qb * q.1.2.1 1, q₁ * q.1.2.1 0]
                     else WithLp.toLp 2 ![q₁ * q.1.2.1 0, -s_dir * δ_qb * q.1.2.1 1]) ∈ K_far) ∧
          (∀ z ∈ cdx25B_annulus,
            let a := (euc4ToEuc2Prod (A.F z)).1; let v := (euc4ToEuc2Prod (A.F z)).2
            a ∈ K_ang ∧ R_v - δ_qb ≤ ‖v‖ ∧ ‖v‖ ≤ R_hi ∧
            (R_v + δ_r / 4 < ‖v‖ ∨ 0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng)) ∧
            (1 < ‖(euc4ToEuc2Prod z).1‖ → R_v + δ_r / 4 < ‖v‖ ∨ 0 < s_dir * ((if isB then a 0 else a 1) - exitAng)) ∧
            (a ∈ K_far ∨ (‖a - a_start‖ < r_turn_cap ∧ 0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng))) ∧
            (1 < ‖(euc4ToEuc2Prod z).1‖ →
              a ∈ K_far ∨ (‖a - a_start‖ < r_turn_cap ∧ 0 < s_dir * ((if isB then a 0 else a 1) - exitAng)))) := by
  intro a_start s_dir exitAng otherAng
  have hsdir_sq : s_dir ^ 2 = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  have hsdir_abs : |s_dir| = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  obtain ⟨r_b, d_far, r_far, p₀_far, p_pre, p₁, p₂, p₃, P_base, P_far,
    hrb0, hdfar0, hdfar_turn, hdfar_rb, _, hrfar0, hrfar_dfar, _, hp0_eq,
    hPbase_cpt, hPfar_cpt, hstart_mem, hSeg0, hSeg1, hSeg2, hSeg3, hSeg4, hKfar_sub_open, hKang_good, hKfar_sep⟩ :=
    swP1Wire03C2A0_noBacktrack_pathCompacts isB sgn θ_exit φ_exit a_tgt hrturn0 hθ_lo hθ_hi hφ_lt hNoBack ht0 ht1 ht_out O_extra hOex_open hOex_cor
  let K_ang : Set (Euc 2) := Metric.cthickening (r_b / 2) P_base
  let K_far : Set (Euc 2) := Metric.cthickening r_far P_far
  let q_max : ℝ := min (r_far / 8) (1 / 16)
  let δ_max : ℝ := min (r_far / 16) (1 / 16)
  refine ⟨K_ang, K_far, q_max, δ_max, hPbase_cpt.cthickening, hPfar_cpt.cthickening,
    hKfar_sub_open.trans (Metric.thickening_subset_cthickening _ _), lt_min (by positivity) (by norm_num),
    lt_min (by positivity) (by norm_num), hKang_good, hKfar_sep, ?_⟩
  intro R_v δ_r q₁ δ_qb R_hi hRv_lo hRv_hi _hRhi_lt hδr0 hδr_le hq₁0 hq₁_le hδqb0 hδqb_le
  let a_q : ℝ := δ_r / 2
  have haq0 : 0 < a_q := half_pos hδr0
  have hδr_max : δ_r ≤ δ_max := hδr_le.trans (min_le_right _ _)
  have haq_rfar : a_q ≤ r_far / 32 := by have := hδr_max.trans (min_le_left _ _); dsimp only [a_q]; linarith
  let s₂₀ : ℝ := exitAng + s_dir * a_q
  let a_mid : Euc 2 := if isB then WithLp.toLp 2 ![s₂₀, φ_exit] else WithLp.toLp 2 ![θ_exit, s₂₀]
  obtain ⟨A_turn, hTurn_in, hTurn_out, hTurn_bd⟩ := swP1Wire03C2A1_quarterTurn_euc4 isB sgn θ_exit φ_exit
    hrfar0 hRv_lo hδr0 (hδr_le.trans (min_le_left _ _)) (hδr_max.trans (min_le_left _ _))
    hq₁0 (hq₁_le.trans (min_le_left _ _)) hδqb0 hδqb_le
  let L_sl : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if isB then if i = 0 then (-s_dir * δ_qb) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) else q₁ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else if i = 0 then q₁ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) else (-s_dir * δ_qb) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))
  have hLsl_apply : ∀ v : Euc 2, L_sl v =
      if isB then WithLp.toLp 2 ![-s_dir * δ_qb * v 1, q₁ * v 0] else WithLp.toLp 2 ![q₁ * v 0, -s_dir * δ_qb * v 1] := fun v => by
    cases isB <;> (ext i; fin_cases i <;> simp [L_sl, mul_assoc])
  have hLsl_bij : Function.Bijective L_sl := by
    have hinj : Function.Injective L_sl := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h0 := congrArg (fun x : Euc 2 => x 0) hv; have h1' := congrArg (fun x : Euc 2 => x 1) hv
      rw [hLsl_apply] at h0 h1'; simp only [PiLp.zero_apply] at h0 h1'
      have hs : -s_dir ≠ 0 := by dsimp only [s_dir]; cases sgn <;> norm_num
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
        ext i; fin_cases i; exact (mul_eq_zero.mp h0).resolve_left hq₁0.ne'; exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hs hδqb0.ne')
      · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
        ext i; fin_cases i; exact (mul_eq_zero.mp h1').resolve_left hq₁0.ne'; exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs hδqb0.ne')
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLsl_norm : ‖L_sl‖ < r_far / 2 := by
    have hbd : ‖L_sl‖ ≤ q₁ + δ_qb := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      have hv0 : |v 0| ≤ ‖v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0
      have hv1 : |v 1| ≤ ‖v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1
      have hsq : ‖L_sl v‖ ^ 2 = (q₁ * v 0) ^ 2 + (δ_qb * v 1) ^ 2 := by
        rw [hLsl_apply]; cases isB
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; linear_combination (δ_qb * v 1) ^ 2 * hsdir_sq
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; linear_combination (δ_qb * v 1) ^ 2 * hsdir_sq
      have h1 : (q₁ * v 0) ^ 2 ≤ (q₁ * ‖v‖) ^ 2 := by rw [mul_pow, mul_pow, ← sq_abs (v 0)]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv0 2) (sq_nonneg _)
      have h2 : (δ_qb * v 1) ^ 2 ≤ (δ_qb * ‖v‖) ^ 2 := by rw [mul_pow, mul_pow, ← sq_abs (v 1)]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv1 2) (sq_nonneg _)
      have hle2 : ‖L_sl v‖ ^ 2 ≤ ((q₁ + δ_qb) * ‖v‖) ^ 2 := by nlinarith only [hsq, h1, h2, hq₁0, hδqb0, norm_nonneg v]
      nlinarith only [hle2, norm_nonneg (L_sl v), mul_nonneg (by linarith : 0 ≤ q₁ + δ_qb) (norm_nonneg v)]
    have hq_b : q₁ ≤ r_far / 8 := hq₁_le.trans (min_le_left _ _)
    have hδ_b : δ_qb ≤ r_far / 128 := by have := hδr_max.trans (min_le_left _ _); linarith
    linarith
  let R0 : ℝ := R_v + a_q; let dR : ℝ := (R_hi - R0) / 6
  have hdR0 : 0 < dR := by dsimp only [dR, R0, a_q]; linarith
  have h6dR : R0 + 6 * dR = R_hi := by dsimp only [dR]; ring
  have hR0_pos : 0 < R0 := by dsimp only [R0, a_q]; linarith
  obtain ⟨A0, hA0_in, hA0_out, hA0_bd⟩ := swP1Wire03C2A1_exactStraightSlide_euc4 a_mid p₀_far L_sl hLsl_bij (R₁ := R0) (R₂ := R0 + dR) hR0_pos (by linarith)
  obtain ⟨A10, hA10_in, hA10_out, hA10_bd⟩ := swP1Wire02_straightSlide_euc4 p₀_far p_pre L_sl hLsl_bij (R₁ := R0 + dR) (R₂ := R0 + 2 * dR) (by linarith) (by linarith)
  obtain ⟨A1, hA1_in, hA1_out, hA1_bd⟩ := swP1Wire02_straightSlide_euc4 p_pre p₁ L_sl hLsl_bij (R₁ := R0 + 2 * dR) (R₂ := R0 + 3 * dR) (by linarith) (by linarith)
  obtain ⟨A2, hA2_in, hA2_out, hA2_bd⟩ := swP1Wire02_straightSlide_euc4 p₁ p₂ L_sl hLsl_bij (R₁ := R0 + 3 * dR) (R₂ := R0 + 4 * dR) (by linarith) (by linarith)
  obtain ⟨A3, hA3_in, hA3_out, hA3_bd⟩ := swP1Wire02_straightSlide_euc4 p₂ p₃ L_sl hLsl_bij (R₁ := R0 + 4 * dR) (R₂ := R0 + 5 * dR) (by linarith) (by linarith)
  obtain ⟨A4, hA4_in, hA4_out, hA4_bd⟩ := swP1Wire02_straightSlide_euc4 p₃ a_tgt L_sl hLsl_bij (R₁ := R0 + 5 * dR) (R₂ := R_hi) (by linarith) (by linarith [h6dR, hdR0])
  have hSeg_far : ∀ {u v : Euc 2}, ((fun t : ℝ => (1 - t) • u + t • v) '' Icc (0 : ℝ) 1) ⊆ P_far →
      ∀ (A : Cdx25B2RegularAnnulus Euc4),
      (∀ z ∈ cdx25B_annulus, ∃ t ∈ Icc (0 : ℝ) 1, ‖(euc4ToEuc2Prod (A.F z)).1 - ((1 - t) • u + t • v)‖ ≤ ‖L_sl‖) →
      ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A.F z)).1 ∈ Metric.thickening r_far P_far := fun {u v} hsub _ hbd z hz => by
    obtain ⟨t, ht, hdist⟩ := hbd z hz
    exact Metric.mem_thickening_iff.mpr ⟨(1 - t) • u + t • v, hsub ⟨t, ht, rfl⟩, by rw [dist_eq_norm]; linarith⟩
  have hA10_far := hSeg_far hSeg0 A10 (fun z hz => (hA10_bd z hz).1)
  have hA1_far := hSeg_far hSeg1 A1 (fun z hz => (hA1_bd z hz).1)
  have hA2_far := hSeg_far hSeg2 A2 (fun z hz => (hA2_bd z hz).1)
  have hA3_far := hSeg_far hSeg3 A3 (fun z hz => (hA3_bd z hz).1)
  have hA4_far := hSeg_far hSeg4 A4 (fun z hz => (hA4_bd z hz).1)
  have hq_mem : ∀ q : attachingRegion, handleToEuc4 q.1 ∈ cdx25B_annulus := fun q => by
    simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
  obtain ⟨A11, h11_in, h11_out, h11_sub, _, h11_bd⟩ := swP1Wire03_join_euc_vertical A10 A1 Metric.isOpen_thickening
    (fun q => by rw [hA10_out q, hA1_in q]) (fun z hz => (hA10_bd z hz).2) (fun z hz => (hA1_bd z hz).2)
    (fun q => hA1_far _ (hq_mem q)) (by linarith) (by linarith)
  have h11_far : ∀ w ∈ A11.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ Metric.thickening r_far P_far := fun w hw => by
    rcases h11_sub hw with (⟨z, hz, rfl⟩ | hV) | ⟨z, hz, rfl⟩; exact hA10_far z hz; exact hV.1; exact hA1_far z hz
  obtain ⟨A12, h12_in, h12_out, h12_sub, _, h12_bd⟩ := swP1Wire03_join_euc_vertical A11 A2 Metric.isOpen_thickening
    (fun q => by rw [h11_out q, hA1_out q, hA2_in q]) h11_bd (fun z hz => (hA2_bd z hz).2)
    (fun q => hA2_far _ (hq_mem q)) (by linarith) (by linarith)
  have h12_far : ∀ w ∈ A12.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ Metric.thickening r_far P_far := fun w hw => by
    rcases h12_sub hw with (h1 | hV) | ⟨z, hz, rfl⟩; exact h11_far w h1; exact hV.1; exact hA2_far z hz
  obtain ⟨A13, h13_in, h13_out, h13_sub, _, h13_bd⟩ := swP1Wire03_join_euc_vertical A12 A3 Metric.isOpen_thickening
    (fun q => by rw [h12_out q, hA2_out q, hA3_in q]) h12_bd (fun z hz => (hA3_bd z hz).2)
    (fun q => hA3_far _ (hq_mem q)) (by linarith) (by linarith)
  have h13_far : ∀ w ∈ A13.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ Metric.thickening r_far P_far := fun w hw => by
    rcases h13_sub hw with (h1 | hV) | ⟨z, hz, rfl⟩; exact h12_far w h1; exact hV.1; exact hA3_far z hz
  obtain ⟨A_far, hFar_in, hFar_out, hFar_sub, _, hFar_bd⟩ := swP1Wire03_join_euc_vertical A13 A4 Metric.isOpen_thickening
    (fun q => by rw [h13_out q, hA3_out q, hA4_in q]) h13_bd (fun z hz => (hA4_bd z hz).2)
    (fun q => hA4_far _ (hq_mem q)) (by linarith) (by linarith [h6dR, hdR0])
  have hFar_K : ∀ w ∈ A_far.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ K_far := fun w hw =>
    Metric.thickening_subset_cthickening _ _ (by rcases hFar_sub hw with (h1 | hV) | ⟨z, hz, rfl⟩; exact h13_far w h1; exact hV.1; exact hA4_far z hz)
  obtain ⟨A_slide, hSl_in, hSl_out, hSl_sub, _, hSl_bd⟩ := swP1Wire03_join_euc_vertical A0 A_far Metric.isOpen_thickening
    (fun q => by rw [hA0_out q, hFar_in q, h13_in q, h12_in q, h11_in q, hA10_in q]) (fun z hz => (hA0_bd z hz).2) hFar_bd
    (fun q => by rw [hFar_in q, h13_in q, h12_in q, h11_in q]; exact hA10_far _ (hq_mem q)) (by linarith) (by linarith [h6dR, hdR0])
  have hA0_good : ∀ z ∈ cdx25B_annulus,
      let a := (euc4ToEuc2Prod (A0.F z)).1
      ‖a - a_start‖ < r_turn_cap ∧ a ∈ Metric.thickening (r_b / 2) P_base ∧
      0 < s_dir * ((if isB then a 0 else a 1) - exitAng) := fun z hz => by
    obtain ⟨t, ht, hEq_a⟩ := (hA0_bd z hz).1
    have hn1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hz.2.2
    have hL_le : ‖L_sl (euc4ToEuc2Prod z).2‖ < r_far / 2 :=
      ((L_sl.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hz.2.2)).trans_lt hLsl_norm
    have hcenter_d : ‖((1 - t) • a_mid + t • p₀_far) - a_start‖ ≤ d_far := by
      have h1 : ‖a_mid - a_start‖ = a_q := by
        have hsq : ‖a_mid - a_start‖ ^ 2 = a_q ^ 2 := by
          cases isB
          · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [a_mid, a_start, s₂₀, exitAng, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith only [hsdir_sq]
          · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [a_mid, a_start, s₂₀, exitAng, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith only [hsdir_sq]
        nlinarith only [hsq, haq0, norm_nonneg (a_mid - a_start)]
      have h2 : ‖p₀_far - a_start‖ = d_far := by
        have hsq : ‖p₀_far - a_start‖ ^ 2 = d_far ^ 2 := by
          rw [hp0_eq]; cases isB
          · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [a_start, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith only [hsdir_sq]
          · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [a_start, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith only [hsdir_sq]
        nlinarith only [hsq, hdfar0, norm_nonneg (p₀_far - a_start)]
      rw [show ((1 - t) • a_mid + t • p₀_far) - a_start = (1 - t) • (a_mid - a_start) + t • (p₀_far - a_start) by module]
      have htri := norm_add_le ((1 - t) • (a_mid - a_start)) (t • (p₀_far - a_start))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1, h1, h2] at htri
      have haq_le_dfar : a_q ≤ d_far := by linarith [haq_rfar, hrfar_dfar]
      nlinarith only [htri, ht.1, ht.2, haq_le_dfar]
    have hdist_start : ‖(euc4ToEuc2Prod (A0.F z)).1 - a_start‖ < d_far + r_far / 2 := by
      rw [hEq_a, show ((1 - t) • a_mid + t • p₀_far) + L_sl (euc4ToEuc2Prod z).2 - a_start =
        (((1 - t) • a_mid + t • p₀_far) - a_start) + L_sl (euc4ToEuc2Prod z).2 by module]
      exact (norm_add_le _ _).trans_lt (by linarith)
    refine ⟨by linarith, Metric.mem_thickening_iff.mpr ⟨a_start, hstart_mem, by rw [dist_eq_norm]; linarith⟩, ?_⟩
    rw [hEq_a, hLsl_apply, hp0_eq]
    have hex : s_dir * ((if isB then (((1 - t) • a_mid + t • (if isB then WithLp.toLp 2 ![θ_exit + s_dir * d_far, φ_exit] else WithLp.toLp 2 ![θ_exit, φ_exit + s_dir * d_far])) + (if isB then WithLp.toLp 2 ![-s_dir * δ_qb * (euc4ToEuc2Prod z).2 1, q₁ * (euc4ToEuc2Prod z).2 0] else WithLp.toLp 2 ![q₁ * (euc4ToEuc2Prod z).2 0, -s_dir * δ_qb * (euc4ToEuc2Prod z).2 1])) 0
        else (((1 - t) • a_mid + t • (if isB then WithLp.toLp 2 ![θ_exit + s_dir * d_far, φ_exit] else WithLp.toLp 2 ![θ_exit, φ_exit + s_dir * d_far])) + (if isB then WithLp.toLp 2 ![-s_dir * δ_qb * (euc4ToEuc2Prod z).2 1, q₁ * (euc4ToEuc2Prod z).2 0] else WithLp.toLp 2 ![q₁ * (euc4ToEuc2Prod z).2 0, -s_dir * δ_qb * (euc4ToEuc2Prod z).2 1])) 1) - exitAng) =
        (1 - t) * a_q + t * d_far - δ_qb * (euc4ToEuc2Prod z).2 1 := by
      cases isB <;> cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte, a_mid, s₂₀, s_dir, exitAng,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    rw [hex]; have := (abs_le.mp hn1).2
    have hlt_df : a_q ≤ d_far := by linarith [haq_rfar, hrfar_dfar]
    have hδ_le_aq : δ_qb ≤ a_q / 4 := by dsimp only [a_q]; linarith [hδqb_le]
    nlinarith only [ht.1, ht.2, hlt_df, hδ_le_aq, haq0, hδqb0, this]
  let V_join : Set Euc4 := {w : Euc4 |
    ‖(euc4ToEuc2Prod w).1 - a_start‖ < r_turn_cap ∧
    0 < s_dir * ((if isB then (euc4ToEuc2Prod w).1 0 else (euc4ToEuc2Prod w).1 1) - exitAng) ∧
    (euc4ToEuc2Prod w).1 ∈ Metric.thickening (r_b / 2) P_base ∧
    R_v + (3 / 4 : ℝ) * a_q < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_hi}
  have hVj_open : IsOpen V_join := by
    have hc_ex : Continuous (fun w : Euc4 => s_dir * ((if isB then (euc4ToEuc2Prod w).1 0 else (euc4ToEuc2Prod w).1 1) - exitAng)) := by
      cases isB
      · exact continuous_const.mul (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).sub continuous_const)
      · exact continuous_const.mul (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).sub continuous_const)
    exact (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const hc_ex).inter ((Metric.isOpen_thickening.preimage euc4FstCLM.continuous).inter
        ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))))
  have hSeam_ts : ∀ q : attachingRegion,
      A_turn.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_slide.F (handleToEuc4 q.1) := fun q => by
    rw [hSl_in q, hA0_in q, hTurn_out q, hLsl_apply]
  have hDisj_ts : Disjoint (A_turn.F '' cdx25B_openAnnulus) (A_slide.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hTurn_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2.2.1 hz₁
    have h2 := (hSl_bd z₂ hz₂).1; rw [← hEq] at h1; dsimp only [R0, a_q] at h2; linarith
  have hRoom_ts : ∀ q : attachingRegion, A_slide.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    rw [hSl_in q]; have hg := hA0_good _ (hq_mem q)
    refine ⟨hg.1, hg.2.2, hg.2.1, ?_, ?_⟩ <;>
      (rw [hA0_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hR0_pos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one];
       dsimp only [R0, a_q]; linarith)
  obtain ⟨A_all, hAll_in, hAll_out, hAll_sub, _⟩ := cdx25B2_join_annuli A_turn A_slide hVj_open hSeam_ts hDisj_ts hRoom_ts
  refine ⟨A_all, fun q => by rw [hAll_in q, hTurn_in q], ?_, ?_, ?_⟩
  · intro q; rw [hAll_out q, hSl_out q, hFar_out q, hA4_out q, hLsl_apply]
  · intro q
    have h1 := hFar_K _ ⟨euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1), cdx25B2_param_mem (by norm_num) le_rfl q, rfl⟩
    rw [hFar_out q, hA4_out q, hLsl_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; exact h1
  · intro z hz
    rcases hAll_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · have ht := hTurn_bd z₁ hz₁; rw [hEq] at ht
      have hinK : (euc4ToEuc2Prod (A_all.F z)).1 ∈ K_ang :=
        Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr ⟨a_start, hstart_mem, by rw [dist_eq_norm]; linarith [ht.1]⟩)
      refine ⟨hinK, ht.2.1, ht.2.2.1.trans (by linarith), Or.inr ht.2.2.2.1, ?_,
        Or.inr ⟨by linarith [ht.1], ht.2.2.2.1⟩, ?_⟩ <;> (
        intro h1z
        have hz₁_gt : 1 < ‖(euc4ToEuc2Prod z₁).1‖ := lt_of_le_of_ne hz₁.1 fun h1 => by
          let q₁ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr h1.symm.le⟩,
            ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩), mem_sphere_zero_iff_norm.mpr h1.symm⟩
          have hqz : handleToEuc4 q₁.1 = z₁ := by simp [handleToEuc4, q₁, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hzeq := A_all.hinj hz (hq_mem q₁) (by rw [← hEq, ← hqz, hAll_in q₁])
          have hnorm := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hzeq
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₁, ← h1] at hnorm; linarith
        have hpos := ht.2.2.2.2.2 hz₁_gt; exact Or.inr (by first | exact hpos | exact ⟨by linarith [ht.1], hpos⟩))
    · have hv_lo : R_v + (3 / 4 : ℝ) * a_q < ‖(euc4ToEuc2Prod (A_all.F z)).2‖ := hV.2.2.2.1
      dsimp only [a_q] at hv_lo
      refine ⟨Metric.thickening_subset_cthickening _ _ hV.2.2.1,
        by linarith, hV.2.2.2.2.le, Or.inl (by linarith), fun _ => Or.inl (by linarith),
        Or.inr ⟨hV.1, hV.2.1.le⟩, fun _ => Or.inr ⟨hV.1, hV.2.1⟩⟩
    · have hs := hSl_bd z₂ hz₂; rw [hEq] at hs
      have hrad : R_v + δ_r / 4 < ‖(euc4ToEuc2Prod (A_all.F z)).2‖ := by dsimp only [R0, a_q] at hs; linarith [hs.1]
      rcases hSl_sub ⟨z₂, hz₂, hEq⟩ with (⟨z₀, hz₀, hEq0⟩ | hV0) | hFar
      · have hg := hA0_good z₀ hz₀; rw [hEq0] at hg
        exact ⟨Metric.thickening_subset_cthickening _ _ hg.2.1, by linarith, hs.2.1,
          Or.inl hrad, fun _ => Or.inl hrad, Or.inr ⟨hg.1, hg.2.2.le⟩, fun _ => Or.inr ⟨hg.1, hg.2.2⟩⟩
      · have hkf : (euc4ToEuc2Prod (A_all.F z)).1 ∈ K_far := Metric.thickening_subset_cthickening _ _ hV0.1
        exact ⟨Metric.thickening_subset_cthickening _ _ (hKfar_sub_open hkf), by linarith, hs.2.1,
          Or.inl hrad, fun _ => Or.inl hrad, Or.inl hkf, fun _ => Or.inl hkf⟩
      · have hkf := hFar_K _ hFar
        exact ⟨Metric.thickening_subset_cthickening _ _ (hKfar_sub_open hkf), by linarith, hs.2.1,
          Or.inl hrad, fun _ => Or.inl hrad, Or.inl hkf, fun _ => Or.inl hkf⟩

#print axioms swP1Wire03C2A_noBacktrack_angleBridge_euc4

end Poincare4DModern.Core
