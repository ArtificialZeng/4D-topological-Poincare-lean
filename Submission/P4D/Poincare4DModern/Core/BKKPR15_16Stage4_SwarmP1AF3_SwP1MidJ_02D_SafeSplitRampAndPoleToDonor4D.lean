/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01B_RhoCapAndExtAngularSupply4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_02D`: Uniform Safe Split-Ramp & Full Pole-to-Donor Splice (`#456`/`#457` Gap 1)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D`)

Closes `#456`/`#457` Gap 1 for `Sub24_08F → Sub24_08F3 → SwRSplice_04 → SwV3BSub32_04B → Poincare4DModern.Core.hP1A_v3`:
1. **`swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package`**:
   For every Whitney disk `l : Qv.Q.S.κ`, produces **pure `Qv`-only** constants
   `(x_l, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_cut)` with
   `R_col l = (59 / 64) * r_pole l` (**ZERO `exp(-M)` shrinkage!**), uniform pole separation
   `c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖`, uniform shear Lipschitz bounds `L_φ l, L_αv l`, automatic
   near-`x_l` containment `‖z_α.1 - x_l.1‖ < δ_far l / 4` for all `α ∈ (0, α_cut l)`, AND for every
   donor `T_don : SwarmLiftedParallelTorus Qv l false α w_don`, arbitrary `flipW b_pole : Bool`
   (matching `SwP1Wire_03` verbatim!), arbitrary `0 < R_in < R_sync < R_mid < R_col l` with
   `(1 + L_φ l) * R_mid < δ_far l / 4`, and arbitrary thinness cap `0 < d_thin ≤ 1`:
   builds ONE pre-spliced `A_out : Cdx25B2RegularAnnulus M` connecting
   `(Qv.Q.S.whitney l).extMap (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole ξ), R_in • θ)` (`s = 1`)
   straight onto `H_don ((1/4) • tgReflX2D (b_q l) θ, tgReflX2D (b_w_base l == (flipW == b_pole)) ξ)` (`s = 3/2`)
   with:
   - clean two-zone decomposition (Lower Whitney shear zone with shared `swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖`
     + Upper donor zone `H_don '' {‖q‖ < 1/4, ‖v‖ < d_thin} ∪ H_don '' {r_unell l / 2 ≤ ‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`),
   - zero `‖v‖ < R_in` re-entry in `W.extMap '' ball (x_l.1, 0) (δ_far l)`,
   - `Disjoint (A_out.F '' cdx25B_openAnnulus) ((T_don.torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)`.
2. **`swP1MidJ_02D_pureQv_params_for_04A`**:
   Ready-made pure `Qv`-only `(r_res, ρ_user, cut_extra)` directly pluggable into
   `Sub24_08F2.sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps` so every canonical Stage-1
   radius `(9 / 8) * (S1.ρ l).1` automatically clears `R_col l`, `c_z l / (4 * L_αv l)`, and `δ_far l / (8 * (1 + L_φ l))`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section SwP1MidJ02DHelpers

private lemma swP1MidJ_02D_norm_split (x : Euc4) :
    ‖euc4FstCLM x‖ ≤ ‖x‖ ∧ ‖euc4SndCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  exact ⟨by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4FstCLM x), sq_nonneg ‖euc4SndCLM x‖],
    by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4SndCLM x), sq_nonneg ‖euc4FstCLM x‖]⟩

private lemma swP1MidJ_02D_norm_prod (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

private lemma swP1MidJ_02D_ball_prod_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a0 a : ℝ} {z0 z : E} {ra rz : ℝ}
    (h1 : a ∈ Metric.ball a0 ra) (h2 : z ∈ Metric.ball z0 rz) :
    Metric.ball a0 ra ×ˢ Metric.ball z0 rz ∈ 𝓝 (a, z) := by
  let δ : ℝ := min (ra - dist a a0) (rz - dist z z0)
  have hδ : 0 < δ := lt_min (sub_pos.mpr (mem_ball.mp h1)) (sub_pos.mpr (mem_ball.mp h2))
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (a, z) hδ) fun q hq => ⟨?_, ?_⟩
  · exact mem_ball.mpr ((dist_triangle q.1 a a0).trans_lt
      (by linarith [(le_max_left _ _).trans_lt (mem_ball.mp hq), min_le_left (ra - dist a a0) (rz - dist z z0)]))
  · exact mem_ball.mpr ((dist_triangle q.2 z z0).trans_lt
      (by linarith [(le_max_right _ _).trans_lt (mem_ball.mp hq), min_le_right (ra - dist a a0) (rz - dist z z0)]))

private lemma swP1MidJ_02D_sin_sub_ge {α₁ α₂ : ℝ}
    (h1 : α₁ ∈ Metric.ball (0 : ℝ) (1 / 16)) (h2 : α₂ ∈ Metric.ball (0 : ℝ) (1 / 16)) :
    (1 / 2 : ℝ) * |α₁ - α₂| ≤ |Real.sin α₁ - Real.sin α₂| := by
  have ha1 : |α₁| < 1 / 16 := Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp h1
  have ha2 : |α₂| < 1 / 16 := Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp h2
  have hsub_bd : |(α₁ - α₂) / 2| < 1 / 16 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub α₁ α₂]
  have hadd_bd : |(α₁ + α₂) / 2| < 1 / 16 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le α₁ α₂]
  have hsin_lb : ∀ x : ℝ, |x| < 1 / 16 → (3 / 4 : ℝ) * |x| ≤ |Real.sin x| := fun x hx => by
    have hpos : ∀ t : ℝ, 0 ≤ t → t < 1 / 16 → (3 / 4 : ℝ) * t ≤ Real.sin t := fun t ht0 ht => by
      rcases eq_or_lt_of_le ht0 with rfl | hgt
      · simp
      · have hcube := Real.sin_gt_sub_cube hgt
        nlinarith only [hcube, ht0, ht, sq_nonneg t]
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      have hge := hpos x hx0 hx
      rwa [abs_of_nonneg (by linarith)]
    · have hnx0 : 0 ≤ -x := by linarith
      rw [abs_of_nonpos hx0] at hx ⊢
      have hge := hpos (-x) hnx0 hx
      rw [Real.sin_neg] at hge
      rw [← abs_neg, abs_of_nonneg (by linarith)]; exact hge
  have hcos_lb : ∀ y : ℝ, |y| < 1 / 16 → (3 / 4 : ℝ) ≤ |Real.cos y| := fun y hy => by
    have hsq : Real.sin (y / 2) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have h1' : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
      have h2' : |y / 2| < 1 / 32 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have h3' : |Real.sin (y / 2)| ≤ 1 / 32 := h1'.trans h2'.le
      nlinarith [sq_abs (Real.sin (y / 2)), abs_nonneg (Real.sin (y / 2))]
    have hcos : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      have := Real.cos_two_mul' (y / 2); rw [Real.cos_sq'] at this
      have h2y : 2 * (y / 2) = y := by ring
      rw [h2y] at this; linarith
    have hge : 3 / 4 ≤ Real.cos y := by linarith
    rwa [abs_of_nonneg (by linarith)]
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := hsin_lb _ hsub_bd
  have hc := hcos_lb _ hadd_bd
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  nlinarith only [hs, hc, abs_nonneg (α₁ - α₂), abs_nonneg (Real.sin ((α₁ - α₂) / 2)), abs_nonneg (Real.cos ((α₁ + α₂) / 2))]

private lemma swP1MidJ_02D_contDiff_normalStripMap_joint (ρ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => normalStripMap p.1 ρ p.2) := by
  have hv0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hv1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.1 + ρ * stripAngle (p.2 1)) :=
    contDiff_fst.add (contDiff_const.mul (contDiff_stripAngle.comp hv1))
  have hh : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => stripDeriv (p.2 1)) := contDiff_stripDeriv.comp hv1
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => fun i : Fin 2 =>
      ![p.2 0 * Real.cos (p.1 + ρ * stripAngle (p.2 1)) * stripDeriv (p.2 1),
        Real.sin (p.1 + ρ * stripAngle (p.2 1))] i) := by
    refine contDiff_pi.mpr fun i => ?_; fin_cases i
    · exact (hv0.mul (Real.contDiff_cos.comp hθ)).mul hh
    · exact Real.contDiff_sin.comp hθ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma swP1MidJ_02D_contDiff_torusThickMap_joint :
    ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
  unfold torusThickMap
  have hc0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => 1 + (1 / 4 : ℝ) * p.2 0) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd))
  have hc1 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => 1 + (1 / 4 : ℝ) * p.2 1) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hc0.smul (contDiff_fst.comp contDiff_fst)).prodMk (hc1.smul (contDiff_snd.comp contDiff_fst)))

private lemma swP1MidJ_02D_torusChordMap_zero :
    torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
  unfold torusChordMap
  have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) :=
    Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
      (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
  rw [h0]; simp [chordS1, torusBaseE0]

private def swP1MidJ_02D_Fmod (α : ℝ) (z : Euc4) : Euc4 :=
  swarmParTorusMap false α (1 / 32) (torusNormalScale (1 / 2) (torusChordMap z))

private lemma swP1MidJ_02D_chordS1_eq_rot {s : ℝ} (hs : |s| < 1 / 8) :
    chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0 ∧
    |2 * Real.arcsin (s / 2)| ≤ 63 / 250 := by
  have hs2 : |s / 2| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h2ltpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have harc_nn : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → Real.arcsin y ≤ 2 * y := fun y hy0 hy2 => by
    have hsin_le : Real.sin (Real.arcsin y) ≤ Real.sin (2 * y) := by
      rw [Real.sin_arcsin (by linarith) (by linarith)]
      rcases eq_or_lt_of_le hy0 with rfl | hpos
      · simp
      · have hgt : 2 * y - (2 * y) ^ 3 / 6 < Real.sin (2 * y) := Real.sin_gt_sub_cube (show 0 < 2 * y by linarith)
        nlinarith only [hgt, hy0, hy2, sq_nonneg y]
    by_contra hgt; push Not at hgt
    have hlt := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩ hgt
    linarith
  have harc_abs : |Real.arcsin (s / 2)| ≤ 2 * |s / 2| := by
    rcases le_total 0 (s / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arcsin_nonneg.mpr h0)]
      exact harc_nn (s / 2) h0 (by rwa [abs_of_nonneg h0] at hs2)
    · rw [abs_of_nonpos h0, abs_of_nonpos (Real.arcsin_nonpos.mpr h0), ← Real.arcsin_neg]
      exact harc_nn (-(s / 2)) (by linarith) (by rwa [abs_of_nonpos h0] at hs2)
  have harc : |2 * Real.arcsin (s / 2)| ≤ 63 / 250 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at harc_abs; linarith
  have h1 : Real.sin (Real.arcsin (s / 2)) = s / 2 :=
    Real.sin_arcsin (by linarith [(abs_le.mp hs2).1]) (by linarith [(abs_le.mp hs2).2])
  have h2 : Real.cos (Real.arcsin (s / 2)) = Real.sqrt (1 - (s / 2) ^ 2) := Real.cos_arcsin (s / 2)
  refine ⟨?_, harc⟩
  rw [rotAngle2D_torusBaseE0]
  ext i; fin_cases i
  · change 1 - s ^ 2 / 2 = Real.cos (2 * Real.arcsin (s / 2))
    rw [Real.cos_two_mul', Real.cos_sq', h1]; ring
  · change s * Real.sqrt (1 - s ^ 2 / 4) = Real.sin (2 * Real.arcsin (s / 2))
    rw [Real.sin_two_mul, h1, h2, show (s / 2) ^ 2 = s ^ 2 / 4 by ring]; ring

private lemma swP1MidJ_02D_modelParTorus_joint :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => swP1MidJ_02D_Fmod p.1 p.2)
      (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)) ∧
    (∀ α ∈ Metric.ball (0 : ℝ) (1 / 16), ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      swP1MidJ_02D_Fmod α z ∈ Metric.ball (0 : Euc4) 4) ∧
    (∀ α ∈ Metric.ball (0 : ℝ) (1 / 16),
      swP1MidJ_02D_Fmod α 0 = WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0]) ∧
    swP1MidJ_02D_Fmod 0 0 = DiffTop.cliffordParam 1 (0, 0) ∧
    DifferentiableAt ℝ (swP1MidJ_02D_Fmod 0) 0 ∧
    Function.Bijective (fderiv ℝ (swP1MidJ_02D_Fmod 0) 0) ∧
    (∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1) := by
  let U := Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)
  let G_strip : ℝ × Euc4 → Euc4 := fun p =>
    torusThickMap
      (swarmPuncDiskDiffeo2D.toEquiv (chordS1 ((euc4ToEuc2Prod p.2).1 0)))
      (swarmPuncDiskDiffeo2D.toEquiv (chordS1 ((euc4ToEuc2Prod p.2).1 1)))
      (normalStripMap p.1 (1 / 32) ((1 / 2 : ℝ) • (euc4ToEuc2Prod p.2).2))
  have hstrip_eq : ∀ p ∈ U,
      swarmParStrip4D false p.1 (1 / 32) (torusNormalScale (1 / 2) (torusChordMap p.2)) = G_strip p := fun p hp => by
    have hz : ‖p.2‖ < 1 / 8 := mem_ball_zero_iff.mp hp.2
    have hq : ‖(euc4ToEuc2Prod p.2).1‖ < 1 / 8 := (swP1MidJ_02D_norm_split p.2).1.trans_lt hz
    have hw : ‖(euc4ToEuc2Prod p.2).2‖ < 1 / 8 := (swP1MidJ_02D_norm_split p.2).2.trans_lt hz
    have hq0 : |(euc4ToEuc2Prod p.2).1 0| < 1 / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (0 : Fin 2)).trans_lt hq
    have hq1 : |(euc4ToEuc2Prod p.2).1 1| < 1 / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (1 : Fin 2)).trans_lt hq
    obtain ⟨hr0, ht0⟩ := swP1MidJ_02D_chordS1_eq_rot hq0
    obtain ⟨hr1, ht1⟩ := swP1MidJ_02D_chordS1_eq_rot hq1
    have hθ : ‖chordS1 ((euc4ToEuc2Prod p.2).1 0)‖ = 1 := norm_chordS1 (by linarith)
    have hφ : ‖chordS1 ((euc4ToEuc2Prod p.2).1 1)‖ = 1 := norm_chordS1 (by linarith)
    have hv : ‖(1 / 2 : ℝ) • (euc4ToEuc2Prod p.2).2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    unfold torusChordMap
    rw [torusNormalScale_torusThickMap hθ hφ (by linarith),
      swarmParStrip4D_on_thick false p.1 (1 / 32) hθ hφ hv]
    have hfl : swarmParFlipV1 false ((1 / 2 : ℝ) • (euc4ToEuc2Prod p.2).2) = (1 / 2 : ℝ) • (euc4ToEuc2Prod p.2).2 := rfl
    rw [hfl, hr0, hr1, swarmNarrowPinchMap_eq_id_on_punc_image _ ht0, swarmNarrowPinchMap_eq_id_on_punc_image _ ht1,
      ← hr0, ← hr1]
  have hGstrip_at : ∀ p ∈ U, ContDiffAt ℝ ∞ G_strip p := fun p hp => by
    have hq : ‖(euc4ToEuc2Prod p.2).1‖ < 1 / 8 :=
      (swP1MidJ_02D_norm_split p.2).1.trans_lt (mem_ball_zero_iff.mp hp.2)
    have hq0_at : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => chordS1 ((euc4ToEuc2Prod q.2).1 0)) p := by
      have ha : |(euc4ToEuc2Prod p.2).1 0| < 1 / 8 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (0 : Fin 2)).trans_lt hq
      have hch : ContDiffAt ℝ ∞ chordS1 ((euc4ToEuc2Prod p.2).1 0) :=
        contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩)
      have hcoord : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => (euc4ToEuc2Prod q.2).1 0) p :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (euc4FstCLM.contDiff.comp contDiff_snd)).contDiffAt
      exact ContDiffAt.comp (g := chordS1) p hch hcoord
    have hq1_at : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => chordS1 ((euc4ToEuc2Prod q.2).1 1)) p := by
      have ha : |(euc4ToEuc2Prod p.2).1 1| < 1 / 8 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (1 : Fin 2)).trans_lt hq
      have hch : ContDiffAt ℝ ∞ chordS1 ((euc4ToEuc2Prod p.2).1 1) :=
        contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩)
      have hcoord : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => (euc4ToEuc2Prod q.2).1 1) p :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (euc4FstCLM.contDiff.comp contDiff_snd)).contDiffAt
      exact ContDiffAt.comp (g := chordS1) p hch hcoord
    have hv_cd : ContDiff ℝ ∞ (fun q : ℝ × Euc4 => normalStripMap q.1 (1 / 32) ((1 / 2 : ℝ) • (euc4ToEuc2Prod q.2).2)) :=
      (swP1MidJ_02D_contDiff_normalStripMap_joint (1 / 32)).comp
        (contDiff_fst.prodMk ((euc4SndCLM.contDiff.comp contDiff_snd).const_smul (1 / 2 : ℝ)))
    exact swP1MidJ_02D_contDiff_torusThickMap_joint.contDiffAt.comp p
      (((swarmPuncDiskDiffeo2D.contDiff_toFun.contDiffAt.comp p hq0_at).prodMk
        (swarmPuncDiskDiffeo2D.contDiff_toFun.contDiffAt.comp p hq1_at)).prodMk hv_cd.contDiffAt)
  have hfull_half : ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      torusNormalScale (1 / 2) (torusChordMap z) ∈ swarmFullThickTorus4D := fun z hz => by
    have hz' : ‖z‖ < 1 / 8 := mem_ball_zero_iff.mp hz
    have hq : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := ((swP1MidJ_02D_norm_split z).1.trans_lt hz').le.trans (by norm_num)
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := ((swP1MidJ_02D_norm_split z).2.trans_lt hz').le.trans (by norm_num)
    have hf : torusChordMap z ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D hq hw
    rcases hf with ⟨θ, φ, v, hθ, hφ, hv, hEq⟩
    rw [hEq, torusNormalScale_torusThickMap hθ hφ hv]
    exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith, rfl⟩
  have hstrip_dom : ∀ p ∈ U, G_strip p ∈ a4TorusAnnulusDom := fun p hp => by
    rw [← hstrip_eq p hp]
    have hα : |p.1| ≤ 1 / 16 := (Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp hp.1).le
    have hdom := swarmFullThickTorus4D_subset_openDom (hfull_half p.2 hp.2)
    exact swarmParStrip4D_mem_a4Dom false hα (by norm_num) le_rfl hdom.1
      (by linarith [hdom.2.1]) (by linarith [hdom.2.2])
  have hFmod_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => swP1MidJ_02D_Fmod p.1 p.2) U := by
    have hPA_cd : ContDiffOn ℝ ∞ (swarmPsiShift ∘ a4CliffordTwist) a4TorusAnnulusDom :=
      swarmPsiShift_smooth.comp a4CliffordTwist_smooth fun _ hz => a4CliffordTwist_mem_dom hz
    have hcomp : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => swarmPsiShift (a4CliffordTwist (G_strip p))) U := fun p hp =>
      ((hPA_cd.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds (hstrip_dom p hp))).comp p (hGstrip_at p hp)).contDiffWithinAt
    exact hcomp.congr fun p hp => by
      change swarmParTorusMap false p.1 (1 / 32) (torusNormalScale (1 / 2) (torusChordMap p.2)) = _
      unfold swarmParTorusMap; rw [hstrip_eq p hp]
  have hFmod_ball4 : ∀ α ∈ Metric.ball (0 : ℝ) (1 / 16), ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      swP1MidJ_02D_Fmod α z ∈ Metric.ball (0 : Euc4) 4 := fun α hα z hz =>
    swarmParTorusMap_mem_ball4 false (Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp hα).le
      (by norm_num) le_rfl (hfull_half z hz)
  have hFmod_center : ∀ α ∈ Metric.ball (0 : ℝ) (1 / 16),
      swP1MidJ_02D_Fmod α 0 = WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] := fun α hα => by
    unfold swP1MidJ_02D_Fmod
    rw [swP1MidJ_02D_torusChordMap_zero, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero,
      swarmParTorusMap_puncture_center false (Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp hα).le (by norm_num) le_rfl]
  have hFmod00 : swP1MidJ_02D_Fmod 0 0 = DiffTop.cliffordParam 1 (0, 0) := by
    rw [hFmod_center 0 (mem_ball_self (by norm_num))]; ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
  have hFmod0_diff_bij : DifferentiableAt ℝ (swP1MidJ_02D_Fmod 0) 0 ∧
      Function.Bijective (fderiv ℝ (swP1MidJ_02D_Fmod 0) 0) := by
    have h0_ch : (0 : Euc4) ∈ chordDomA3 := ⟨by simp, by simp⟩
    have h0_th : torusChordMap 0 ∈ torusThickOpenDom := by
      rw [swP1MidJ_02D_torusChordMap_zero]
      exact (swarmFullThickTorus4D_subset_openDom ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩).1
    have h0_par : torusNormalScale (1 / 2) (torusChordMap 0) ∈ swarmParTorusOpenDom := by
      rw [swP1MidJ_02D_torusChordMap_zero, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero]
      exact torusThickMap_mem_swarmParTorusOpenDom norm_torusBaseE0 norm_torusBaseE0 (by simp)
    have hd1 := (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds h0_ch)).differentiableAt (by simp)
    have hd2 := ((contDiffOn_torusNormalScale (1 / 2)).contDiffAt (isOpen_torusThickOpenDom.mem_nhds h0_th)).differentiableAt (by simp)
    have hd3 := ((contDiffOn_swarmParTorusMap false (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (by norm_num) le_rfl).contDiffAt
        (isOpen_swarmParTorusOpenDom.mem_nhds h0_par)).differentiableAt (by simp)
    have hfun : swP1MidJ_02D_Fmod 0 =
        swarmParTorusMap false 0 (1 / 32) ∘ (torusNormalScale (1 / 2) ∘ torusChordMap) :=
      funext fun _ => by dsimp only [swP1MidJ_02D_Fmod, Function.comp_apply]
    have hfd_at : HasFDerivAt (swP1MidJ_02D_Fmod 0)
        ((fderiv ℝ (swarmParTorusMap false 0 (1 / 32)) (torusNormalScale (1 / 2) (torusChordMap 0))).comp
          ((fderiv ℝ (torusNormalScale (1 / 2)) (torusChordMap 0)).comp (fderiv ℝ torusChordMap 0))) 0 := by
      rw [hfun]; exact hd3.hasFDerivAt.comp (0 : Euc4) (hd2.hasFDerivAt.comp (0 : Euc4) hd1.hasFDerivAt)
    refine ⟨hfd_at.differentiableAt, ?_⟩
    rw [hfd_at.fderiv]
    exact (swarmParTorusMap_bijective_fderiv false (by norm_num) (by norm_num) le_rfl h0_par).comp
      ((torusNormalScale_bijective_fderiv (by norm_num) (by norm_num) h0_th).comp
        (chordMap_bijective_fderiv_A3 0 h0_ch))
  have hFmod0_norm : ∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 := fun q hq => by
    have hz_mem : euc2ProdToEuc4 (q, 0) ∈ Metric.ball (0 : Euc4) (1 / 8) := by
      rw [mem_ball_zero_iff]; exact (swP1MidJ_02D_norm_prod q 0).trans_lt (by simpa using hq)
    have hq0 : |q 0| < 1 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q (0 : Fin 2)).trans_lt hq
    have hq1 : |q 1| < 1 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q (1 : Fin 2)).trans_lt hq
    have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0))‖ = 1 := by
      rw [norm_swarmPuncDiskDiffeo2D, norm_chordS1 (by linarith)]
    have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))‖ = 1 := by
      rw [norm_swarmPuncDiskDiffeo2D, norm_chordS1 (by linarith)]
    have hvn0 : normalStripMap 0 (1 / 32) ((1 / 2 : ℝ) • (0 : Euc 2)) = 0 := by
      rw [smul_zero]; unfold normalStripMap; have hs0 : stripAngle 0 = 0 := by unfold stripAngle; simp
      ext i; fin_cases i <;> simp [hs0]
    have heq : swP1MidJ_02D_Fmod 0 (euc2ProdToEuc4 (q, 0)) =
        euc2ProdToEuc4 (swarmAngleShift2D (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))),
          swarmAngleShift2D (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))))) := by
      change swarmPsiShift (a4CliffordTwist (swarmParStrip4D false 0 (1 / 32)
        (torusNormalScale (1 / 2) (torusChordMap (euc2ProdToEuc4 (q, 0)))))) = _
      rw [hstrip_eq (0, euc2ProdToEuc4 (q, 0)) ⟨mem_ball_self (by norm_num), hz_mem⟩]
      dsimp only [G_strip]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hvn0,
        a4CliffordTwist_torusThickMap hθ' hφ' (by simp) (by simp)]
      unfold swarmPsiShift
      have hfst' : euc4FstCLM (euc2ProdToEuc4 ((1 + (0 + 0) / 64 : ℝ) • (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))),
          (1 + (0 - 0) / 64 : ℝ) • (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))))) =
          -(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0))) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; norm_num
      have hsnd' : euc4SndCLM (euc2ProdToEuc4 ((1 + (0 + 0) / 64 : ℝ) • (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))),
          (1 + (0 - 0) / 64 : ℝ) • (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))))) =
          -(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; norm_num
      simp only [PiLp.zero_apply, hfst', hsnd']
    rw [heq]
    have h1 : ‖swarmAngleShift2D (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0))))‖ = 1 := by
      rw [norm_swarmAngleShift2D, norm_neg, hθ']
    have h2 : ‖swarmAngleShift2D (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))))‖ = 1 := by
      rw [norm_swarmAngleShift2D, norm_neg, hφ']
    exact ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ^ 2 = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1]; norm_num,
      by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ^ 2 = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h2]; norm_num⟩
  exact ⟨hFmod_cd, hFmod_ball4, hFmod_center, hFmod00, hFmod0_diff_bij.1, hFmod0_diff_bij.2, hFmod0_norm⟩

private lemma swP1MidJ_02D_local_inv_ball_euc4 {f : Euc4 → Euc4} {U : Set Euc4} {x₀ : Euc4}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hbij0 : Function.Bijective (fderiv ℝ f x₀)) :
    ∃ (loc : OpenPartialHomeomorph Euc4 Euc4) (δ δ_src c_lb L_ub : ℝ),
      0 < δ ∧ 0 < δ_src ∧ 0 < c_lb ∧ 0 < L_ub ∧
      x₀ ∈ loc.source ∧ f x₀ ∈ loc.target ∧
      (∀ z ∈ loc.source, loc z = f z) ∧
      Metric.ball x₀ δ_src ⊆ loc.source ∩ U ∧
      (∀ z ∈ Metric.ball x₀ δ_src, Function.Bijective (fderiv ℝ f z)) ∧
      (∀ x ∈ Metric.ball x₀ δ_src, ∀ y ∈ Metric.ball x₀ δ_src,
        c_lb * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L_ub * ‖x - y‖) ∧
      Metric.ball (f x₀) δ ⊆ loc.target ∧
      (∀ y ∈ Metric.ball (f x₀) δ, loc.symm y ∈ U) ∧
      ContDiffOn ℝ ∞ loc.symm (Metric.ball (f x₀) δ) := by
  let L0 : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x₀)
    (LinearMap.ker_eq_bot.mpr hbij0.1) (LinearMap.range_eq_top.mpr hbij0.2)
  have hsf0 : HasStrictFDerivAt f (L0 : Euc4 →L[ℝ] Euc4) x₀ :=
    (hf.contDiffAt (hU.mem_nhds hx₀)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf0.toOpenPartialHomeomorph f
  have hsrc : x₀ ∈ loc.source := hsf0.mem_toOpenPartialHomeomorph_source
  have htgt : f x₀ ∈ loc.target := loc.map_source hsrc
  have hsym0 : loc.symm (f x₀) = x₀ := loc.left_inv hsrc
  let c_lb : ℝ := (2 * (‖(L0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))⁻¹
  have hclb0 : 0 < c_lb := by dsimp only [c_lb]; positivity
  have hL0_lb : ∀ v : Euc4, 2 * c_lb * ‖v‖ ≤ ‖L0 v‖ := fun v => by
    have h1 : ‖v‖ = ‖L0.symm (L0 v)‖ := by simp
    have h2 : ‖L0.symm (L0 v)‖ ≤ (‖(L0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L0 v‖ :=
      ((L0.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L0 v)).trans (by nlinarith [norm_nonneg (L0 v)])
    have hpos : 0 < ‖(L0.symm : Euc4 →L[ℝ] Euc4)‖ + 1 := by positivity
    rw [h1]; dsimp only [c_lb]
    have h3 : 2 * (2 * (‖(L0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))⁻¹ * ((‖(L0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L0 v‖) = ‖L0 v‖ := by
      field_simp [hpos.ne']
    nlinarith [h2, h3, inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (‖(L0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))]
  obtain ⟨δ_fd, hδfd0, hδfd⟩ := Metric.continuousAt_iff.mp
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx₀)) c_lb hclb0
  obtain ⟨δ_su, hδsu0, hδsu⟩ := Metric.isOpen_iff.mp (loc.open_source.inter hU) x₀ ⟨hsrc, hx₀⟩
  let δ_src : ℝ := min δ_fd δ_su
  have hδsrc0 : 0 < δ_src := lt_min hδfd0 hδsu0
  have hsrc_sub : Metric.ball x₀ δ_src ⊆ loc.source ∩ U :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hδsu
  have hfd_close : ∀ z ∈ Metric.ball x₀ δ_src, ‖fderiv ℝ f z - (L0 : Euc4 →L[ℝ] Euc4)‖ ≤ c_lb := fun z hz => by
    have hlt := hδfd ((mem_ball.mp hz).trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hlt; exact hlt.le
  have hbij_src : ∀ z ∈ Metric.ball x₀ δ_src, Function.Bijective (fderiv ℝ f z) := fun z hz => by
    have hinj : Function.Injective (fderiv ℝ f z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h1 : ‖L0 v‖ = ‖(fderiv ℝ f z - (L0 : Euc4 →L[ℝ] Euc4)) v‖ := by simp [hv]
      have h2 := ((fderiv ℝ f z - (L0 : Euc4 →L[ℝ] Euc4)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hfd_close z hz) (norm_nonneg v))
      have hlb := hL0_lb v
      exact norm_le_zero_iff.mp (by nlinarith only [h1, h2, hlb, hclb0, norm_nonneg v])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let L_ub : ℝ := ‖(L0 : Euc4 →L[ℝ] Euc4)‖ + c_lb + 1
  have hbilip : ∀ x ∈ Metric.ball x₀ δ_src, ∀ y ∈ Metric.ball x₀ δ_src,
      c_lb * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L_ub * ‖x - y‖ := fun x hx y hy => by
    have hmv := (convex_ball x₀ δ_src).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z => f z - L0 z) (C := c_lb)
      (fun z hz => ((hf.contDiffAt (hU.mem_nhds (hsrc_sub hz).2)).differentiableAt (by simp)).sub L0.differentiableAt)
      (fun z hz => by
        have hd := (hf.contDiffAt (hU.mem_nhds (hsrc_sub hz).2)).differentiableAt (by simp)
        have hfd : fderiv ℝ (fun w => f w - L0 w) z = fderiv ℝ f z - (L0 : Euc4 →L[ℝ] Euc4) :=
          (hd.hasFDerivAt.sub L0.hasFDerivAt).fderiv
        rw [hfd]; exact hfd_close z hz) hy hx
    have hsub : (f x - L0 x) - (f y - L0 y) = (f x - f y) - L0 (x - y) := by rw [map_sub]; abel
    rw [hsub] at hmv
    have htri1 := norm_sub_norm_le (L0 (x - y)) (f x - f y)
    rw [norm_sub_rev (L0 (x - y)) (f x - f y)] at htri1
    have htri2 := norm_sub_norm_le (f x - f y) (L0 (x - y))
    have hlb := hL0_lb (x - y)
    have hub : ‖L0 (x - y)‖ ≤ ‖(L0 : Euc4 →L[ℝ] Euc4)‖ * ‖x - y‖ := (L0 : Euc4 →L[ℝ] Euc4).le_opNorm (x - y)
    exact ⟨by nlinarith only [hmv, htri1, hlb], by dsimp only [L_ub]; nlinarith only [hmv, htri2, hub, norm_nonneg (x - y)]⟩
  let V := loc.target ∩ loc.symm ⁻¹' Metric.ball x₀ δ_src
  have hV_open : IsOpen V := loc.continuousOn_invFun.isOpen_inter_preimage loc.open_target Metric.isOpen_ball
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hV_open (f x₀) ⟨htgt, by simp [hsym0, hδsrc0]⟩
  refine ⟨loc, δ, δ_src, c_lb, L_ub, hδ0, hδsrc0, hclb0, by dsimp only [L_ub]; positivity,
    hsrc, htgt, fun _ _ => rfl, hsrc_sub, hbij_src, hbilip, fun _ hy => (hball hy).1,
    fun _ hy => (hsrc_sub (hball hy).2).2, fun y hy => ?_⟩
  have hyV := hball hy; set z := loc.symm y
  have hbz := hbij_src z hyV.2
  let Lz : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hbz.1) (LinearMap.range_eq_top.mpr hbz.2)
  have hsfz : HasStrictFDerivAt f (Lz : Euc4 →L[ℝ] Euc4) z :=
    (hf.contDiffAt (hU.mem_nhds (hsrc_sub hyV.2).2)).hasStrictFDerivAt_fderiv (by simp)
  let locz := hsfz.toOpenPartialHomeomorph f
  have hfz : f z = y := loc.right_inv hyV.1
  have hcdz : ContDiffAt ℝ ∞ locz.symm y := by
    rw [← hfz]; exact (hf.contDiffAt (hU.mem_nhds (hsrc_sub hyV.2).2)).to_localInverse hsfz.hasFDerivAt (by simp)
  have hev : loc.symm =ᶠ[𝓝 y] locz.symm := by
    have hO : IsOpen (loc.target ∩ locz.target ∩ loc.symm ⁻¹' locz.source) :=
      (loc.continuousOn_invFun.mono inter_subset_left).isOpen_inter_preimage
        (loc.open_target.inter locz.open_target) locz.open_source
    filter_upwards [hO.mem_nhds ⟨⟨hyV.1, hfz ▸ locz.map_source hsfz.mem_toOpenPartialHomeomorph_source⟩,
      hsfz.mem_toOpenPartialHomeomorph_source⟩] with w hw
    have h1 : f (loc.symm w) = w := loc.right_inv hw.1.1
    have h2 := congrArg locz.symm h1
    change locz.symm (locz (loc.symm w)) = locz.symm w at h2; rwa [locz.left_inv hw.2] at h2
  exact (hcdz.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma swP1MidJ_02D_fmod0_tangent_eq_clifford
    {F0 : Euc4 → Euc4} (hdF0 : DifferentiableAt ℝ F0 0)
    (hF00 : F0 0 = DiffTop.cliffordParam 1 (0, 0))
    (hF0_bij : Function.Bijective (fderiv ℝ F0 0))
    (hF0_norm : ∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (F0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (F0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1) :
    DifferentiableAt ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0 ∧
    ∀ u : Euc 2, ∃ v : Euc 2,
      (fderiv ℝ F0 0)
        ((euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) v) =
        (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0) u := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let g₀ : Euc 2 → Euc4 := fun q => F0 (ι₁ q)
  have hg0_fd : HasFDerivAt g₀ ((fderiv ℝ F0 0).comp ι₁) 0 := by
    have hd' : HasFDerivAt F0 (fderiv ℝ F0 0) (ι₁ 0) := by rw [map_zero]; exact hdF0.hasFDerivAt
    exact hd'.comp 0 ι₁.hasFDerivAt
  have h02_zero : ∀ v : Euc 2, ((fderiv ℝ F0 0) (ι₁ v)) 0 = 0 ∧ ((fderiv ℝ F0 0) (ι₁ v)) 2 = 0 := fun v => by
    have hg0_at0 : g₀ 0 = DiffTop.cliffordParam 1 (0, 0) := by dsimp only [g₀]; rw [map_zero]; exact hF00
    have hcoord : ∀ i : Fin 4, HasFDerivAt (fun q : Euc 2 => g₀ q i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ F0 0).comp ι₁)) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 hg0_fd
    have hsq1 : HasFDerivAt (fun q : Euc 2 => g₀ q 0 * g₀ q 0 + g₀ q 1 * g₀ q 1) (0 : Euc 2 →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun q hq => by
          have h := (hF0_norm q (mem_ball_zero_iff.mp hq)).1
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          have h' : (g₀ q 0) ^ 2 + (g₀ q 1) ^ 2 = 1 := by
            simpa [g₀, ι₁, euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4CLM, Real.norm_eq_abs, sq_abs] using h
          linarith [sq (g₀ q 0), sq (g₀ q 1)])
    have hsq2 : HasFDerivAt (fun q : Euc 2 => g₀ q 2 * g₀ q 2 + g₀ q 3 * g₀ q 3) (0 : Euc 2 →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)) fun q hq => by
          have h := (hF0_norm q (mem_ball_zero_iff.mp hq)).2
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          have h' : (g₀ q 2) ^ 2 + (g₀ q 3) ^ 2 = 1 := by
            simpa [g₀, ι₁, euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4CLM, Real.norm_eq_abs, sq_abs] using h
          linarith [sq (g₀ q 2), sq (g₀ q 3)])
    have hu1 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) ((((hcoord 0).mul (hcoord 0)).add ((hcoord 1).mul (hcoord 1))).unique hsq1)
    have hu2 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) ((((hcoord 2).mul (hcoord 2)).add ((hcoord 3).mul (hcoord 3))).unique hsq2)
    have h0v : g₀ 0 0 = 1 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    have h1v : g₀ 0 1 = 0 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    have h2v : g₀ 0 2 = 1 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    have h3v : g₀ 0 3 = 0 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    simp [h0v, h1v, h2v, h3v] at hu1 hu2; exact ⟨by linarith, by linarith⟩
  let p13 : Euc4 →L[ℝ] Euc 2 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun z => WithLp.toLp 2 ![z 1, z 3]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc4 →ₗ[ℝ] Euc 2)
  have hp13_surj : Function.Surjective (p13.comp ((fderiv ℝ F0 0).comp ι₁)) := by
    have hinj : Function.Injective (p13.comp ((fderiv ℝ F0 0).comp ι₁)) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h02 := h02_zero v
      have hzv : (fderiv ℝ F0 0) (ι₁ v) = 0 := by
        ext i; fin_cases i
        · exact h02.1
        · exact congrArg (fun w : Euc 2 => w 0) hv
        · exact h02.2
        · exact congrArg (fun w : Euc 2 => w 1) hv
      have hιv : ι₁ v = 0 := hF0_bij.1 (hzv.trans (map_zero _).symm)
      have hfst0 := congrArg euc4FstCLM hιv; rw [map_zero] at hfst0
      simpa [ι₁, euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hfst0
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  let clMap : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
  have hcl_fd : HasFDerivAt clMap
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun u => WithLp.toLp 2 ![0, u 0, 0, u 1]
           map_add' := fun a b => by ext i; fin_cases i <;> simp
           map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc4)) 0 := by
    let e4 : (Fin 4 → ℝ) ≃L[ℝ] Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm
    let Lpi : Euc 2 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i : Fin 4 =>
      match i with | 0 => 0 | 1 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) | 2 => 0 | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hpi : HasFDerivAt (fun u : Euc 2 => (clMap u).ofLp) Lpi 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · convert (Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
      · convert (Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
      · convert (Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
      · convert (Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
    convert e4.hasFDerivAt.comp (0 : Euc 2) hpi using 1
    · funext u; rfl
    · apply ContinuousLinearMap.ext; intro u; ext i; fin_cases i <;> simp [e4, Lpi]
  refine ⟨hcl_fd.differentiableAt, fun u => ?_⟩
  obtain ⟨v, hv⟩ := hp13_surj u; refine ⟨v, ?_⟩
  have h02 := h02_zero v
  change (fderiv ℝ F0 0) (ι₁ v) = (fderiv ℝ clMap 0) u; rw [hcl_fd.fderiv]
  ext i; fin_cases i
  · exact h02.1
  · exact congrArg (fun t : Euc 2 => t 0) hv
  · exact h02.2
  · exact congrArg (fun t : Euc 2 => t 1) hv

/-- Opaque-`F` Whitney pullback germ with uniform pole separation `c_z > 0`, local `W.extMap`
injectivity + regularity on `ball (x_l.1, 0) δ_W`, and automatic `G α z ∈ ball (x_l.1, 0) (δ_W / 2)`. -/
private lemma swP1MidJ_02D_whitney_pullback_with_cz
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    (F : ℝ → Euc4 → Euc4)
    (hF_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => F p.1 p.2)
      (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)))
    (hF_ball4 : ∀ α ∈ Metric.ball (0 : ℝ) (1 / 16), ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      F α z ∈ Metric.ball (0 : Euc4) 4)
    (hF_center : ∀ α ∈ Metric.ball (0 : ℝ) (1 / 16),
      F α 0 = WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0])
    (hF00 : F 0 0 = DiffTop.cliffordParam 1 (0, 0))
    (hdF0 : DifferentiableAt ℝ (F 0) 0)
    (hF0_bij : Function.Bijective (fderiv ℝ (F 0) 0))
    (hF0_norm : ∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (F 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (F 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1) :
    ∃ (x_l : ClosedD2) (δ_W α_H r_H c_z : ℝ) (G H_loc : ℝ → Euc4 → Euc4),
      (Qv.Q.S.whitney l).core x_l = Qv.Q.q l ∧
      0 < δ_W ∧ 0 < α_H ∧ α_H ≤ 1 / 16 ∧ 0 < r_H ∧ r_H ≤ 1 / 8 ∧ 0 < c_z ∧
      Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_W) ∧
      (∀ z ∈ Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_W,
        Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
        (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, H_loc α 0 = 0) ∧
      (∀ α z, H_loc α z = G α z - G α 0) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
        G α z ∈ Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) (δ_W / 2)) ∧
      Function.Bijective (fderiv ℝ (H_loc 0) 0) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
        (Qv.Q.S.whitney l).extMap (G α z) = (Qv.Q.cornerChart l).chart.scaledEmbed (F α z)) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z_α : ClosedD2, ‖z_α.1 - x_l.1‖ < δ_W →
        (Qv.Q.S.whitney l).core z_α = (Qv.Q.cornerChart l).chart.scaledEmbed (F α 0) →
        G α 0 = euc2ProdToEuc4 (z_α.1, 0)) ∧
      (∀ α₁ ∈ Metric.ball (0 : ℝ) α_H, ∀ α₂ ∈ Metric.ball (0 : ℝ) α_H, ∀ z₁ z₂ : ClosedD2,
        ‖z₁.1 - x_l.1‖ < δ_W → ‖z₂.1 - x_l.1‖ < δ_W →
        (Qv.Q.S.whitney l).core z₁ = (Qv.Q.cornerChart l).chart.scaledEmbed (F α₁ 0) →
        (Qv.Q.S.whitney l).core z₂ = (Qv.Q.cornerChart l).chart.scaledEmbed (F α₂ 0) →
        c_z * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖) ∧
      (∀ δ_req : ℝ, 0 < δ_req → ∃ α_near : ℝ, 0 < α_near ∧ α_near ≤ α_H ∧
        ∀ α ∈ Metric.ball (0 : ℝ) α_near, ∀ z_α : ClosedD2,
          (Qv.Q.S.whitney l).core z_α = (Qv.Q.cornerChart l).chart.scaledEmbed (F α 0) →
          ‖z_α.1 - x_l.1‖ < δ_req) := by
  classical
  obtain ⟨x_l, hxl_hit, _, _, hxl_uniq⟩ := Qv.Q.private_hit_room l
  obtain ⟨x_tr, hxtr_hit, hq_cl, htr_cl⟩ := Qv.Q.body_transverse l
  have hxtr_eq : x_tr = x_l := congrArg Prod.snd (hxl_uniq l x_tr hxtr_hit)
  subst x_tr
  let W := Qv.Q.S.whitney l
  let chC := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * chC.scale < chC.radius := (Qv.Q.cornerChart l).scale_four
  let oc := OpenChart4D_A4.ofSmoothChart4D chC hR4
  let chM := chartAt Euc4 (Qv.Q.q l)
  let p_W : Euc4 := euc2ProdToEuc4 (x_l.1, 0)
  have hWpW : W.extMap p_W = Qv.Q.q l := by
    change W.extMap (handleToEuc4 (x_l, ⟨0, mem_closedBall_self zero_le_one⟩)) = Qv.Q.q l
    rw [W.extMap_eq]; exact hxl_hit
  let U_W : Set Euc4 := W.extMap ⁻¹' chM.source
  have hUW_open : IsOpen U_W := chM.open_source.preimage W.contMDiff_extMap.continuous
  have hpW_UW : p_W ∈ U_W := show W.extMap p_W ∈ chM.source from hWpW ▸ mem_chart_source Euc4 _
  have hW_cd : ContDiffOn ℝ ∞ (chM ∘ W.extMap) U_W := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
          (chM.open_source.mem_nhds hz)).comp z W.contMDiff_extMap.contMDiffAt)).contDiffWithinAt
  have hW_bij0 : Function.Bijective (fderiv ℝ (chM ∘ W.extMap) p_W) := by
    have h := Qv.Q.S.whitney_bij_fderiv l (x_l, ⟨0, mem_closedBall_self zero_le_one⟩)
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap p_W) ∘ W.extMap) p_W) at h
    rwa [hWpW] at h
  obtain ⟨locW, δ_tgt, δ_W, _, L_W, hδtgt0, hδW0, _, hLW0, hpW_src, hq_tgt, hlocW_eq,
    hball_pW_sub, hW_bij_ball, hW_bilip, hball_tgt, hsym_UW, hlocW_cd⟩ :=
    swP1MidJ_02D_local_inv_ball_euc4 hUW_open hpW_UW hW_cd hW_bij0
  have hW_inj_ball : Set.InjOn W.extMap (Metric.ball p_W δ_W) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := congrArg chM hEq
    exact locW.injOn (hball_pW_sub hz₁).1 (hball_pW_sub hz₂).1 (by rwa [hlocW_eq _ (hball_pW_sub hz₁).1, hlocW_eq _ (hball_pW_sub hz₂).1])
  have hW_bij_chart : ∀ z ∈ Metric.ball p_W δ_W,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := fun z hz => by
    let e := chartAt Euc4 (W.extMap z)
    have hmem_m : W.extMap z ∈ chM.source := (hball_pW_sub hz).2
    have hmem_e : W.extMap z ∈ e.source := mem_chart_source Euc4 _
    let O_tr : Set Euc4 := chM.target ∩ chM.symm ⁻¹' e.source
    have hOtr_open : IsOpen O_tr := chM.continuousOn_symm.isOpen_inter_preimage chM.open_target e.open_source
    have htr_cd : ContDiffOn ℝ ∞ (e ∘ chM.symm) O_tr := fun y hy =>
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := W.extMap z)).contMDiffAt (e.open_source.mem_nhds hy.2)).comp y
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt (chM.open_target.mem_nhds hy.1)))).contDiffWithinAt
    have hinv_cd : ContDiffOn ℝ ∞ (chM ∘ e.symm) (e.target ∩ e.symm ⁻¹' chM.source) := fun y hy =>
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt (chM.open_source.mem_nhds hy.2)).comp y
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := W.extMap z)).contMDiffAt (e.open_target.mem_nhds hy.1)))).contDiffWithinAt
    have hO2_open : IsOpen (e.target ∩ e.symm ⁻¹' chM.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target chM.open_source
    have hy0 : chM (W.extMap z) ∈ O_tr := ⟨chM.map_source hmem_m, by change chM.symm (chM (W.extMap z)) ∈ e.source; rw [chM.left_inv hmem_m]; exact hmem_e⟩
    have hy1 : e (W.extMap z) ∈ e.target ∩ e.symm ⁻¹' chM.source := ⟨e.map_source hmem_e, by change e.symm (e (W.extMap z)) ∈ chM.source; rw [e.left_inv hmem_e]; exact hmem_m⟩
    have hd_tr := (htr_cd.contDiffAt (hOtr_open.mem_nhds hy0)).differentiableAt (by simp)
    have hd_inv := (hinv_cd.contDiffAt (hO2_open.mem_nhds hy1)).differentiableAt (by simp)
    have htr_bij : Function.Bijective (fderiv ℝ (e ∘ chM.symm) (chM (W.extMap z))) := by
      have hev : ((chM ∘ e.symm) ∘ (e ∘ chM.symm)) =ᶠ[𝓝 (chM (W.extMap z))] id := by
        filter_upwards [hOtr_open.mem_nhds hy0] with y hy
        change chM (e.symm (e (chM.symm y))) = y
        rw [e.left_inv hy.2, chM.right_inv hy.1]
      have hd_inv' : DifferentiableAt ℝ (chM ∘ e.symm) ((e ∘ chM.symm) (chM (W.extMap z))) := by
        change DifferentiableAt ℝ (chM ∘ e.symm) (e (chM.symm (chM (W.extMap z)))); rwa [chM.left_inv hmem_m]
      have hc := ((hd_inv'.hasFDerivAt.comp _ hd_tr.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
      have hinj : Function.Injective (fderiv ℝ (e ∘ chM.symm) (chM (W.extMap z))) := fun a b hab => by
        have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (a - b)) hc
        simp [hab] at this; exact sub_eq_zero.mp this.symm
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hevW : (e ∘ W.extMap) =ᶠ[𝓝 z] ((e ∘ chM.symm) ∘ (chM ∘ W.extMap)) := by
      filter_upwards [hUW_open.mem_nhds hmem_m] with w hw
      change e (W.extMap w) = e (chM.symm (chM (W.extMap w))); rw [chM.left_inv hw]
    have hdW := (hW_cd.contDiffAt (hUW_open.mem_nhds hmem_m)).differentiableAt (by simp)
    rw [hevW.fderiv_eq, fderiv_comp z hd_tr hdW]
    exact htr_bij.comp (hW_bij_ball z hz)
  let U_sc : Set Euc4 :=
    Metric.ball (0 : Euc4) 4 ∩
      chC.scaledEmbed ⁻¹' (chM.source ∩ chM ⁻¹' Metric.ball ((chM ∘ W.extMap) p_W) δ_tgt)
  have hUsc_open : IsOpen U_sc :=
    oc.smooth_on.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
      (chM.continuousOn.isOpen_inter_preimage chM.open_source Metric.isOpen_ball)
  have hp0_Usc : F 0 0 ∈ U_sc := by
    refine ⟨hF_ball4 0 (mem_ball_self (by norm_num)) 0 (mem_ball_self (by norm_num)), ?_, ?_⟩
    · show chC.scaledEmbed (F 0 0) ∈ chM.source; rw [hF00, ← hq_cl]; exact mem_chart_source Euc4 _
    · show chM (chC.scaledEmbed (F 0 0)) ∈ Metric.ball ((chM ∘ W.extMap) p_W) δ_tgt
      rw [hF00, ← hq_cl, Function.comp_apply, hWpW]; exact mem_ball_self hδtgt0
  have hsc_cd : ContDiffOn ℝ ∞ (chM ∘ chC.scaledEmbed) U_sc := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
          (chM.open_source.mem_nhds hz.2.1)).comp z
        (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hz.1)))).contDiffWithinAt
  have hsc_bij0 : Function.Bijective (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)) := by
    have h := oc.comp_regular contDiffAt_id hp0_Usc.1 (by rw [fderiv_id]; exact Function.bijective_id)
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (chC.scaledEmbed (F 0 0)) ∘ chC.scaledEmbed) (F 0 0)) at h
    dsimp only [chM]; rw [hF00] at h ⊢; rw [← hq_cl] at h; exact h
  obtain ⟨_, _, δ_sc, c_sc, _, _, hδsc0, hcsc0, _, _, _, _, _, _, hsc_bilip, _, _, _⟩ :=
    swP1MidJ_02D_local_inv_ball_euc4 hUsc_open hp0_Usc hsc_cd hsc_bij0
  let U_pull : Set (ℝ × Euc4) :=
    (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)) ∩
      (fun p : ℝ × Euc4 => F p.1 p.2) ⁻¹' (U_sc ∩ Metric.ball (F 0 0) δ_sc)
  have hUpull_open : IsOpen U_pull := by
    have hbase : IsOpen (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)) :=
      isOpen_iff_mem_nhds.mpr fun p hp => swP1MidJ_02D_ball_prod_mem_nhds hp.1 hp.2
    exact hF_cd.continuousOn.isOpen_inter_preimage hbase (hUsc_open.inter Metric.isOpen_ball)
  obtain ⟨δ_p, hδp0, hball_Upull⟩ := Metric.isOpen_iff.mp hUpull_open (0, 0)
    ⟨⟨mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩, ⟨hp0_Usc, mem_ball_self hδsc0⟩⟩
  let G : ℝ → Euc4 → Euc4 := fun α z => locW.symm (chM (chC.scaledEmbed (F α z)))
  have hG00 : G 0 0 = p_W := by
    dsimp only [G]; rw [hF00, ← hq_cl, ← hWpW]
    have h := locW.left_inv hpW_src; rwa [hlocW_eq _ hpW_src] at h
  have hG_cd0 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => G p.1 p.2)
      (Metric.ball (0 : ℝ) (min δ_p (1 / 16)) ×ˢ Metric.ball (0 : Euc4) (min δ_p (1 / 8))) := fun p hp => by
    have hpU : p ∈ U_pull := hball_Upull (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hp.1).trans_le (min_le_left _ _))
        ((mem_ball_zero_iff.mp hp.2).trans_le (min_le_left _ _)))
    have h1 := hF_cd.contDiffAt (swP1MidJ_02D_ball_prod_mem_nhds hpU.1.1 hpU.1.2)
    have h2 := hsc_cd.contDiffAt (hUsc_open.mem_nhds hpU.2.1)
    have h3 := hlocW_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hpU.2.1.2.2)
    exact (h3.comp p (h2.comp p h1)).contDiffWithinAt
  have hG_cont0 : ContinuousAt (fun p : ℝ × Euc4 => G p.1 p.2) (0, 0) :=
    hG_cd0.continuousOn.continuousAt (swP1MidJ_02D_ball_prod_mem_nhds
      (mem_ball_self (lt_min hδp0 (by norm_num))) (mem_ball_self (lt_min hδp0 (by norm_num))))
  obtain ⟨δ_g, hδg0, hδg⟩ := Metric.continuousAt_iff.mp hG_cont0 (δ_W / 2) (half_pos hδW0)
  let α_H : ℝ := min (min δ_p (1 / 16)) δ_g
  let r_H : ℝ := min (min δ_p (1 / 8)) δ_g
  have hαH0 : 0 < α_H := lt_min (lt_min hδp0 (by norm_num)) hδg0
  have hrH0 : 0 < r_H := lt_min (lt_min hδp0 (by norm_num)) hδg0
  have hprod_Upull : Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H ⊆ U_pull := fun p hp =>
    hball_Upull (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hp.1).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        ((mem_ball_zero_iff.mp hp.2).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have hG_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => G p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) :=
    hG_cd0.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) (Metric.ball_subset_ball (min_le_left _ _)))
  have hG_in_ball : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
      G α z ∈ Metric.ball p_W (δ_W / 2) := fun α hα z hz => by
    have hd : dist (α, z) (0, 0) < δ_g := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hα).trans_le (min_le_right _ _))
        ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _))
    have hlt := hδg hd; rwa [hG00] at hlt
  have hG_lift : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
      W.extMap (G α z) = chC.scaledEmbed (F α z) := fun α hα z hz => by
    have hp := (hprod_Upull (show (α, z) ∈ Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H from ⟨hα, hz⟩)).2.1
    have hinv : chM (W.extMap (G α z)) = chM (chC.scaledEmbed (F α z)) := by
      have h1 := locW.right_inv (hball_tgt hp.2.2)
      rwa [hlocW_eq _ (locW.map_target (hball_tgt hp.2.2))] at h1
    exact chM.injOn (hsym_UW _ hp.2.2) hp.2.1 hinv
  let H_loc : ℝ → Euc4 → Euc4 := fun α z => G α z - G α 0
  have hHloc_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) :=
    hG_cd.sub (fun p hp =>
      ((hG_cd.contDiffAt (swP1MidJ_02D_ball_prod_mem_nhds hp.1 (mem_ball_self hrH0))).comp p
        (contDiffAt_fst.prodMk (contDiffAt_const (c := (0 : Euc4))))).contDiffWithinAt)
  have hdG0 : DifferentiableAt ℝ (G 0) 0 :=
    ((hG_cd.contDiffAt (swP1MidJ_02D_ball_prod_mem_nhds (mem_ball_self hαH0) (mem_ball_self hrH0))).comp (0 : Euc4)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hHloc0_fd : fderiv ℝ (H_loc 0) 0 = fderiv ℝ (G 0) 0 :=
    (hdG0.hasFDerivAt.sub (hasFDerivAt_const (G 0 0) 0)).congr_fderiv (sub_zero _) |>.fderiv
  have hWG_fd : (fderiv ℝ (chM ∘ W.extMap) p_W).comp (fderiv ℝ (G 0) 0) =
      (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)).comp (fderiv ℝ (F 0) 0) := by
    have hdW : DifferentiableAt ℝ (chM ∘ W.extMap) (G 0 0) := by
      rw [hG00]; exact (hW_cd.contDiffAt (hUW_open.mem_nhds hpW_UW)).differentiableAt (by simp)
    have hdsc := (hsc_cd.contDiffAt (hUsc_open.mem_nhds hp0_Usc)).differentiableAt (by simp)
    have h1 : HasFDerivAt ((chM ∘ W.extMap) ∘ G 0) ((fderiv ℝ (chM ∘ W.extMap) p_W).comp (fderiv ℝ (G 0) 0)) 0 := by
      have := hdW.hasFDerivAt.comp 0 hdG0.hasFDerivAt; rwa [hG00] at this
    have h2 := hdsc.hasFDerivAt.comp 0 hdF0.hasFDerivAt
    have hev : ((chM ∘ W.extMap) ∘ G 0) =ᶠ[𝓝 (0 : Euc4)] ((chM ∘ chC.scaledEmbed) ∘ F 0) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrH0) fun z hz => congrArg chM (hG_lift 0 (mem_ball_self hαH0) z hz)
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hHloc0_bij : Function.Bijective (fderiv ℝ (H_loc 0) 0) := by
    rw [hHloc0_fd]
    have hcomp_bij : Function.Bijective ((fderiv ℝ (chM ∘ W.extMap) p_W).comp (fderiv ℝ (G 0) 0)) := by
      rw [hWG_fd]; exact hsc_bij0.comp hF0_bij
    have hinj : Function.Injective (fderiv ℝ (G 0) 0) := Function.Injective.of_comp hcomp_bij.1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp ι₁)) := by
    rw [hHloc0_fd]
    obtain ⟨hcl_diff, htan⟩ := swP1MidJ_02D_fmod0_tangent_eq_clifford hdF0 hF00 hF0_bij hF0_norm
    let clMap : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
    have htr := htr_cl (by change W.extMap p_W = chC.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)); rw [← hq_cl]; exact hWpW)
    have hch_eq : chartAt Euc4 (discCoreMap4D W x_l.1) = chM := by
      have : discCoreMap4D W x_l.1 = Qv.Q.q l := hWpW; rw [this]
    have hfd_wCore : fderiv ℝ (chM ∘ discCoreMap4D W) x_l.1 = (fderiv ℝ (chM ∘ W.extMap) p_W).comp ι₁ := by
      have hdW0 := (hW_cd.contDiffAt (hUW_open.mem_nhds hpW_UW)).differentiableAt (by simp)
      have haff : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, 0)) ι₁ x_l.1 :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x_l.1 ((hasFDerivAt_id x_l.1).prodMk (hasFDerivAt_const (0 : Euc 2) x_l.1))
      exact (hdW0.hasFDerivAt.comp x_l.1 haff).fderiv
    have hfd_cl : fderiv ℝ (chM ∘ fun u : Euc 2 => chC.scaledEmbed (clMap u)) 0 =
        (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)).comp (fderiv ℝ clMap 0) := by
      have hdsc : DifferentiableAt ℝ (chM ∘ chC.scaledEmbed) (clMap 0) := by
        rw [show clMap 0 = F 0 0 from hF00.symm]
        exact (hsc_cd.contDiffAt (hUsc_open.mem_nhds hp0_Usc)).differentiableAt (by simp)
      change fderiv ℝ ((chM ∘ chC.scaledEmbed) ∘ clMap) 0 = _
      rw [fderiv_comp (0 : Euc 2) hdsc hcl_diff, show clMap 0 = F 0 0 from hF00.symm]
    have hsurj : Function.Surjective (euc4SndCLM.comp ((fderiv ℝ (G 0) 0).comp ι₁)) := fun y => by
      have hmem : fderiv ℝ (chM ∘ W.extMap) p_W (euc2ProdToEuc4 (0, y)) ∈
          LinearMap.range (fderiv ℝ (chM ∘ discCoreMap4D W) x_l.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chM ∘ fun u : Euc 2 => chC.scaledEmbed (clMap u)) 0).toLinearMap := by
        have htr' := htr; dsimp only at htr'; rw [hch_eq] at htr'; rw [htr']; exact Submodule.mem_top
      rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨_, ⟨w, rfl⟩, _, ⟨u, rfl⟩, hsum⟩
      obtain ⟨v, hF_eq_cl⟩ := htan u; rw [hfd_wCore, hfd_cl] at hsum
      have h2_eq : (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)) ((fderiv ℝ (F 0) 0) (ι₁ v)) =
          (fderiv ℝ (chM ∘ W.extMap) p_W) ((fderiv ℝ (G 0) 0) (ι₁ v)) :=
        (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (ι₁ v)) hWG_fd).symm
      change (fderiv ℝ (chM ∘ W.extMap) p_W) (ι₁ w) +
          (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)) ((fderiv ℝ clMap 0) u) =
          (fderiv ℝ (chM ∘ W.extMap) p_W) (euc2ProdToEuc4 (0, y)) at hsum
      rw [← hF_eq_cl] at hsum
      change (fderiv ℝ (chM ∘ W.extMap) p_W) (ι₁ w) +
          (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)) ((fderiv ℝ (F 0) 0) (ι₁ v)) =
          (fderiv ℝ (chM ∘ W.extMap) p_W) (euc2ProdToEuc4 (0, y)) at hsum
      rw [h2_eq, ← map_add] at hsum
      have h2 := congrArg euc4SndCLM (hW_bij0.1 hsum); rw [map_add] at h2
      have hι0 : euc4SndCLM (ι₁ w) = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hy0 : euc4SndCLM (euc2ProdToEuc4 (0, y)) = y := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, y))).2 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hι0, zero_add, hy0] at h2; exact ⟨v, h2⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  let c_z : ℝ := c_sc / (128 * L_W)
  have hcz0 : 0 < c_z := by dsimp only [c_z]; positivity
  have hsub_norm : ∀ u₁ u₂ : Euc 2, ‖euc2ProdToEuc4 (u₁, 0) - euc2ProdToEuc4 (u₂, 0)‖ = ‖u₁ - u₂‖ := fun u₁ u₂ => by
    have hsub : euc2ProdToEuc4 (u₁, (0 : Euc 2)) - euc2ProdToEuc4 (u₂, 0) = euc2ProdToEuc4 (u₁ - u₂, 0) := by
      change euc2ProdToEuc4CLM (u₁, 0) - euc2ProdToEuc4CLM (u₂, 0) = euc2ProdToEuc4CLM (u₁ - u₂, 0)
      rw [← map_sub]; simp
    rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs]
  refine ⟨x_l, δ_W, α_H, r_H, c_z, G, H_loc, hxl_hit, hδW0, hαH0, (min_le_left _ _).trans (min_le_right _ _),
    hrH0, (min_le_left _ _).trans (min_le_right _ _), hcz0, hW_inj_ball, hW_bij_chart,
    hHloc_cd, fun _ _ => sub_self _, fun _ _ => rfl, hG_in_ball, hHloc0_bij, hTrans, hG_lift, ?_, ?_, ?_⟩
  · intro α _ z_α hzW hhit
    have hmem : euc2ProdToEuc4 (z_α.1, 0) ∈ Metric.ball p_W δ_W := by
      rw [mem_ball, dist_eq_norm, hsub_norm]; exact hzW
    have hEq_M : chC.scaledEmbed (F α 0) = W.extMap (euc2ProdToEuc4 (z_α.1, 0)) := by
      rw [← hhit]; exact (W.extMap_eq (z_α, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    dsimp only [G]; rw [hEq_M]
    have h := locW.left_inv (hball_pW_sub hmem).1
    rwa [hlocW_eq _ (hball_pW_sub hmem).1] at h
  · intro α₁ hα₁ α₂ hα₂ z₁ z₂ hz₁ hz₂ hhit₁ hhit₂
    have hm1 : euc2ProdToEuc4 (z₁.1, 0) ∈ Metric.ball p_W δ_W := by rw [mem_ball, dist_eq_norm, hsub_norm]; exact hz₁
    have hm2 : euc2ProdToEuc4 (z₂.1, 0) ∈ Metric.ball p_W δ_W := by rw [mem_ball, dist_eq_norm, hsub_norm]; exact hz₂
    have h16_1 : α₁ ∈ Metric.ball (0 : ℝ) (1 / 16) := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hα₁
    have h16_2 : α₂ ∈ Metric.ball (0 : ℝ) (1 / 16) := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hα₂
    have hF1_sc : F α₁ 0 ∈ Metric.ball (F 0 0) δ_sc :=
      (hprod_Upull (show (α₁, (0 : Euc4)) ∈ Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H from
        ⟨hα₁, mem_ball_self hrH0⟩)).2.2
    have hF2_sc : F α₂ 0 ∈ Metric.ball (F 0 0) δ_sc :=
      (hprod_Upull (show (α₂, (0 : Euc4)) ∈ Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H from
        ⟨hα₂, mem_ball_self hrH0⟩)).2.2
    have hEq1 : W.extMap (euc2ProdToEuc4 (z₁.1, 0)) = chC.scaledEmbed (F α₁ 0) :=
      (W.extMap_eq (z₁, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hhit₁
    have hEq2 : W.extMap (euc2ProdToEuc4 (z₂.1, 0)) = chC.scaledEmbed (F α₂ 0) :=
      (W.extMap_eq (z₂, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hhit₂
    have hup := (hW_bilip _ hm1 _ hm2).2
    rw [hsub_norm] at hup
    have hlo : c_sc * ‖F α₁ 0 - F α₂ 0‖ ≤ ‖chM (chC.scaledEmbed (F α₁ 0)) - chM (chC.scaledEmbed (F α₂ 0))‖ :=
      (hsc_bilip _ hF1_sc _ hF2_sc).1
    change ‖chM (W.extMap (euc2ProdToEuc4 (z₁.1, 0))) - chM (W.extMap (euc2ProdToEuc4 (z₂.1, 0)))‖ ≤ L_W * ‖z₁.1 - z₂.1‖ at hup
    rw [hEq1, hEq2] at hup
    have hF_dist : (1 / 128 : ℝ) * |α₁ - α₂| ≤ ‖F α₁ 0 - F α₂ 0‖ := by
      have hcoord : |((F α₁ 0 - F α₂ 0) : Euc4) 0| ≤ ‖F α₁ 0 - F α₂ 0‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (F α₁ 0 - F α₂ 0) (0 : Fin 4)
      have hc0 : ((F α₁ 0 - F α₂ 0) : Euc4) 0 = (Real.sin α₁ - Real.sin α₂) / 64 := by
        rw [PiLp.sub_apply, hF_center α₁ h16_1, hF_center α₂ h16_2]; simp; ring
      rw [hc0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at hcoord
      have hsin := swP1MidJ_02D_sin_sub_ge h16_1 h16_2
      linarith
    have hmul1 : c_sc * ((1 / 128 : ℝ) * |α₁ - α₂|) ≤ L_W * ‖z₁.1 - z₂.1‖ := by
      nlinarith only [hup, hlo, hF_dist, hcsc0]
    dsimp only [c_z]
    have hmul2 : c_sc / (128 * L_W) * |α₁ - α₂| * L_W = c_sc * ((1 / 128 : ℝ) * |α₁ - α₂|) := by
      field_simp [hLW0.ne']
    nlinarith only [hmul1, hmul2, hLW0]
  · intro δ_req hδreq0
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let K_out : Set ClosedD2 := {z : ClosedD2 | δ_req ≤ ‖z.1 - x_l.1‖}
    have hKout_cl : IsClosed K_out :=
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    have hImg_cl : IsClosed (W.core '' K_out) := (hKout_cl.isCompact.image W.core.continuous).isClosed
    have hmiss : Qv.Q.q l ∉ W.core '' K_out := by
      rintro ⟨z, hz, hEq⟩
      have hzx : z = x_l := congrArg Prod.snd (hxl_uniq l z hEq)
      change δ_req ≤ ‖z.1 - x_l.1‖ at hz
      rw [hzx, sub_self, norm_zero] at hz; linarith
    have hF0_cont : ContinuousAt (fun α : ℝ => chC.scaledEmbed (F α 0)) 0 := by
      have hg : ContinuousAt (fun p : ℝ × Euc4 => F p.1 p.2) ((0 : ℝ), (0 : Euc4)) :=
        hF_cd.continuousOn.continuousAt
          (swP1MidJ_02D_ball_prod_mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16))
            (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8)))
      have hf : ContinuousAt (fun α : ℝ => (α, (0 : Euc4))) (0 : ℝ) :=
        continuousAt_id.prodMk continuousAt_const
      have hF_at : ContinuousAt (fun α : ℝ => F α 0) (0 : ℝ) :=
        ContinuousAt.comp (g := fun p : ℝ × Euc4 => F p.1 p.2) (f := fun α : ℝ => (α, (0 : Euc4))) (x := (0 : ℝ)) hg hf
      exact ContinuousAt.comp (g := chC.scaledEmbed) (f := fun α : ℝ => F α 0) (x := (0 : ℝ))
        (oc.smooth_on.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp0_Usc.1)) hF_at
    have hmem_nhds : (fun α : ℝ => chC.scaledEmbed (F α 0)) ⁻¹' (W.core '' K_out)ᶜ ∈ 𝓝 (0 : ℝ) :=
      hF0_cont.preimage_mem_nhds (hImg_cl.isOpen_compl.mem_nhds (by rw [hF00, ← hq_cl]; exact hmiss))
    obtain ⟨δ_n, hδn0, hδn⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    refine ⟨min δ_n α_H, lt_min hδn0 hαH0, min_le_right _ _, fun α hα z_α hhit => ?_⟩
    by_contra hge; push Not at hge
    have h1 := hδn (Metric.ball_subset_ball (min_le_left _ _) hα)
    exact h1 ⟨z_α, hge, hhit⟩

private lemma swP1MidJ_02D_isOpen_image_of_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {V U : Set Euc4}
    (hU : IsOpen U) (hUV : U ⊆ V)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f V)
    (hbij : ∀ x ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxU, rfl⟩
  let e := chartAt Euc4 (f x)
  let W₀ : Set Euc4 := U ∩ f ⁻¹' e.source
  have hW₀_open : IsOpen W₀ := (hcd.continuousOn.mono hUV).isOpen_inter_preimage hU e.open_source
  have hxW : x ∈ W₀ := ⟨hxU, mem_chart_source Euc4 (f x)⟩
  have hcdW : ContDiffOn ℝ ∞ (e ∘ f) W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hcd.mono (inter_subset_left.trans hUV)) fun _ h => h.2)
  have hbx := hbij x (hUV hxU)
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ f) x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt (e ∘ f) (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcdW.contDiffAt (hW₀_open.mem_nhds hxW)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ f)
  have hT_open : IsOpen (loc.target ∩ loc.symm ⁻¹' W₀) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW₀_open
  have hN_open : IsOpen (e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hT_open
  have hfx_N : f x ∈ e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀) := by
    refine ⟨mem_chart_source Euc4 (f x), loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    change loc.symm (loc x) ∈ W₀; rw [loc.left_inv hsf.mem_toOpenPartialHomeomorph_source]; exact hxW
  refine Filter.mem_of_superset (hN_open.mem_nhds hfx_N) fun y hy => ?_
  exact ⟨loc.symm (e y), hy.2.2.1, e.injOn hy.2.2.2 hy.1 (loc.right_inv hy.2.1)⟩

private lemma swP1MidJ_02D_donor_chord_props
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {l : Qv.Q.S.κ} {α w : ℝ} {hα : |α| ≤ 1 / 16} {hw0 : 0 < w} {hw32 : w ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα hw0 hw32) :
    let F_don := T.torusMap ∘ torusNormalScale (1 / 2)
    let H_don := F_don ∘ torusChordMap
    ∃ U₁ : Set Euc4, IsOpen U₁ ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H_don U₁ ∧
      (∀ z ∈ U₁, Function.Bijective (fderiv ℝ (chartAt Euc4 (H_don z) ∘ H_don) z)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        z ∈ U₁ ∧ H_don z ∈ T.torusMap '' swarmFullThickTorus4D) ∧
      Set.InjOn H_don {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        H_don z ∉ F_don '' modelPuncturedTorus4D) := by
  intro F_don H_don
  have hHalf : ∀ {z : Euc4}, z ∈ swarmFullThickTorus4D → torusNormalScale (1 / 2) z ∈ swarmFullThickTorus4D := by
    rintro _ ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    rw [torusNormalScale_torusThickMap hθ hφ hv]
    exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith, rfl⟩
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open
    T.htor_cd T.htor_bij (contDiffOn_torusNormalScale (1 / 2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hfull : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      torusChordMap z ∈ swarmFullThickTorus4D := fun z hq hv => by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv
  refine ⟨U₁, hU₁, hHcd, hHbij, fun z hq hv => ?_, ?_, ?_⟩
  · have hf := hfull z hq hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod z).1‖ < 1; linarith, by change ‖(euc4ToEuc2Prod z).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hf).1, T.htor_dom_full (hHalf hf)⟩⟩, ⟨_, hHalf hf, rfl⟩⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hf1 := hfull z₁ hz₁.1 hz₁.2; have hf2 := hfull z₂ hz₂.1 hz₂.2
    have hts := T.htor_inj_full (hHalf hf1) (hHalf hf2) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1 hts
    have h1 := (torusChordInv_torusChordMap (by linarith [hz₁.1]) (by linarith [hz₁.2])).2
    have h2 := (torusChordInv_torusChordMap (by linarith [hz₂.1]) (by linarith [hz₂.2])).2
    rw [← h1, ← h2, hcm]
  · intro z hq hv ⟨y, hy, hEq⟩
    have hf1 := hfull z hq.le hv; have hf2 := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hy
    have hts := T.htor_inj_full (hHalf hf2) (hHalf hf1) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf2).1 (swarmFullThickTorus4D_subset_openDom hf1).1 hts
    rcases hy with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hge, _⟩, rfl⟩
    have hcd := torusChordInv_torusChordMap (w := z) (by linarith) (by linarith)
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    have hsq := torusChordInv_fst_norm_sq (hcm.symm ▸ hcd.1)
    rw [h1.1, h1.2.1, hcm, hcd.2] at hsq
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hge
    nlinarith only [hge, hsq, hq, norm_nonneg (euc4ToEuc2Prod z).1]

private lemma swP1MidJ_02D_build_single_Aout
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ)
    {x_l : ClosedD2} {δ_W δ_far α_H r_H α_cut0 R_col r_unell r_inj L_φ : ℝ}
    {b_q b_w_base : Bool} {G H_loc : ℝ → Euc4 → Euc4} {φ_cut : ℝ → Euc 2 → Euc 2}
    {Z_far : Set M}
    (hδW0 : 0 < δ_W) (hδfar0 : 0 < δ_far) (hδfar_le : δ_far ≤ δ_W) (hδfar_le1 : δ_far ≤ 1)
    (hrunell0 : 0 < r_unell) (hrunell_lt : r_unell < min (r_inj / 2) (1 / 8))
    (hrinj0 : 0 < r_inj) (hrinj_le : r_inj ≤ r_H) (hLφ0 : 0 < L_φ)
    (hW_inj : Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_W))
    (hW_bij : ∀ z ∈ Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_W,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z))
    (hHloc_sub : ∀ α z, H_loc α z = G α z - G α 0)
    (hG_ball : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
      G α z ∈ Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) (δ_W / 2))
    (hG_lift : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
      (Qv.Q.S.whitney l).extMap (G α z) = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α z))
    (hLφ_bd : ∀ α ∈ Metric.ball (0 : ℝ) α_cut0, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut α v‖ ≤ L_φ * ‖v‖)
    (hZfar_sub : cdxUltra25B_angularReserveUnion Qv ⊆ Z_far)
    (hZfar_cont : ∀ {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
      (hw0 : 0 < w) (_hw_le : w ≤ α / 8) (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
      (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα16 hw0 hw32) {z : Euc4},
      r_unell / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_far)
    (hδfar_disj : Disjoint ((Qv.Q.S.whitney l).extMap '' Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_far) Z_far)
    (hEucBuild : ∀ α ∈ Metric.ball (0 : ℝ) α_cut0, ∀ flipW b_pole : Bool,
      ∀ {R_in R_sync R_mid d_ref : ℝ},
        0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col → 0 < d_ref →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ d_ref ∧
          ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_euc : Cdx25B2RegularAnnulus Euc4,
              (∀ q : attachingRegion,
                A_euc.F (handleToEuc4 q.1) =
                  euc2ProdToEuc4 (ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1)) ∧
              (∀ q : attachingRegion,
                A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H_loc α (euc2ProdToEuc4 (r_unell • tgReflX2D b_q q.1.1.1,
                    ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1))) ∧
              (∀ z ∈ cdx25B_annulus,
                R_in ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
                ((‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_mid ∧
                  ‖(euc4ToEuc2Prod (A_euc.F z)).1 -
                    swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ •
                      φ_cut α (euc4SndCLM (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                 (R_mid ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
                  ∃ w ∈ Metric.ball (0 : Euc4) r_inj,
                    ‖(euc4ToEuc2Prod w).1‖ ≤ r_unell ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_ref ∧
                    A_euc.F z = H_loc α w))) ∧
              (∀ z ∈ cdx25B_openAnnulus,
                (‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_mid ∧
                  ‖(euc4ToEuc2Prod (A_euc.F z)).1 -
                    swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ •
                      φ_cut α (euc4SndCLM (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                (R_mid ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
                  ∃ w ∈ Metric.ball (0 : Euc4) r_inj,
                    ‖(euc4ToEuc2Prod w).1‖ < r_unell ∧ ‖(euc4ToEuc2Prod w).2‖ < d_ref ∧
                    A_euc.F z = H_loc α w)))
    {α w_don : ℝ} (hα0 : 0 < α) (hα_200 : α ≤ 1 / 200)
    (hα_c0 : α ∈ Metric.ball (0 : ℝ) α_cut0) (hα_H : α ∈ Metric.ball (0 : ℝ) α_H)
    (hw0 : 0 < w_don) (hw_le : w_don ≤ α / 8) (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32)
    (z_α : ClosedD2) (hz_near : ‖z_α.1 - x_l.1‖ < δ_far / 4)
    (hGα0 : G α 0 = euc2ProdToEuc4 (z_α.1, 0))
    (flipW b_pole : Bool) {R_in R_sync R_mid d_thin : ℝ}
    (hRin0 : 0 < R_in) (hRis : R_in < R_sync) (hRsm : R_sync < R_mid) (hRmc : R_mid < R_col)
    (hRmid_far : (1 + L_φ) * R_mid < δ_far / 4) (hd0 : 0 < d_thin) (hd1 : d_thin ≤ 1) :
    let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
    let H_don := F_don ∘ torusChordMap
    ∃ ρ_max : ℝ, 0 < ρ_max ∧
      ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
        ∃ A_out : Cdx25B2RegularAnnulus M,
          (∀ q : attachingRegion,
            A_out.F (handleToEuc4 q.1) =
              (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
                (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1,
                tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1))) ∧
          (∀ y ∈ A_out.F '' cdx25B_annulus,
            (∃ u v : Euc 2,
              euc2ProdToEuc4 (z_α.1 + u, v) ∈ Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_far ∧
              R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
              ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut α v‖ ≤ 2 * ρ_w ∧
              y = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1 + u, v))) ∨
            (y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∨
             y ∈ H_don '' {w : Euc4 | r_unell / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
               ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})) ∧
          (∀ z ∈ Metric.ball (euc2ProdToEuc4 (x_l.1, 0)) δ_far,
            ‖(euc4ToEuc2Prod z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' cdx25B_annulus) ∧
          Disjoint (A_out.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D) := by
  intro F_don H_don
  let T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα16 (by norm_num) le_rfl :=
    SwarmV5.swarmLiftParTorus Qv hLift l false hα16 (by norm_num) le_rfl
  let H_ref := (T_ref.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
  obtain ⟨U₁, _hU₁_open, hHdon_cd, hHdon_bij, hHdon_mem, hHdon_inj, hHdon_notD⟩ := swP1MidJ_02D_donor_chord_props T_don
  have hψ_cont0 : ContinuousAt (swP1MidJ_normReparam w_don) 0 :=
    (swP1MidJ_normReparam_contDiffOn hw0 hw32).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hψ0 : swP1MidJ_normReparam w_don 0 = 0 := by
    unfold swP1MidJ_normReparam; ext i; fin_cases i <;> simp
  obtain ⟨δ_ψ, hδψ0, hδψ⟩ := Metric.continuousAt_iff.mp hψ_cont0 d_thin hd0
  let d_ref : ℝ := min (min (δ_ψ / 2) (4 * w_don)) (r_inj / 2)
  have hdref0 : 0 < d_ref := lt_min (lt_min (half_pos hδψ0) (by positivity)) (half_pos hrinj0)
  have hdref_4w : d_ref ≤ 4 * w_don := (min_le_left _ _).trans (min_le_right _ _)
  have hdref_rinj : d_ref ≤ r_inj / 2 := min_le_right _ _
  have hψ_lt_thin : ∀ w : Euc 2, ‖w‖ ≤ d_ref → ‖swP1MidJ_normReparam w_don w‖ < d_thin := fun w hw => by
    have hw_lt : ‖w‖ < δ_ψ := (hw.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδψ0)
    have hlt := hδψ (by rwa [dist_zero_right])
    rwa [hψ0, dist_zero_right] at hlt
  obtain ⟨ρ_euc, hρeuc0, _hρeuc_le, hBuildEuc⟩ :=
    hEucBuild α hα_c0 flipW b_pole hRin0 hRis hRsm hRmc hdref0
  obtain ⟨ρ_don, hρdon0, _hρdon_le, hBuildDon⟩ :=
    swP1MidJ_02D1_donor_width_and_expand_annulus T_don T_ref hrunell0
      (hrunell_lt.trans_le (min_le_right _ _)) b_q (b_w_base == (flipW == b_pole))
  let ρ_max : ℝ := min (min ρ_euc ρ_don) (min (d_ref / 2) (δ_far / 16))
  have hρmax0 : 0 < ρ_max :=
    lt_min (lt_min hρeuc0 hρdon0) (lt_min (half_pos hdref0) (div_pos hδfar0 (by norm_num)))
  refine ⟨ρ_max, hρmax0, fun {ρ_w} hρ0 hρle => ?_⟩
  have hρ_euc : ρ_w ≤ ρ_euc := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_don : ρ_w ≤ ρ_don := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_dref : ρ_w < d_ref := (hρle.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hdref0)
  have hρ_far : ρ_w ≤ δ_far / 16 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_ann, hAe_open⟩ := hBuildEuc hρ0 hρ_euc
  obtain ⟨A_don, hAd_in, hAd_out, hAd_ann, _hAd_open, _, hAd_disj_D⟩ := hBuildDon hρ0 hρ_don
  let W := Qv.Q.S.whitney l
  let z₀ : Euc4 := euc2ProdToEuc4 (z_α.1, 0)
  let p_W : Euc4 := euc2ProdToEuc4 (x_l.1, 0)
  let sh : Euc4 → Euc4 := fun x => z₀ + x
  have hRmid0 : 0 < R_mid := hRin0.trans (hRis.trans hRsm)
  have hRmid_le1 : R_mid ≤ 1 := by nlinarith only [hRmid_far, hRmid0, hLφ0, hδfar_le1]
  have hrunell_8 : r_unell < 1 / 8 := hrunell_lt.trans_le (min_le_right _ _)
  have hrunell_rinj : r_unell < r_inj / 2 := hrunell_lt.trans_le (min_le_left _ _)
  have hsh_mk : ∀ u v : Euc 2, sh (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (z_α.1 + u, v) := fun u v => by
    change euc2ProdToEuc4CLM (z_α.1, 0) + euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (z_α.1 + u, v)
    rw [← map_add]; congr 1; exact Prod.ext rfl (zero_add v)
  have hsh_sub_pW : ∀ u v : Euc 2,
      sh (euc2ProdToEuc4 (u, v)) - p_W = euc2ProdToEuc4 ((z_α.1 - x_l.1) + u, v) := fun u v => by
    rw [hsh_mk]
    change euc2ProdToEuc4CLM (z_α.1 + u, v) - euc2ProdToEuc4CLM (x_l.1, 0) =
      euc2ProdToEuc4CLM ((z_α.1 - x_l.1) + u, v)
    rw [← map_sub]; congr 1
    exact Prod.ext (show (z_α.1 + u) - x_l.1 = (z_α.1 - x_l.1) + u by abel) (sub_zero v)
  have hsh_snd : ∀ x : Euc4, (euc4ToEuc2Prod (sh x)).2 = (euc4ToEuc2Prod x).2 := fun x => by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, hsh_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hLow_ball : ∀ x : Euc4,
      ‖(euc4ToEuc2Prod x).2‖ ≤ R_mid →
      ‖(euc4ToEuc2Prod x).1 -
        swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod x).2‖ •
          φ_cut α (euc4SndCLM x)‖ ≤ 2 * ρ_w →
      sh x ∈ Metric.ball p_W δ_far := fun x hv hu => by
    set u := (euc4ToEuc2Prod x).1
    set v := (euc4ToEuc2Prod x).2
    have hu' : ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut α v‖ ≤ 2 * ρ_w := hu
    have hb_mem := swP1MidJ_02D1_shearBump_mem_Icc R_sync R_mid ‖v‖
    have hv_cb : v ∈ Metric.closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr (hv.trans hRmid_le1)
    have hφ_le : ‖φ_cut α v‖ ≤ L_φ * R_mid :=
      (hLφ_bd α hα_c0 v hv_cb).trans (mul_le_mul_of_nonneg_left hv hLφ0.le)
    have hbφ_le : ‖swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut α v‖ ≤ L_φ * R_mid := by
      rw [norm_smul, Real.norm_of_nonneg hb_mem.1]
      nlinarith only [hb_mem.1, hb_mem.2, hφ_le, norm_nonneg (φ_cut α v)]
    have hu_le : ‖u‖ ≤ 2 * ρ_w + L_φ * R_mid := by
      have htri := norm_sub_norm_le u (swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut α v)
      linarith [htri, hu', hbφ_le]
    rw [mem_ball, dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod x, hsh_sub_pW]
    have hnp := swP1MidJ_02D_norm_prod ((z_α.1 - x_l.1) + u) v
    have hadd := norm_add_le (z_α.1 - x_l.1) u
    nlinarith only [hnp, hadd, hu_le, hv, hz_near, hρ_far, hRmid_far, hδfar0]
  have hHloc_lift_don : ∀ w ∈ Metric.ball (0 : Euc4) r_inj,
      ‖(euc4ToEuc2Prod w).1‖ ≤ r_unell → ‖(euc4ToEuc2Prod w).2‖ ≤ d_ref →
      sh (H_loc α w) ∈ Metric.ball p_W δ_W ∧
      W.extMap (sh (H_loc α w)) =
        H_don (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, swP1MidJ_normReparam w_don (euc4ToEuc2Prod w).2)) :=
    fun w hw_inj hw1 hw2 => by
      have hw_rH : w ∈ Metric.ball (0 : Euc4) r_H := Metric.ball_subset_ball hrinj_le hw_inj
      have hsh_eq : sh (H_loc α w) = G α w := by
        dsimp only [sh, z₀]; rw [hHloc_sub α w, ← hGα0]; abel
      refine ⟨?_, ?_⟩
      · rw [hsh_eq]
        exact Metric.ball_subset_ball (half_le_self hδW0.le) (hG_ball α hα_H w hw_rH)
      · rw [hsh_eq, hG_lift α hα_H w hw_rH]
        have hHref_eq : (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α w) = H_ref w := by
          dsimp only [H_ref, swP1MidJ_02D_Fmod, Function.comp_apply]
          exact (T_ref.torusMap_eq _).symm
        rw [hHref_eq]
        have hunit := swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref
          (hw1.trans_lt hrunell_8) (by linarith [hw2.trans hdref_4w, hw0])
        dsimp only [H_don, H_ref, F_don, Function.comp_apply]
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
        exact hunit.symm
  have hHdon_mem_Zfar : ∀ w : Euc4,
      r_unell / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 →
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → H_don w ∈ Z_far := fun w hw_lo hw_hi hw2 => by
    set q := (euc4ToEuc2Prod w).1
    set v := (euc4ToEuc2Prod w).2
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hw_hi).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hw_hi).trans (by norm_num)
    have hsc : torusNormalScale (1 / 2) (torusChordMap w) = torusChordMap (euc2ProdToEuc4 (q, (1 / 2 : ℝ) • v)) := by
      unfold torusChordMap
      rw [torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hw2,
        euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [H_don, F_don, Function.comp_apply]; rw [hsc]
    exact hZfar_cont hα0 hα_200 hw0 hw_le hα16 hw32 T_don
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_lo)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have hFdon_sub_Zfar : F_don '' modelPuncturedTorus4D ⊆ Z_far := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : torusNormalScale (1 / 2) y ∈ modelPuncturedTorus4D := by
      rcases hy with ⟨⟨⟨θ, φ⟩, v⟩, hcond, rfl⟩
      have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
      have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      rw [torusNormalScale_torusThickMap hθ hφ hv]
      refine ⟨⟨⟨θ, φ⟩, ⟨(1 / 2 : ℝ) • v.1, mem_closedBall_zero_iff.mpr ?_⟩⟩, ⟨hcond.1, trivial⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    exact hZfar_sub (Set.mem_iUnion.mpr ⟨l, _,
      cdxUltra25B_parTorus_punctured_sub_angularReserveShell false hα0 hα_200 hw0 hw_le ⟨_, hy', rfl⟩,
      (T_don.torusMap_eq _).symm⟩)
  have hsh_cd : ContDiffOn ℝ ∞ sh univ := (contDiff_const.add contDiff_id).contDiffOn
  have hsh_bij : ∀ x ∈ (univ : Set Euc4), Function.Bijective (fderiv ℝ sh x) := fun x _ => by
    have hfd : fderiv ℝ sh x = ContinuousLinearMap.id ℝ Euc4 :=
      (((hasFDerivAt_const z₀ x).add (hasFDerivAt_id x)).congr_fderiv (zero_add _)).fderiv
    rw [hfd]; exact Function.bijective_id
  obtain ⟨hVsh_open, hWsh_cd, hWsh_bij⟩ :=
    cdx25B2_precomp_regular isOpen_univ Metric.isOpen_ball
      W.contMDiff_extMap.contMDiffOn hW_bij hsh_cd hsh_bij
  have hWsh_inj : Set.InjOn (W.extMap ∘ sh) (univ ∩ sh ⁻¹' Metric.ball p_W δ_W) :=
    fun x₁ hx₁ x₂ hx₂ hEq => add_left_cancel (hW_inj hx₁.2 hx₂.2 hEq)
  have hAe_sub_Vsh : A_euc.F '' cdx25B_annulus ⊆ univ ∩ sh ⁻¹' Metric.ball p_W δ_W := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨trivial, ?_⟩
    change sh (A_euc.F z) ∈ Metric.ball p_W δ_W
    rcases (hAe_ann z hz).2 with ⟨hv, hu⟩ | ⟨_, w, hw_inj, hw1, hw2, hEq⟩
    · exact Metric.ball_subset_ball hδfar_le (hLow_ball (A_euc.F z) hv hu)
    · rw [hEq]; exact (hHloc_lift_don w hw_inj hw1 hw2).1
  let A_poleM : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc hVsh_open hWsh_cd hWsh_bij hWsh_inj hAe_sub_Vsh
  have hSeam : ∀ q : attachingRegion,
      A_poleM.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_don.F (handleToEuc4 q.1) := fun q => by
    change W.extMap (sh (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hAe_out q, hAd_in q]
    set w_q := euc2ProdToEuc4 (r_unell • tgReflX2D b_q q.1.1.1,
      ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1)
    have hwq_rH : w_q ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have h1 := swP1MidJ_02D_norm_prod (r_unell • tgReflX2D b_q q.1.1.1)
        (ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1)
      have hn1 : ‖r_unell • tgReflX2D b_q q.1.1.1‖ = r_unell := by
        rw [norm_smul, Real.norm_of_nonneg hrunell0.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      have hn2 : ‖ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1‖ ≤ ρ_w := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
        exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      have hlt_rinj : ‖w_q‖ < r_inj := by linarith [h1, hn1, hn2, hrunell_rinj, hρ_dref, hdref_rinj]
      exact hlt_rinj.trans_le hrinj_le
    have hsh_eq : sh (H_loc α w_q) = G α w_q := by
      dsimp only [sh, z₀]; rw [hHloc_sub α w_q, ← hGα0]; abel
    rw [hsh_eq, hG_lift α hα_H w_q hwq_rH]
    dsimp only [swP1MidJ_02D_Fmod, Function.comp_apply]
    exact (T_ref.torusMap_eq _).symm
  have hDisj_PD : Disjoint (A_poleM.F '' cdx25B_openAnnulus) (A_don.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ hy₂
    rcases hAd_ann hy₂ with ⟨w₂, ⟨hw2_lo, hw2_hi, hw2_2⟩, hEq₂⟩
    rcases hAe_open z₁ hz₁ with ⟨hv, hu⟩ | ⟨_, w₁, hw1_inj, hw1_1, hw1_2, hEq₁⟩
    · have hy₁_ball : A_poleM.F z₁ ∈ W.extMap '' Metric.ball p_W δ_far :=
        ⟨sh (A_euc.F z₁), hLow_ball (A_euc.F z₁) hv hu, rfl⟩
      have hy₂_Zfar : A_poleM.F z₁ ∈ Z_far := by
        rw [← hEq₂]; exact hHdon_mem_Zfar w₂ (by linarith [hrunell0]) hw2_hi hw2_2
      exact Set.disjoint_left.mp hδfar_disj hy₁_ball hy₂_Zfar
    · have hlift := (hHloc_lift_don w₁ hw1_inj hw1_1.le hw1_2.le).2
      have hEq_don : H_don (euc2ProdToEuc4 ((euc4ToEuc2Prod w₁).1,
          swP1MidJ_normReparam w_don (euc4ToEuc2Prod w₁).2)) = H_don w₂ := by
        rw [← hlift, ← hEq₁]; exact hEq₂.symm
      have hψ1_lt : ‖swP1MidJ_normReparam w_don (euc4ToEuc2Prod w₁).2‖ < d_thin := hψ_lt_thin _ hw1_2.le
      have hEq_arg := hHdon_inj
        (by rw [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith [hw1_1, hrunell_8], hψ1_lt.le.trans hd1⟩)
        ⟨hw2_hi, hw2_2⟩ hEq_don
      have hfst := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq_arg
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hfst
      rw [hfst] at hw1_1; linarith
  let U_join : Set Euc4 := {w : Euc4 | r_unell / 2 < ‖(euc4ToEuc2Prod w).1‖ ∧
    ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin}
  let V_join : Set M := H_don '' U_join
  have hUjoin_open : IsOpen U_join :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUjoin_U₁ : U_join ⊆ U₁ := fun w hw => (hHdon_mem w hw.2.1.le (hw.2.2.le.trans hd1)).1
  have hVjoin_open : IsOpen V_join :=
    swP1MidJ_02D_isOpen_image_of_bij hUjoin_open hUjoin_U₁ hHdon_cd hHdon_bij
  have hVjoin_sub_Zfar : V_join ⊆ Z_far := by
    rintro _ ⟨w, hw, rfl⟩
    exact hHdon_mem_Zfar w hw.1.le hw.2.1.le (hw.2.2.le.trans hd1)
  have hRoom : ∀ q : attachingRegion, A_don.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    rw [hAd_in q]
    set q₁ := r_unell • tgReflX2D b_q q.1.1.1
    set v₁ := ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1
    have hnq : ‖q₁‖ = r_unell := by
      rw [norm_smul, Real.norm_of_nonneg hrunell0.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hnv : ‖v₁‖ ≤ ρ_w := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
    have hunit := swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref (q := q₁) (u := v₁)
      (by linarith [hnq, hrunell_8]) (by linarith [hnv, hρ_dref, hdref_4w, hw0])
    refine ⟨euc2ProdToEuc4 (q₁, swP1MidJ_normReparam w_don v₁), ?_, hunit⟩
    rw [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨by linarith [hnq, hrunell0], by linarith [hnq, hrunell_8], hψ_lt_thin v₁ (hnv.trans hρ_dref.le)⟩
  obtain ⟨A_out, hAo_in, hAo_out, hAo_ann, hAo_open⟩ :=
    cdx25B2_join_annuli A_poleM A_don hVjoin_open hSeam hDisj_PD hRoom
  refine ⟨A_out, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hAo_in q]
    change W.extMap (sh (A_euc.F (handleToEuc4 q.1))) = _
    rw [hAe_in q, hsh_mk]
  · intro q
    rw [hAo_out q, hAd_out q]
  · intro y hy
    rcases hAo_ann hy with (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩) | hy_don
    · rcases (hAe_ann z hz).2 with ⟨hv, hu⟩ | ⟨_, w, hw_inj, hw1, hw2, hEq⟩
      · left
        refine ⟨(euc4ToEuc2Prod (A_euc.F z)).1, (euc4ToEuc2Prod (A_euc.F z)).2, ?_, (hAe_ann z hz).1, hv, hu, ?_⟩
        · rw [← hsh_mk, euc2ProdToEuc4_euc4ToEuc2Prod]; exact hLow_ball (A_euc.F z) hv hu
        · rw [← hsh_mk, euc2ProdToEuc4_euc4ToEuc2Prod]; rfl
      · right; left
        have hlift := (hHloc_lift_don w hw_inj hw1 hw2).2
        refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, swP1MidJ_normReparam w_don (euc4ToEuc2Prod w).2), ?_, ?_⟩
        · rw [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact ⟨by linarith [hw1, hrunell_8], hψ_lt_thin _ hw2⟩
        · change H_don _ = W.extMap (sh (A_euc.F z)); rw [hEq]; exact hlift.symm
    · right; left
      exact ⟨w, ⟨hw.2.1, hw.2.2⟩, rfl⟩
    · right; right
      rcases hAd_ann hy_don with ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩
      exact ⟨w, ⟨by linarith [hrunell0], hw2, hw3⟩, rfl⟩
  · intro z hz_ball hz_lt hy_ann
    rcases hAo_ann hy_ann with (⟨ζ, hζ, hEq⟩ | hy_V) | hy_don
    · have hsh_mem : sh (A_euc.F ζ) ∈ Metric.ball p_W δ_W := (hAe_sub_Vsh ⟨ζ, hζ, rfl⟩).2
      have hEq_arg : sh (A_euc.F ζ) = z := hW_inj hsh_mem (Metric.ball_subset_ball hδfar_le hz_ball) hEq
      have hsnd_eq : (euc4ToEuc2Prod (A_euc.F ζ)).2 = (euc4ToEuc2Prod z).2 := by
        rw [← hsh_snd (A_euc.F ζ), hEq_arg]
      have hge := (hAe_ann ζ hζ).1
      rw [hsnd_eq] at hge; linarith
    · exact Set.disjoint_left.mp hδfar_disj ⟨z, hz_ball, rfl⟩ (hVjoin_sub_Zfar hy_V)
    · rcases hAd_ann hy_don with ⟨w, ⟨hw1, hw2, hw3⟩, hEq⟩
      exact Set.disjoint_left.mp hδfar_disj ⟨z, hz_ball, rfl⟩
        (hEq ▸ hHdon_mem_Zfar w (by linarith [hrunell0]) hw2 hw3)
  · rw [Set.disjoint_left]; intro y hy_open hy_D
    rcases hAo_open hy_open with (⟨ζ, hζ, rfl⟩ | ⟨w, hw, rfl⟩) | hy_don
    · rcases (hAe_ann ζ hζ).2 with ⟨hv, hu⟩ | ⟨_, w, hw_inj, hw1, hw2, hEq⟩
      · exact Set.disjoint_left.mp hδfar_disj
          ⟨sh (A_euc.F ζ), hLow_ball (A_euc.F ζ) hv hu, rfl⟩ (hFdon_sub_Zfar hy_D)
      · have hlift := (hHloc_lift_don w hw_inj hw1 hw2).2
        have hmem : H_don (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
            swP1MidJ_normReparam w_don (euc4ToEuc2Prod w).2)) ∈ F_don '' modelPuncturedTorus4D := by
          rw [← hlift, ← hEq]; exact hy_D
        exact hHdon_notD _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hw1, hrunell_8])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (hψ_lt_thin _ hw2).le.trans hd1) hmem
    · exact hHdon_notD w hw.2.1 (hw.2.2.le.trans hd1) hy_D
    · exact Set.disjoint_left.mp hAd_disj_D hy_don hy_D

/-- **Main `#456`/`#457` Gap 1 Package (`swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package`)**. -/
theorem swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    ∃ (x_l : Qv.Q.S.κ → ClosedD2)
      (α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (b_q b_w_base : Qv.Q.S.κ → Bool)
      (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
      (∀ l,
        (Qv.Q.S.whitney l).core (x_l l) = Qv.Q.q l ∧
        0 < α_cut l ∧ α_cut l ≤ 1 / 200 ∧
        0 < r_pole l ∧ R_col l = (59 / 64 : ℝ) * r_pole l ∧
        0 < r_unell l ∧ r_unell l < 1 / 8 ∧
        0 < δ_far l ∧ δ_far l ≤ δ_W l ∧
        0 < c_z l ∧ 0 < L_φ l ∧ 0 < L_αv l ∧
        Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_W l)) ∧
        (∀ α ∈ Metric.ball (0 : ℝ) (α_cut l), ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut l α v‖ ≤ L_φ l * ‖v‖) ∧
        (∀ α₁ ∈ Metric.ball (0 : ℝ) (α_cut l), ∀ α₂ ∈ Metric.ball (0 : ℝ) (α_cut l),
          ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut l α₁ v - φ_cut l α₂ v‖ ≤ L_αv l * |α₁ - α₂| * ‖v‖) ∧
        (∀ α : ℝ, 0 < α → α < α_cut l → ∀ (hα16 : |α| ≤ 1 / 16) {w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32),
          ∀ (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
            (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
            ‖z_α.1 - (x_l l).1‖ < δ_far l / 4) ∧
        (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ < α_cut l → 0 < α₂ → α₂ < α_cut l →
          ∀ (hα1 : |α₁| ≤ 1 / 16) (hα2 : |α₂| ≤ 1 / 16) {w₁ w₂ : ℝ}
            (hw10 : 0 < w₁) (hw132 : w₁ ≤ 1 / 32) (hw20 : 0 < w₂) (hw232 : w₂ ≤ 1 / 32)
            (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₁ w₁ hα1 hw10 hw132)
            (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₂ w₂ hα2 hw20 hw232)
            (z₁ z₂ : ClosedD2),
            (Qv.Q.S.whitney l).core z₁ = T₁.torusMap (torusChordMap 0) →
            (Qv.Q.S.whitney l).core z₂ = T₂.torusMap (torusChordMap 0) →
            c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖)) ∧
      (∀ (l : Qv.Q.S.κ) {α w_don : ℝ}, 0 < α → α < α_cut l →
        ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
        (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32)
        (z_α : ClosedD2), (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
        ∀ (flipW b_pole : Bool) {R_in R_sync R_mid d_thin : ℝ},
        0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col l →
        (1 + L_φ l) * R_mid < δ_far l / 4 →
        0 < d_thin → d_thin ≤ 1 →
        let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
        let H_don := F_don ∘ torusChordMap
        ∃ ρ_max : ℝ, 0 < ρ_max ∧
          ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_out : Cdx25B2RegularAnnulus M,
              (∀ q : attachingRegion,
                A_out.F (handleToEuc4 q.1) =
                  (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
                    (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
              (∀ q : attachingRegion,
                A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1,
                    tgReflX2D (b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
              (∀ y ∈ A_out.F '' cdx25B_annulus,
                (∃ u v : Euc 2,
                  euc2ProdToEuc4 (z_α.1 + u, v) ∈ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_far l) ∧
                  R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
                  ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut l α v‖ ≤ 2 * ρ_w ∧
                  y = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1 + u, v))) ∨
                (y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∨
                 y ∈ H_don '' {w : Euc4 | r_unell l / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
                   ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})) ∧
              (∀ z ∈ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_far l),
                ‖(euc4ToEuc2Prod z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' cdx25B_annulus) ∧
              Disjoint (A_out.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D)) := by
  classical
  obtain ⟨hFmod_cd, hFmod_ball4, hFmod_center, hFmod00, hdFmod0, hFmod0_bij, hFmod0_norm⟩ :=
    swP1MidJ_02D_modelParTorus_joint
  have hPull (l : Qv.Q.S.κ) :=
    swP1MidJ_02D_whitney_pullback_with_cz Qv l swP1MidJ_02D_Fmod hFmod_cd hFmod_ball4 hFmod_center
      hFmod00 hdFmod0 hFmod0_bij hFmod0_norm
  choose x_l δ_W α_H r_H c_z G H_loc hxl_hit hδW0 hαH0 hαH16 hrH0 hrH8 hcz0
    hW_inj hW_bij hHloc_cd hHloc0 hHloc_sub hG_ball hHloc0_bij hTrans hG_lift hG0_of hcz_bd hNear using hPull
  have hEuc (l : Qv.Q.S.κ) :=
    swP1MidJ_02D2_param_full_euc_poleToUnell (hαH0 l) (hrH0 l) (hHloc_cd l) (hHloc0 l) (hHloc0_bij l) (hTrans l)
  choose α_cut0 r_pole R_col r_unell r_inj L_φ L_αv b_q b_w_base φ_cut _S_u
    hαcut0 hαcut_le hrpole0 hRcol_eq hrunell0 hrunell_lt hrinj0 hrinj_le hLφ0 hLαv0
    _hH_inj hLφ_bd hLαv_bd hEucBuild using hEuc
  -- Pure `Qv`-only extended angular reserve `Z_far` for `r_res l := r_unell l / 2`:
  obtain ⟨Z_far, hZfar_cl, hZfar_sub, hZfar_whitney, _, hZfar_cont⟩ :=
    swP1MidJ_exists_extAngularReserveUnion Qv hLift hFull (fun l => r_unell l / 2)
      (fun l => half_pos (hrunell0 l))
      (fun l => by have := (hrunell_lt l).trans_le (min_le_right _ _); linarith)
  have hδfar_ex (l : Qv.Q.S.κ) : ∃ δ_f : ℝ, 0 < δ_f ∧ δ_f ≤ δ_W l ∧ δ_f ≤ 1 ∧
      Disjoint ((Qv.Q.S.whitney l).extMap '' Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) δ_f) Z_far := by
    let W := Qv.Q.S.whitney l
    have hmiss : W.extMap (euc2ProdToEuc4 ((x_l l).1, 0)) ∉ Z_far := by
      have hEq : W.extMap (euc2ProdToEuc4 ((x_l l).1, 0)) = W.core (x_l l) :=
        W.extMap_eq (x_l l, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hEq]; exact Set.disjoint_left.mp (hZfar_whitney l) ⟨x_l l, rfl⟩
    have hopen : IsOpen (W.extMap ⁻¹' Z_farᶜ ∩ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_W l)) :=
      (hZfar_cl.isOpen_compl.preimage W.contMDiff_extMap.continuous).inter Metric.isOpen_ball
    obtain ⟨δ_f, hδf0, hδf⟩ := Metric.isOpen_iff.mp hopen _ ⟨hmiss, mem_ball_self (hδW0 l)⟩
    refine ⟨min (min δ_f (δ_W l)) 1, lt_min (lt_min hδf0 (hδW0 l)) one_pos,
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hZ
    exact (hδf (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).1 hZ
  choose δ_far hδfar0 hδfar_le hδfar_le1 hδfar_disj using hδfar_ex
  have hNear_far (l : Qv.Q.S.κ) := hNear l (δ_far l / 4) (div_pos (hδfar0 l) (by norm_num))
  choose α_near hαnear0 hαnear_le hαnear_spec using hNear_far
  let α_cut : Qv.Q.S.κ → ℝ := fun l => min (min (α_cut0 l) (α_near l)) (1 / 200)
  have hαcut_pos (l : Qv.Q.S.κ) : 0 < α_cut l := lt_min (lt_min (hαcut0 l) (hαnear0 l)) (by norm_num)
  have hαcut_le_0 (l : Qv.Q.S.κ) : α_cut l ≤ α_cut0 l := (min_le_left _ _).trans (min_le_left _ _)
  have hαcut_le_n (l : Qv.Q.S.κ) : α_cut l ≤ α_near l := (min_le_left _ _).trans (min_le_right _ _)
  have hαcut_le_200 (l : Qv.Q.S.κ) : α_cut l ≤ 1 / 200 := min_le_right _ _
  have hTdon_zero_eq : ∀ (l : Qv.Q.S.κ) {α w_don : ℝ} (hα16 : |α| ≤ 1 / 16) (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32)
      (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32),
      α ∈ Metric.ball (0 : ℝ) (1 / 16) →
      T_don.torusMap (torusChordMap 0) = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α 0) :=
    fun l {_ _} hα16 hw0 hw32 T_don hαm => by
      rw [T_don.torusMap_eq, swP1MidJ_02D_torusChordMap_zero, swarmParTorusMap_puncture_center false hα16 hw0 hw32,
        hFmod_center _ hαm]
  refine ⟨x_l, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_cut, ?_, ?_⟩
  · intro l
    refine ⟨hxl_hit l, hαcut_pos l, hαcut_le_200 l, hrpole0 l, hRcol_eq l, hrunell0 l,
      (hrunell_lt l).trans_le (min_le_right _ _), hδfar0 l, hδfar_le l, hcz0 l, hLφ0 l, hLαv0 l, hW_inj l,
      fun α hα => hLφ_bd l α (Metric.ball_subset_ball (hαcut_le_0 l) hα),
      fun α₁ hα₁ α₂ hα₂ => hLαv_bd l α₁ (Metric.ball_subset_ball (hαcut_le_0 l) hα₁) α₂ (Metric.ball_subset_ball (hαcut_le_0 l) hα₂),
      ?_, ?_⟩
    · intro α hα0 hαlt hα16 w_don hw0 hw32 T_don z_α hhit
      have hαm : α ∈ Metric.ball (0 : ℝ) (1 / 16) := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; linarith [hαcut_le_200 l]
      have hαn : α ∈ Metric.ball (0 : ℝ) (α_near l) := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hαlt.trans_le (hαcut_le_n l)
      exact hαnear_spec l α hαn z_α (hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hαm))
    · intro α₁ α₂ hα10 hα1lt hα20 hα2lt hα1 hα2 w₁ w₂ hw10 hw132 hw20 hw232 T₁ T₂ z₁ z₂ hhit₁ hhit₂
      have hα1m : α₁ ∈ Metric.ball (0 : ℝ) (1 / 16) := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα10]; linarith [hαcut_le_200 l]
      have hα2m : α₂ ∈ Metric.ball (0 : ℝ) (1 / 16) := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα20]; linarith [hαcut_le_200 l]
      have hα1n : α₁ ∈ Metric.ball (0 : ℝ) (α_near l) := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα10]; exact hα1lt.trans_le (hαcut_le_n l)
      have hα2n : α₂ ∈ Metric.ball (0 : ℝ) (α_near l) := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα20]; exact hα2lt.trans_le (hαcut_le_n l)
      have hz1_near := hαnear_spec l α₁ hα1n z₁ (hhit₁.trans (hTdon_zero_eq l hα1 hw10 hw132 T₁ hα1m))
      have hz2_near := hαnear_spec l α₂ hα2n z₂ (hhit₂.trans (hTdon_zero_eq l hα2 hw20 hw232 T₂ hα2m))
      exact hcz_bd l α₁ (Metric.ball_subset_ball (hαnear_le l) hα1n) α₂ (Metric.ball_subset_ball (hαnear_le l) hα2n)
        z₁ z₂ (by linarith [hδfar_le l, hδfar0 l]) (by linarith [hδfar_le l, hδfar0 l])
        (hhit₁.trans (hTdon_zero_eq l hα1 hw10 hw132 T₁ hα1m))
        (hhit₂.trans (hTdon_zero_eq l hα2 hw20 hw232 T₂ hα2m))
  · intro l α w_don hα0 hα_lt hw0 hw_le hα16 hw32 T_don z_α hhit flipW b_pole R_in R_sync R_mid d_thin
      hRin0 hRis hRsm hRmc hRmid_far hd0 hd1
    have hα_c0 : α ∈ Metric.ball (0 : ℝ) (α_cut0 l) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_0 l)
    have hα_n : α ∈ Metric.ball (0 : ℝ) (α_near l) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; exact hα_lt.trans_le (hαcut_le_n l)
    have hα_H : α ∈ Metric.ball (0 : ℝ) (α_H l) := Metric.ball_subset_ball (hαcut_le l) hα_c0
    have hα_16 : α ∈ Metric.ball (0 : ℝ) (1 / 16) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]; linarith [hαcut_le_200 l]
    have hα_200 : α ≤ 1 / 200 := hα_lt.le.trans (hαcut_le_200 l)
    have hz_near : ‖z_α.1 - (x_l l).1‖ < δ_far l / 4 :=
      hαnear_spec l α hα_n z_α (hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hα_16))
    have hGα0 : G l α 0 = euc2ProdToEuc4 (z_α.1, 0) :=
      hG0_of l α hα_H z_α (by linarith [hδfar_le l, hδfar0 l]) (hhit.trans (hTdon_zero_eq l hα16 hw0 hw32 T_don hα_16))
    exact swP1MidJ_02D_build_single_Aout Qv hLift l (hδW0 l) (hδfar0 l) (hδfar_le l) (hδfar_le1 l)
      (hrunell0 l) (hrunell_lt l) (hrinj0 l) (hrinj_le l) (hLφ0 l) (hW_inj l) (hW_bij l)
      (hHloc_sub l) (hG_ball l) (hG_lift l) (hLφ_bd l) hZfar_sub (fun h1 h2 h3 h4 h5 h6 T => hZfar_cont l false h1 h2 h3 h4 h5 h6 T)
      (hδfar_disj l) (hEucBuild l) hα0 hα_200 hα_c0 hα_H hw0 hw_le hα16 hw32 T_don z_α hz_near hGα0
      flipW b_pole hRin0 hRis hRsm hRmc hRmid_far hd0 hd1

/-- **Ready-Made Pure `Qv`-Only `(r_res, ρ_user, cut_extra)` Package for `Sub24_08F2` / `SwFinal_00` (`swP1MidJ_02D_pureQv_params_for_04A`)**:
Packages `swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package` with explicit `r_res l := r_unell l / 2`,
`ρ_user l := (1 / 2) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l)))`,
and `cut_extra l := α_cut l`, so every Stage-1 radius `(S1.ρ l).1 ≤ ρ_user l` automatically clears
`R_col l`, `c_z l / (4 * L_αv l)` (pairwise lower-shear disjointness across donors!), and
`δ_far l / (8 * (1 + L_φ l))` (staying strictly inside `ball (x_l.1, 0) (δ_far l)`!). -/
theorem swP1MidJ_02D_pureQv_params_for_04A
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    ∃ (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ)
      (x_l : Qv.Q.S.κ → ClosedD2)
      (r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
      (b_q b_w_base : Qv.Q.S.κ → Bool)
      (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
      (∀ l, 0 < r_res l ∧ r_res l ≤ 1 / 4 ∧ r_res l = r_unell l / 2) ∧
      (∀ l, 0 < ρ_user l ∧
        (3 / 2 : ℝ) * ρ_user l < R_col l ∧
        (3 / 2 : ℝ) * ρ_user l * L_αv l < c_z l / 4 ∧
        (1 + L_φ l) * ((3 / 2 : ℝ) * ρ_user l) < δ_far l / 4) ∧
      (∀ l, 0 < cut_extra l ∧ cut_extra l ≤ 1 / 200) ∧
      (∀ l,
        (Qv.Q.S.whitney l).core (x_l l) = Qv.Q.q l ∧
        0 < r_pole l ∧ R_col l = (59 / 64 : ℝ) * r_pole l ∧
        0 < r_unell l ∧ r_unell l < 1 / 8 ∧
        0 < δ_far l ∧ δ_far l ≤ δ_W l ∧
        0 < c_z l ∧ 0 < L_φ l ∧ 0 < L_αv l ∧
        Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_W l)) ∧
        (∀ α ∈ Metric.ball (0 : ℝ) (cut_extra l), ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut l α v‖ ≤ L_φ l * ‖v‖) ∧
        (∀ α₁ ∈ Metric.ball (0 : ℝ) (cut_extra l), ∀ α₂ ∈ Metric.ball (0 : ℝ) (cut_extra l),
          ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut l α₁ v - φ_cut l α₂ v‖ ≤ L_αv l * |α₁ - α₂| * ‖v‖) ∧
        (∀ α : ℝ, 0 < α → α < cut_extra l → ∀ (hα16 : |α| ≤ 1 / 16) {w_don : ℝ} (hw0 : 0 < w_don) (hw32 : w_don ≤ 1 / 32),
          ∀ (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32) (z_α : ClosedD2),
            (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
            ‖z_α.1 - (x_l l).1‖ < δ_far l / 4) ∧
        (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ < cut_extra l → 0 < α₂ → α₂ < cut_extra l →
          ∀ (hα1 : |α₁| ≤ 1 / 16) (hα2 : |α₂| ≤ 1 / 16) {w₁ w₂ : ℝ}
            (hw10 : 0 < w₁) (hw132 : w₁ ≤ 1 / 32) (hw20 : 0 < w₂) (hw232 : w₂ ≤ 1 / 32)
            (T₁ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₁ w₁ hα1 hw10 hw132)
            (T₂ : SwarmV5.SwarmLiftedParallelTorus Qv l false α₂ w₂ hα2 hw20 hw232)
            (z₁ z₂ : ClosedD2),
            (Qv.Q.S.whitney l).core z₁ = T₁.torusMap (torusChordMap 0) →
            (Qv.Q.S.whitney l).core z₂ = T₂.torusMap (torusChordMap 0) →
            c_z l * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖)) ∧
      (∀ (l : Qv.Q.S.κ) {α w_don : ℝ}, 0 < α → α < cut_extra l →
        ∀ (hw0 : 0 < w_don), w_don ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
        (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32)
        (z_α : ClosedD2), (Qv.Q.S.whitney l).core z_α = T_don.torusMap (torusChordMap 0) →
        ∀ (flipW b_pole : Bool) {R_in R_sync R_mid d_thin : ℝ},
        0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col l →
        (1 + L_φ l) * R_mid < δ_far l / 4 →
        0 < d_thin → d_thin ≤ 1 →
        let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
        let H_don := F_don ∘ torusChordMap
        ∃ ρ_max : ℝ, 0 < ρ_max ∧
          ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_out : Cdx25B2RegularAnnulus M,
              (∀ q : attachingRegion,
                A_out.F (handleToEuc4 q.1) =
                  (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
                    (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
              (∀ q : attachingRegion,
                A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1,
                    tgReflX2D (b_w_base l == (flipW == b_pole)) q.1.2.1))) ∧
              (∀ y ∈ A_out.F '' cdx25B_annulus,
                (∃ u v : Euc 2,
                  euc2ProdToEuc4 (z_α.1 + u, v) ∈ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_far l) ∧
                  R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
                  ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ_cut l α v‖ ≤ 2 * ρ_w ∧
                  y = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1 + u, v))) ∨
                (y ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∨
                 y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
                   ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})) ∧
              (∀ z ∈ Metric.ball (euc2ProdToEuc4 ((x_l l).1, 0)) (δ_far l),
                ‖(euc4ToEuc2Prod z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' cdx25B_annulus) ∧
              Disjoint (A_out.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D)) := by
  obtain ⟨x_l, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_cut, hProp, hBuild⟩ :=
    swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package Qv hLift hFull
  let r_res : Qv.Q.S.κ → ℝ := fun l => r_unell l / 2
  let ρ_user : Qv.Q.S.κ → ℝ := fun l =>
    (1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l)))
  refine ⟨r_res, ρ_user, α_cut, x_l, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, b_q, b_w_base, φ_cut,
    ?_, ?_, ?_, ?_, hBuild⟩
  · intro l
    obtain ⟨_, _, _, _, _, hr0, hr8, _⟩ := hProp l
    exact ⟨half_pos hr0, by dsimp only [r_res]; linarith, rfl⟩
  · intro l
    obtain ⟨_, _, _, hrp0, hRc_eq, _, _, hδf0, _, hcz0, hLφ0, hLαv0, _⟩ := hProp l
    have hRc0 : 0 < R_col l := by rw [hRc_eq]; positivity
    have hρ0 : 0 < ρ_user l := by dsimp only [ρ_user]; positivity
    have h1 : ρ_user l ≤ (1 / 2 : ℝ) * R_col l := by
      dsimp only [ρ_user]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have h2 : ρ_user l ≤ (1 / 2 : ℝ) * (c_z l / (4 * L_αv l)) := by
      dsimp only [ρ_user]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have h3 : ρ_user l ≤ (1 / 2 : ℝ) * (δ_far l / (8 * (1 + L_φ l))) := by
      dsimp only [ρ_user]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    refine ⟨hρ0, by linarith, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right h2 hLαv0.le
      have hsimp : (1 / 2 : ℝ) * (c_z l / (4 * L_αv l)) * L_αv l = c_z l / 8 := by
        field_simp [hLαv0.ne']; ring
      rw [hsimp] at hmul; linarith
    · have hmul := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + L_φ l)
      have hsimp : (1 + L_φ l) * ((1 / 2 : ℝ) * (δ_far l / (8 * (1 + L_φ l)))) = δ_far l / 16 := by
        field_simp [(by linarith : (0 : ℝ) < 1 + L_φ l).ne']; ring
      rw [hsimp] at hmul; linarith
  · intro l
    obtain ⟨_, hα0, hα200, _⟩ := hProp l
    exact ⟨hα0, hα200⟩
  · intro l
    obtain ⟨h1, _, _, h2⟩ := hProp l
    exact ⟨h1, h2⟩

end SwP1MidJ02DHelpers

#print axioms swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package
#print axioms swP1MidJ_02D_pureQv_params_for_04A

end Poincare4DModern.Core