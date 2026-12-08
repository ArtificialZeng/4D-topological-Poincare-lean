/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01A_UnitWidthNormalReparam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01B_RhoCapAndExtAngularSupply4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02B_ParamShearAndPoleCollar4D

/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_02C`: Unconditional `Qv`-Only Pole Threshold & Enriched Supply
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02C_UniformPoleThresholdForAlpha4D`)

Closes the **Link B transverse donor-pole scale & threshold bottleneck** unconditionally:
1. **`swP1MidJ_uniform_unitWidth_pole_collar_over_small_alpha`**:
   Applies compiled `SwP1MidJ_02B` to the jointly `C^∞` 1-parameter fixed-width (`1/32`) donor
   family `F_mod(α, z) = swarmParTorusMap false α (1/32) (torusNormalScale (1/2) (torusChordMap z))`
   pulled back into raw centered `(Qv.Q.S.whitney l).extMap` coordinates near `(x_l, 0)` (with
   `α = 0` Clifford transversality directly from `Qv.Q.body_transverse l`), yielding **pure
   `Qv`-only** `(α_cut, r_pole, M_pole, C_bd, b_q, b_w)` working uniformly for ALL `α ∈ (0, α_cut]`
   (and ANY thin donor width `w_don ∈ (0, 1/32]` via compiled `SwP1MidJ_01A`), together with both
   the uniform pure-shear pole collar `A_col` and the unsheared-to-sheared meridian ramp `A_ramp`!
2. **`swP1MidJ_unconditional_poleThreshold_enriched_supply`**:
   Plugs `r_res l := (1/2) * ((63/64) * r_pole l)` and `ρ_user l := (1/2) * ((58/64) * r_pole l * exp(-M_pole l))`
   directly into compiled `SwP1MidJ_01B.swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond`,
   unconditionally delivering `(oc, probe, ε, S1, sep, Z_res)` with `SwM1DonorSepExtra sep`,
   `Sub24ProtStage1HalfwayNeck`, extended angular reserve `Z_res`, AND strict pole threshold:
   **`∀ l, (9 / 8 : ℝ) * (S1.ρ l).1 < (58 / 64 : ℝ) * (r_pole l * Real.exp (-M_pole l))`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section JointModelAndPoleThreshold

private lemma swP1MidJ_contDiff_normalStripMap_joint (ρ : ℝ) :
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

private lemma swP1MidJ_contDiff_torusThickMap_joint :
    ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
  unfold torusThickMap
  have hc0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => 1 + (1 / 4 : ℝ) * p.2 0) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd))
  have hc1 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => 1 + (1 / 4 : ℝ) * p.2 1) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hc0.smul (contDiff_fst.comp contDiff_fst)).prodMk (hc1.smul (contDiff_snd.comp contDiff_fst)))

private lemma swP1MidJ_norm_split_02C (x : Euc4) :
    ‖euc4FstCLM x‖ ≤ ‖x‖ ∧ ‖euc4SndCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  exact ⟨by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4FstCLM x), sq_nonneg ‖euc4SndCLM x‖],
    by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4SndCLM x), sq_nonneg ‖euc4FstCLM x‖]⟩

private lemma swP1MidJ_ball_prod_mem_nhds_02C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma swP1MidJ_torusChordMap_zero :
    torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
  unfold torusChordMap
  have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) :=
    Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
      (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
  rw [h0]; simp [chordS1, torusBaseE0]

private def swP1MidJ_Fmod (α : ℝ) (z : Euc4) : Euc4 :=
  swarmParTorusMap false α (1 / 32) (torusNormalScale (1 / 2) (torusChordMap z))

private lemma swP1MidJ_chordS1_eq_rot_02C {s : ℝ} (hs : |s| < 1 / 8) :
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

private lemma swP1MidJ_modelParTorus_joint :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => swP1MidJ_Fmod p.1 p.2)
      (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)) ∧
    (∀ α ∈ Metric.ball (0 : ℝ) (1 / 16), ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      swP1MidJ_Fmod α z ∈ Metric.ball (0 : Euc4) 4) ∧
    swP1MidJ_Fmod 0 0 = DiffTop.cliffordParam 1 (0, 0) ∧
    DifferentiableAt ℝ (swP1MidJ_Fmod 0) 0 ∧
    Function.Bijective (fderiv ℝ (swP1MidJ_Fmod 0) 0) ∧
    (∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (swP1MidJ_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (swP1MidJ_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1) := by
  let U := Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)
  let G_strip : ℝ × Euc4 → Euc4 := fun p =>
    torusThickMap
      (swarmPuncDiskDiffeo2D.toEquiv (chordS1 ((euc4ToEuc2Prod p.2).1 0)))
      (swarmPuncDiskDiffeo2D.toEquiv (chordS1 ((euc4ToEuc2Prod p.2).1 1)))
      (normalStripMap p.1 (1 / 32) ((1 / 2 : ℝ) • (euc4ToEuc2Prod p.2).2))
  have hstrip_eq : ∀ p ∈ U,
      swarmParStrip4D false p.1 (1 / 32) (torusNormalScale (1 / 2) (torusChordMap p.2)) = G_strip p := fun p hp => by
    have hz : ‖p.2‖ < 1 / 8 := mem_ball_zero_iff.mp hp.2
    have hq : ‖(euc4ToEuc2Prod p.2).1‖ < 1 / 8 := (swP1MidJ_norm_split_02C p.2).1.trans_lt hz
    have hw : ‖(euc4ToEuc2Prod p.2).2‖ < 1 / 8 := (swP1MidJ_norm_split_02C p.2).2.trans_lt hz
    have hq0 : |(euc4ToEuc2Prod p.2).1 0| < 1 / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (0 : Fin 2)).trans_lt hq
    have hq1 : |(euc4ToEuc2Prod p.2).1 1| < 1 / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (1 : Fin 2)).trans_lt hq
    obtain ⟨hr0, ht0⟩ := swP1MidJ_chordS1_eq_rot_02C hq0
    obtain ⟨hr1, ht1⟩ := swP1MidJ_chordS1_eq_rot_02C hq1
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
      (swP1MidJ_norm_split_02C p.2).1.trans_lt (mem_ball_zero_iff.mp hp.2)
    have hq0_at : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => chordS1 ((euc4ToEuc2Prod q.2).1 0)) p := by
      have ha : |(euc4ToEuc2Prod p.2).1 0| < 1 / 8 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (0 : Fin 2)).trans_lt hq
      have hmem : (euc4ToEuc2Prod p.2).1 0 ∈ Ioo (-2 : ℝ) 2 :=
        ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩
      have hch : ContDiffAt ℝ ∞ chordS1 ((euc4ToEuc2Prod p.2).1 0) :=
        contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds hmem)
      have hcoord : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => (euc4ToEuc2Prod q.2).1 0) p :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (euc4FstCLM.contDiff.comp contDiff_snd)).contDiffAt
      exact ContDiffAt.comp (g := chordS1) p hch hcoord
    have hq1_at : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => chordS1 ((euc4ToEuc2Prod q.2).1 1)) p := by
      have ha : |(euc4ToEuc2Prod p.2).1 1| < 1 / 8 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod p.2).1 (1 : Fin 2)).trans_lt hq
      have hmem : (euc4ToEuc2Prod p.2).1 1 ∈ Ioo (-2 : ℝ) 2 :=
        ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩
      have hch : ContDiffAt ℝ ∞ chordS1 ((euc4ToEuc2Prod p.2).1 1) :=
        contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds hmem)
      have hcoord : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => (euc4ToEuc2Prod q.2).1 1) p :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (euc4FstCLM.contDiff.comp contDiff_snd)).contDiffAt
      exact ContDiffAt.comp (g := chordS1) p hch hcoord
    have hv_cd : ContDiff ℝ ∞ (fun q : ℝ × Euc4 => normalStripMap q.1 (1 / 32) ((1 / 2 : ℝ) • (euc4ToEuc2Prod q.2).2)) :=
      (swP1MidJ_contDiff_normalStripMap_joint (1 / 32)).comp
        (contDiff_fst.prodMk ((euc4SndCLM.contDiff.comp contDiff_snd).const_smul (1 / 2 : ℝ)))
    exact swP1MidJ_contDiff_torusThickMap_joint.contDiffAt.comp p
      (((swarmPuncDiskDiffeo2D.contDiff_toFun.contDiffAt.comp p hq0_at).prodMk
        (swarmPuncDiskDiffeo2D.contDiff_toFun.contDiffAt.comp p hq1_at)).prodMk hv_cd.contDiffAt)
  have hfull_half : ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      torusNormalScale (1 / 2) (torusChordMap z) ∈ swarmFullThickTorus4D := fun z hz => by
    have hz' : ‖z‖ < 1 / 8 := mem_ball_zero_iff.mp hz
    have hq : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := ((swP1MidJ_norm_split_02C z).1.trans_lt hz').le.trans (by norm_num)
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := ((swP1MidJ_norm_split_02C z).2.trans_lt hz').le.trans (by norm_num)
    have hf : torusChordMap z ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D hq hw
    rcases hf with ⟨θ, φ, v, hθ, hφ, hv, hEq⟩
    rw [hEq, torusNormalScale_torusThickMap hθ hφ hv]
    exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith, rfl⟩
  have hstrip_dom : ∀ p ∈ U, G_strip p ∈ a4TorusAnnulusDom := fun p hp => by
    rw [← hstrip_eq p hp]
    have hα : |p.1| ≤ 1 / 16 := (Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp hp.1).le
    have hfh := hfull_half p.2 hp.2
    have hdom := swarmFullThickTorus4D_subset_openDom hfh
    exact swarmParStrip4D_mem_a4Dom false hα (by norm_num) le_rfl hdom.1
      (by linarith [hdom.2.1]) (by linarith [hdom.2.2])
  have hFmod_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => swP1MidJ_Fmod p.1 p.2) U := by
    have hPA_cd : ContDiffOn ℝ ∞ (swarmPsiShift ∘ a4CliffordTwist) a4TorusAnnulusDom :=
      swarmPsiShift_smooth.comp a4CliffordTwist_smooth fun _ hz => a4CliffordTwist_mem_dom hz
    have hcomp : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => swarmPsiShift (a4CliffordTwist (G_strip p))) U := fun p hp =>
      ((hPA_cd.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds (hstrip_dom p hp))).comp p (hGstrip_at p hp)).contDiffWithinAt
    exact hcomp.congr fun p hp => by
      change swarmParTorusMap false p.1 (1 / 32) (torusNormalScale (1 / 2) (torusChordMap p.2)) = _
      unfold swarmParTorusMap; rw [hstrip_eq p hp]
  have hFmod_ball4 : ∀ α ∈ Metric.ball (0 : ℝ) (1 / 16), ∀ z ∈ Metric.ball (0 : Euc4) (1 / 8),
      swP1MidJ_Fmod α z ∈ Metric.ball (0 : Euc4) 4 := fun α hα z hz =>
    swarmParTorusMap_mem_ball4 false (Real.norm_eq_abs _ ▸ mem_ball_zero_iff.mp hα).le
      (by norm_num) le_rfl (hfull_half z hz)
  have hFmod00 : swP1MidJ_Fmod 0 0 = DiffTop.cliffordParam 1 (0, 0) := by
    unfold swP1MidJ_Fmod
    rw [swP1MidJ_torusChordMap_zero, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero,
      swarmParTorusMap_puncture_center false (by norm_num) (by norm_num) le_rfl]
    ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
  have hFmod0_diff_bij : DifferentiableAt ℝ (swP1MidJ_Fmod 0) 0 ∧
      Function.Bijective (fderiv ℝ (swP1MidJ_Fmod 0) 0) := by
    have h0_ch : (0 : Euc4) ∈ chordDomA3 := ⟨by simp, by simp⟩
    have h0_th : torusChordMap 0 ∈ torusThickOpenDom := by
      rw [swP1MidJ_torusChordMap_zero]
      exact (swarmFullThickTorus4D_subset_openDom ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩).1
    have h0_par : torusNormalScale (1 / 2) (torusChordMap 0) ∈ swarmParTorusOpenDom := by
      rw [swP1MidJ_torusChordMap_zero, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero]
      exact torusThickMap_mem_swarmParTorusOpenDom norm_torusBaseE0 norm_torusBaseE0 (by simp)
    have hd1 : DifferentiableAt ℝ torusChordMap 0 :=
      (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds h0_ch)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (torusNormalScale (1 / 2)) (torusChordMap 0) :=
      ((contDiffOn_torusNormalScale (1 / 2)).contDiffAt (isOpen_torusThickOpenDom.mem_nhds h0_th)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (swarmParTorusMap false 0 (1 / 32)) (torusNormalScale (1 / 2) (torusChordMap 0)) :=
      ((contDiffOn_swarmParTorusMap false (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (by norm_num) le_rfl).contDiffAt
        (isOpen_swarmParTorusOpenDom.mem_nhds h0_par)).differentiableAt (by simp)
    have hfun : swP1MidJ_Fmod 0 =
        swarmParTorusMap false 0 (1 / 32) ∘ (torusNormalScale (1 / 2) ∘ torusChordMap) :=
      funext fun _ => by dsimp only [swP1MidJ_Fmod, Function.comp_apply]
    have hfd_at : HasFDerivAt (swP1MidJ_Fmod 0)
        ((fderiv ℝ (swarmParTorusMap false 0 (1 / 32)) (torusNormalScale (1 / 2) (torusChordMap 0))).comp
          ((fderiv ℝ (torusNormalScale (1 / 2)) (torusChordMap 0)).comp (fderiv ℝ torusChordMap 0))) 0 := by
      rw [hfun]
      exact hd3.hasFDerivAt.comp (0 : Euc4) (hd2.hasFDerivAt.comp (0 : Euc4) hd1.hasFDerivAt)
    refine ⟨hfd_at.differentiableAt, ?_⟩
    rw [hfd_at.fderiv]
    exact (swarmParTorusMap_bijective_fderiv false (by norm_num) (by norm_num) le_rfl h0_par).comp
      ((torusNormalScale_bijective_fderiv (by norm_num) (by norm_num) h0_th).comp
        (chordMap_bijective_fderiv_A3 0 h0_ch))
  have hFmod0_norm : ∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (swP1MidJ_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (swP1MidJ_Fmod 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 := fun q hq => by
    have hz_mem : euc2ProdToEuc4 (q, 0) ∈ Metric.ball (0 : Euc4) (1 / 8) := by
      rw [mem_ball_zero_iff]
      have hsq : ‖euc2ProdToEuc4 (q, (0 : Euc 2))‖ = ‖q‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      rwa [hsq]
    have hq0 : |q 0| < 1 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q (0 : Fin 2)).trans_lt hq
    have hq1 : |q 1| < 1 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q (1 : Fin 2)).trans_lt hq
    have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0))‖ = 1 := by
      rw [norm_swarmPuncDiskDiffeo2D, norm_chordS1 (by linarith)]
    have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))‖ = 1 := by
      rw [norm_swarmPuncDiskDiffeo2D, norm_chordS1 (by linarith)]
    have hvn0 : normalStripMap 0 (1 / 32) ((1 / 2 : ℝ) • (0 : Euc 2)) = 0 := by
      rw [smul_zero]; unfold normalStripMap
      have hs0 : stripAngle 0 = 0 := by unfold stripAngle; simp
      ext i; fin_cases i <;> simp [hs0]
    have heq : swP1MidJ_Fmod 0 (euc2ProdToEuc4 (q, 0)) =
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
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; norm_num
      have hsnd' : euc4SndCLM (euc2ProdToEuc4 ((1 + (0 + 0) / 64 : ℝ) • (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))),
          (1 + (0 - 0) / 64 : ℝ) • (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))))) =
          -(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; norm_num
      simp only [PiLp.zero_apply, hfst', hsnd']
    rw [heq]
    have h1 : ‖swarmAngleShift2D (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0))))‖ = 1 := by
      rw [norm_swarmAngleShift2D, norm_neg, hθ']
    have h2 : ‖swarmAngleShift2D (-(swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1))))‖ = 1 := by
      rw [norm_swarmAngleShift2D, norm_neg, hφ']
    exact ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ^ 2 = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1]; norm_num,
      by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ^ 2 = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h2]; norm_num⟩
  exact ⟨hFmod_cd, hFmod_ball4, hFmod00, hFmod0_diff_bij.1, hFmod0_diff_bij.2, hFmod0_norm⟩

/-- Local smooth `Euc4` inverse smoothness helper (`ContDiffOn` on an open ball around `f x₀`). -/
private lemma swP1MidJ_local_inv_ball_euc4 {f : Euc4 → Euc4} {U : Set Euc4} {x₀ : Euc4}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hbij0 : Function.Bijective (fderiv ℝ f x₀)) :
    ∃ (loc : OpenPartialHomeomorph Euc4 Euc4) (δ : ℝ),
      0 < δ ∧ x₀ ∈ loc.source ∧ f x₀ ∈ loc.target ∧
      (∀ z ∈ loc.source, loc z = f z) ∧
      Metric.ball (f x₀) δ ⊆ loc.target ∧
      (∀ y ∈ Metric.ball (f x₀) δ, loc.symm y ∈ U) ∧
      ContDiffOn ℝ ∞ loc.symm (Metric.ball (f x₀) δ) := by
  let L0 : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x₀)
    (LinearMap.ker_eq_bot.mpr hbij0.1) (LinearMap.range_eq_top.mpr hbij0.2)
  have hsf0 : HasStrictFDerivAt f (L0 : Euc4 →L[ℝ] Euc4) x₀ :=
    (hf.contDiffAt (hU.mem_nhds hx₀)).hasStrictFDerivAt (by simp)
  let loc := hsf0.toOpenPartialHomeomorph f
  have hsrc : x₀ ∈ loc.source := hsf0.mem_toOpenPartialHomeomorph_source
  have htgt : f x₀ ∈ loc.target := loc.map_source hsrc
  have hsym0 : loc.symm (f x₀) = x₀ := loc.left_inv hsrc
  have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ f z).toLinearMap) U := by
    have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
        Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) :=
      Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => by
        have h1 : Continuous (fun T : Euc4 →L[ℝ] Euc4 => (T (EuclideanSpace.single j (1 : ℝ))) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous)
        refine h1.congr fun T => ?_
        simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply])
    exact (hmat.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hU (by simp))).congr fun z _ =>
      (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ f z).toLinearMap).symm
  have hdet0 : LinearMap.det (fderiv ℝ f x₀).toLinearMap ≠ 0 := by
    let eqv := LinearEquiv.ofBijective (fderiv ℝ f x₀).toLinearMap hbij0
    have hu : IsUnit (fderiv ℝ f x₀).toLinearMap :=
      ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap, LinearMap.ext eqv.apply_symm_apply, LinearMap.ext eqv.symm_apply_apply⟩, rfl⟩
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero
  let U_reg := U ∩ {z | LinearMap.det (fderiv ℝ f z).toLinearMap ≠ 0}
  have hUreg : IsOpen U_reg := hdet_cont.isOpen_inter_preimage hU isOpen_ne
  let V := loc.target ∩ loc.symm ⁻¹' (loc.source ∩ U_reg)
  have hV_open : IsOpen V := loc.continuousOn_invFun.isOpen_inter_preimage loc.open_target (loc.open_source.inter hUreg)
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hV_open (f x₀) ⟨htgt, by simp [hsym0, hsrc, U_reg, hx₀, hdet0]⟩
  refine ⟨loc, δ, hδ0, hsrc, htgt, fun _ _ => rfl, fun _ hy => (hball hy).1, fun _ hy => (hball hy).2.2.1, fun y hy => ?_⟩
  have hyV := hball hy; set z := loc.symm y
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hyV.2.2.2)
  have hbij_z : Function.Bijective (fderiv ℝ f z) := by
    have hinj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
      have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
      change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ f z).toLinearMap) a =
          ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ f z).toLinearMap) b at h1
      rw [show (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ f z).toLinearMap = 1 by rw [← hu]; exact Units.inv_mul u] at h1
      simpa using h1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Lz : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hbij_z.1) (LinearMap.range_eq_top.mpr hbij_z.2)
  have hsfz : HasStrictFDerivAt f (Lz : Euc4 →L[ℝ] Euc4) z :=
    (hf.contDiffAt (hU.mem_nhds hyV.2.2.1)).hasStrictFDerivAt (by simp)
  let locz := hsfz.toOpenPartialHomeomorph f
  have hfz : f z = y := loc.right_inv hyV.1
  have hcdz : ContDiffAt ℝ ∞ locz.symm y := by
    rw [← hfz]; exact (hf.contDiffAt (hU.mem_nhds hyV.2.2.1)).to_localInverse hsfz.hasFDerivAt (by simp)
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

/-- Pure Euclidean `α = 0` tangent comparison between any Clifford-normalized diffeomorphism `F0`
and `DiffTop.cliffordParam 1` (parameterized by opaque `F0` so the kernel never unfolds `swP1MidJ_Fmod`). -/
private lemma swP1MidJ_fmod0_tangent_eq_clifford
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
    have hd' : HasFDerivAt F0 (fderiv ℝ F0 0) (ι₁ 0) := by
      rw [map_zero]; exact hdF0.hasFDerivAt
    exact hd'.comp 0 ι₁.hasFDerivAt
  have h02_zero : ∀ v : Euc 2, ((fderiv ℝ F0 0) (ι₁ v)) 0 = 0 ∧ ((fderiv ℝ F0 0) (ι₁ v)) 2 = 0 := by
    intro v
    have hg0_at0 : g₀ 0 = DiffTop.cliffordParam 1 (0, 0) := by
      dsimp only [g₀]; rw [map_zero]; exact hF00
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
    have hu1 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v)
      ((((hcoord 0).mul (hcoord 0)).add ((hcoord 1).mul (hcoord 1))).unique hsq1)
    have hu2 := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v)
      ((((hcoord 2).mul (hcoord 2)).add ((hcoord 3).mul (hcoord 3))).unique hsq2)
    have h0v : g₀ 0 0 = 1 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    have h1v : g₀ 0 1 = 0 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    have h2v : g₀ 0 2 = 1 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    have h3v : g₀ 0 3 = 0 := by rw [hg0_at0]; simp [DiffTop.cliffordParam]
    simp [h0v, h1v, h2v, h3v] at hu1 hu2
    exact ⟨by linarith, by linarith⟩
  let p13 : Euc4 →L[ℝ] Euc 2 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun z => WithLp.toLp 2 ![z 1, z 3]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc4 →ₗ[ℝ] Euc 2)
  have hp13_surj : Function.Surjective (p13.comp ((fderiv ℝ F0 0).comp ι₁)) := by
    have hinj : Function.Injective (p13.comp ((fderiv ℝ F0 0).comp ι₁)) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h1 : ((fderiv ℝ F0 0) (ι₁ v)) 1 = 0 := congrArg (fun w : Euc 2 => w 0) hv
      have h3 : ((fderiv ℝ F0 0) (ι₁ v)) 3 = 0 := congrArg (fun w : Euc 2 => w 1) hv
      have h02 := h02_zero v
      have hzv : (fderiv ℝ F0 0) (ι₁ v) = 0 := by
        ext i; fin_cases i
        · exact h02.1
        · exact h1
        · exact h02.2
        · exact h3
      have hιv : ι₁ v = 0 := hF0_bij.1 (hzv.trans (map_zero _).symm)
      have hfst0 := congrArg euc4FstCLM hιv
      rw [map_zero] at hfst0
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
      match i with
      | 0 => 0
      | 1 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      | 2 => 0
      | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hpi : HasFDerivAt (fun u : Euc 2 => (clMap u).ofLp) Lpi 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · convert (Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : Euc 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
      · convert (Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : Euc 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
      · convert (Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : Euc 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
      · convert (Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : Euc 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt using 1
        · funext u; simp [clMap, DiffTop.cliffordParam]
        · apply ContinuousLinearMap.ext; intro u; simp
    convert e4.hasFDerivAt.comp (0 : Euc 2) hpi using 1
    · funext u; rfl
    · apply ContinuousLinearMap.ext; intro u; ext i; fin_cases i <;> simp [e4, Lpi]
  refine ⟨hcl_fd.differentiableAt, fun u => ?_⟩
  obtain ⟨v, hv⟩ := hp13_surj u
  refine ⟨v, ?_⟩
  have h02 := h02_zero v
  have h1 : ((fderiv ℝ F0 0) (ι₁ v)) 1 = u 0 := congrArg (fun t : Euc 2 => t 0) hv
  have h3 : ((fderiv ℝ F0 0) (ι₁ v)) 3 = u 1 := congrArg (fun t : Euc 2 => t 1) hv
  change (fderiv ℝ F0 0) (ι₁ v) = (fderiv ℝ clMap 0) u
  rw [hcl_fd.fderiv]
  ext i; fin_cases i
  · exact h02.1
  · exact h1
  · exact h02.2
  · exact h3

/-- Pulls back any opaque 1-parameter model family `F(α, z)` into Whitney chart coordinates
`(G, H_loc)` as existentially abstracted maps, with `α = 0` bijectivity and transversality verified. -/
private lemma swP1MidJ_whitney_pullback_germ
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
    (hF00 : F 0 0 = DiffTop.cliffordParam 1 (0, 0))
    (hdF0 : DifferentiableAt ℝ (F 0) 0)
    (hF0_bij : Function.Bijective (fderiv ℝ (F 0) 0))
    (hF0_norm : ∀ q : Euc 2, ‖q‖ < 1 / 8 →
      ‖euc4FstCLM (F 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1 ∧
      ‖euc4SndCLM (F 0 (euc2ProdToEuc4 (q, 0)))‖ ^ 2 = 1) :
    ∃ (x_l : ClosedD2) (δ_W α_H r_H : ℝ) (G H_loc : ℝ → Euc4 → Euc4),
      (Qv.Q.S.whitney l).core x_l = Qv.Q.q l ∧
      0 < δ_W ∧ 0 < α_H ∧ α_H ≤ 1 / 16 ∧ 0 < r_H ∧ r_H ≤ 1 / 8 ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
        (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, H_loc α 0 = 0) ∧
      (∀ α z, H_loc α z = G α z - G α 0) ∧
      Function.Bijective (fderiv ℝ (H_loc 0) 0) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
        (Qv.Q.S.whitney l).extMap (G α z) = (Qv.Q.cornerChart l).chart.scaledEmbed (F α z)) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z_α : ClosedD2, ‖z_α.1 - x_l.1‖ < δ_W →
        (Qv.Q.S.whitney l).core z_α = (Qv.Q.cornerChart l).chart.scaledEmbed (F α 0) →
        G α 0 = euc2ProdToEuc4 (z_α.1, 0)) := by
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
  have hpW_handle : p_W = handleToEuc4 (x_l, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
  have hWpW : W.extMap p_W = Qv.Q.q l := by
    rw [hpW_handle, W.extMap_eq]; exact hxl_hit
  let U_W : Set Euc4 := W.extMap ⁻¹' chM.source
  have hUW_open : IsOpen U_W := chM.open_source.preimage W.contMDiff_extMap.continuous
  have hpW_UW : p_W ∈ U_W := show W.extMap p_W ∈ chM.source from hWpW ▸ mem_chart_source Euc4 _
  have hW_cd : ContDiffOn ℝ ∞ (chM ∘ W.extMap) U_W := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
          (chM.open_source.mem_nhds hz)).comp z W.contMDiff_extMap.contMDiffAt)).contDiffWithinAt
  have hW_bij0 : Function.Bijective (fderiv ℝ (chM ∘ W.extMap) p_W) := by
    have h := Qv.Q.S.whitney_bij_fderiv l (x_l, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← hpW_handle, hWpW] at h; exact h
  obtain ⟨locW, δ_tgt, hδtgt0, hpW_src, hq_tgt, hlocW_eq, hball_tgt, hsym_UW, hlocW_cd⟩ :=
    swP1MidJ_local_inv_ball_euc4 hUW_open hpW_UW hW_cd hW_bij0
  obtain ⟨δ_W, hδW0, hball_pW_src⟩ := Metric.isOpen_iff.mp locW.open_source p_W hpW_src
  let U_sc : Set Euc4 :=
    Metric.ball (0 : Euc4) 4 ∩
      chC.scaledEmbed ⁻¹' (chM.source ∩ chM ⁻¹' Metric.ball ((chM ∘ W.extMap) p_W) δ_tgt)
  have hUsc_open : IsOpen U_sc := by
    have h1 : IsOpen (chM.source ∩ chM ⁻¹' Metric.ball ((chM ∘ W.extMap) p_W) δ_tgt) :=
      chM.continuousOn.isOpen_inter_preimage chM.open_source Metric.isOpen_ball
    exact oc.smooth_on.continuousOn.isOpen_inter_preimage Metric.isOpen_ball h1
  have hp0_Usc : F 0 0 ∈ U_sc := by
    refine ⟨hF_ball4 0 (mem_ball_self (by norm_num)) 0 (mem_ball_self (by norm_num)), ?_, ?_⟩
    · show chC.scaledEmbed (F 0 0) ∈ chM.source
      rw [hF00, ← hq_cl]; exact mem_chart_source Euc4 _
    · show chM (chC.scaledEmbed (F 0 0)) ∈ Metric.ball ((chM ∘ W.extMap) p_W) δ_tgt
      rw [hF00, ← hq_cl, Function.comp_apply, hWpW]; exact mem_ball_self hδtgt0
  let U_pull : Set (ℝ × Euc4) :=
    (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)) ∩
      (fun p : ℝ × Euc4 => F p.1 p.2) ⁻¹' U_sc
  have hUpull_open : IsOpen U_pull := by
    have hbase : IsOpen (Metric.ball (0 : ℝ) (1 / 16) ×ˢ Metric.ball (0 : Euc4) (1 / 8)) :=
      isOpen_iff_mem_nhds.mpr fun p hp => swP1MidJ_ball_prod_mem_nhds_02C hp.1 hp.2
    exact hF_cd.continuousOn.isOpen_inter_preimage hbase hUsc_open
  obtain ⟨δ_p, hδp0, hball_Upull⟩ := Metric.isOpen_iff.mp hUpull_open (0, 0)
    ⟨⟨mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩, hp0_Usc⟩
  let α_H : ℝ := min δ_p (1 / 16)
  let r_H : ℝ := min δ_p (1 / 8)
  have hαH0 : 0 < α_H := lt_min hδp0 (by norm_num)
  have hrH0 : 0 < r_H := lt_min hδp0 (by norm_num)
  have hprod_Upull : Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H ⊆ U_pull := fun p hp =>
    hball_Upull (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hp.1).trans_le (min_le_left _ _))
        ((mem_ball_zero_iff.mp hp.2).trans_le (min_le_left _ _)))
  have hsc_cd : ContDiffOn ℝ ∞ (chM ∘ chC.scaledEmbed) U_sc := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
          (chM.open_source.mem_nhds hz.2.1)).comp z
        (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hz.1)))).contDiffWithinAt
  let G : ℝ → Euc4 → Euc4 := fun α z => locW.symm (chM (chC.scaledEmbed (F α z)))
  have hG_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => G p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) := fun p hp => by
    have hpU := hprod_Upull hp
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => F q.1 q.2) p :=
      hF_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds_02C hpU.1.1 hpU.1.2)
    have h2 : ContDiffAt ℝ ∞ (chM ∘ chC.scaledEmbed) (F p.1 p.2) :=
      hsc_cd.contDiffAt (hUsc_open.mem_nhds hpU.2)
    have h3 : ContDiffAt ℝ ∞ locW.symm (chM (chC.scaledEmbed (F p.1 p.2))) :=
      hlocW_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hpU.2.2.2)
    exact (h3.comp p (h2.comp p h1)).contDiffWithinAt
  have hG_lift : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ z ∈ Metric.ball (0 : Euc4) r_H,
      W.extMap (G α z) = chC.scaledEmbed (F α z) := fun α hα z hz => by
    have hp : F α z ∈ U_sc :=
      (hprod_Upull (show (α, z) ∈ Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H from ⟨hα, hz⟩)).2
    have hinv : chM (W.extMap (G α z)) = chM (chC.scaledEmbed (F α z)) := by
      have h1 := locW.right_inv (hball_tgt hp.2.2)
      rwa [hlocW_eq _ (locW.map_target (hball_tgt hp.2.2))] at h1
    exact chM.injOn (hsym_UW _ hp.2.2) hp.2.1 hinv
  let H_loc : ℝ → Euc4 → Euc4 := fun α z => G α z - G α 0
  have hHloc_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) := by
    have hG0_joint : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => G p.1 0)
        (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) := fun p hp =>
      ((hG_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds_02C hp.1 (mem_ball_self hrH0))).comp p
        (contDiffAt_fst.prodMk (contDiffAt_const (c := (0 : Euc4))))).contDiffWithinAt
    exact hG_cd.sub hG0_joint
  have hG00 : G 0 0 = p_W := by
    dsimp only [G]; rw [hF00, ← hq_cl, ← hWpW]
    have h := locW.left_inv hpW_src
    rwa [hlocW_eq _ hpW_src] at h
  have hdG0 : DifferentiableAt ℝ (G 0) 0 := by
    have hG0_at : ContDiffAt ℝ ∞ (G 0) 0 :=
      (hG_cd.contDiffAt (swP1MidJ_ball_prod_mem_nhds_02C (mem_ball_self hαH0) (mem_ball_self hrH0))).comp (0 : Euc4)
        ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
    exact hG0_at.differentiableAt (by simp)
  have hHloc0_fd : fderiv ℝ (H_loc 0) 0 = fderiv ℝ (G 0) 0 :=
    (hdG0.hasFDerivAt.sub (hasFDerivAt_const (G 0 0) 0)).congr_fderiv (sub_zero _) |>.fderiv
  have hsc_bij0 : Function.Bijective (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)) := by
    have h := oc.comp_regular contDiffAt_id hp0_Usc.1 (by rw [fderiv_id]; exact Function.bijective_id)
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (chC.scaledEmbed (F 0 0)) ∘ chC.scaledEmbed) (F 0 0)) at h
    dsimp only [chM]; rw [hF00] at h ⊢; rw [← hq_cl] at h; exact h
  have hWG_fd : (fderiv ℝ (chM ∘ W.extMap) p_W).comp (fderiv ℝ (G 0) 0) =
      (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)).comp (fderiv ℝ (F 0) 0) := by
    have hdW : DifferentiableAt ℝ (chM ∘ W.extMap) (G 0 0) := by
      rw [hG00]; exact (hW_cd.contDiffAt (hUW_open.mem_nhds hpW_UW)).differentiableAt (by simp)
    have hdsc : DifferentiableAt ℝ (chM ∘ chC.scaledEmbed) (F 0 0) :=
      (hsc_cd.contDiffAt (hUsc_open.mem_nhds hp0_Usc)).differentiableAt (by simp)
    have h1 : HasFDerivAt ((chM ∘ W.extMap) ∘ G 0) ((fderiv ℝ (chM ∘ W.extMap) p_W).comp (fderiv ℝ (G 0) 0)) 0 := by
      have := hdW.hasFDerivAt.comp 0 hdG0.hasFDerivAt; rwa [hG00] at this
    have h2 : HasFDerivAt ((chM ∘ chC.scaledEmbed) ∘ F 0)
        ((fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)).comp (fderiv ℝ (F 0) 0)) 0 :=
      hdsc.hasFDerivAt.comp 0 hdF0.hasFDerivAt
    have hev : ((chM ∘ W.extMap) ∘ G 0) =ᶠ[𝓝 (0 : Euc4)] ((chM ∘ chC.scaledEmbed) ∘ F 0) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrH0) fun z hz =>
        congrArg chM (hG_lift 0 (mem_ball_self hαH0) z hz)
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
    obtain ⟨hcl_diff, htan⟩ := swP1MidJ_fmod0_tangent_eq_clifford hdF0 hF00 hF0_bij hF0_norm
    let clMap : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
    have htr := htr_cl (by
      change W.extMap (euc2ProdToEuc4 (x_l.1, 0)) = chC.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
      rw [← hq_cl]; exact hWpW)
    have hch_eq : chartAt Euc4 (discCoreMap4D W x_l.1) = chM := by
      have : discCoreMap4D W x_l.1 = Qv.Q.q l := hWpW
      rw [this]
    have hfd_wCore : fderiv ℝ (chM ∘ discCoreMap4D W) x_l.1 = (fderiv ℝ (chM ∘ W.extMap) p_W).comp ι₁ := by
      have hdW0 : DifferentiableAt ℝ (chM ∘ W.extMap) p_W :=
        (hW_cd.contDiffAt (hUW_open.mem_nhds hpW_UW)).differentiableAt (by simp)
      have haff : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, 0)) ι₁ x_l.1 :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x_l.1 ((hasFDerivAt_id x_l.1).prodMk (hasFDerivAt_const (0 : Euc 2) x_l.1))
      exact (hdW0.hasFDerivAt.comp x_l.1 haff).fderiv
    have hfd_cl : fderiv ℝ (chM ∘ fun u : Euc 2 => chC.scaledEmbed (clMap u)) 0 =
        (fderiv ℝ (chM ∘ chC.scaledEmbed) (F 0 0)).comp (fderiv ℝ clMap 0) := by
      have hdsc : DifferentiableAt ℝ (chM ∘ chC.scaledEmbed) (clMap 0) := by
        have hcl0 : clMap 0 = F 0 0 := hF00.symm
        rw [hcl0]; exact (hsc_cd.contDiffAt (hUsc_open.mem_nhds hp0_Usc)).differentiableAt (by simp)
      change fderiv ℝ ((chM ∘ chC.scaledEmbed) ∘ clMap) 0 = _
      rw [fderiv_comp (0 : Euc 2) hdsc hcl_diff, show clMap 0 = F 0 0 from hF00.symm]
    have hsurj : Function.Surjective (euc4SndCLM.comp ((fderiv ℝ (G 0) 0).comp ι₁)) := fun y => by
      have hmem : fderiv ℝ (chM ∘ W.extMap) p_W (euc2ProdToEuc4 (0, y)) ∈
          LinearMap.range (fderiv ℝ (chM ∘ discCoreMap4D W) x_l.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chM ∘ fun u : Euc 2 => chC.scaledEmbed (clMap u)) 0).toLinearMap := by
        have htr' := htr; dsimp only at htr'; rw [hch_eq] at htr'; rw [htr']; exact Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨_, ⟨w, rfl⟩, _, ⟨u, rfl⟩, hsum⟩
      obtain ⟨v, hF_eq_cl⟩ := htan u
      rw [hfd_wCore, hfd_cl] at hsum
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
      have heq4 := hW_bij0.1 hsum
      have h2 := congrArg euc4SndCLM heq4
      rw [map_add] at h2
      have hι0 : euc4SndCLM (ι₁ w) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hy0 : euc4SndCLM (euc2ProdToEuc4 (0, y)) = y := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, y))).2 = y; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hι0, zero_add, hy0] at h2
      exact ⟨v, h2⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  refine ⟨x_l, δ_W, α_H, r_H, G, H_loc, hxl_hit, hδW0, hαH0, min_le_right _ _, hrH0, min_le_right _ _,
    hHloc_cd, fun _ _ => sub_self _, fun _ _ => rfl, hHloc0_bij, hTrans, hG_lift, ?_⟩
  intro α _ z_α hzW hhit
  have hmem_src : euc2ProdToEuc4 (z_α.1, 0) ∈ locW.source := by
    apply hball_pW_src
    rw [mem_ball, dist_eq_norm]
    have hsub : euc2ProdToEuc4 (z_α.1, 0) - p_W = euc2ProdToEuc4 (z_α.1 - x_l.1, 0) := by
      change euc2ProdToEuc4CLM (z_α.1, 0) - euc2ProdToEuc4CLM (x_l.1, 0) = euc2ProdToEuc4CLM (z_α.1 - x_l.1, 0)
      rw [← map_sub]; simp
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (z_α.1 - x_l.1, (0 : Euc 2))‖ = ‖z_α.1 - x_l.1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs]
    rwa [hsq]
  have hEq_M : chC.scaledEmbed (F α 0) = W.extMap (euc2ProdToEuc4 (z_α.1, 0)) := by
    rw [← hhit]; exact (W.extMap_eq (z_α, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  dsimp only [G]; rw [hEq_M]
  have h := locW.left_inv hmem_src
  rwa [hlocW_eq _ hmem_src] at h

/-- **Uniform-in-`α` Pure `Qv`-Only Pole Collar & Unsheared Meridian Ramp
(`swP1MidJ_uniform_unitWidth_pole_collar_over_small_alpha`)**:
For each Whitney disk `l : Qv.Q.S.κ`, produces **pure `Qv`-only** `(α_cut, r_pole, M_pole, C_bd)`
and `(b_q, b_w : Bool)` + smooth pure-shear family `(φ_cut, S_u)` such that for EVERY `α ∈ (0, α_cut]`
and EVERY `z_α : ClosedD2` near `x_l` with `(Qv.Q.S.whitney l).core z_α = (T_ref α).torusMap (torusChordMap 0)`:
1. For every `0 < ρ_w ≤ ρ_max(α)`, emits `A_col : Cdx25B2RegularAnnulus Euc4` (in raw centered Whitney
   coords `(u - z_α.1, v_raw)`) matching `(S_u α)⁻¹ (ρ_w • ξ, ((59/64) * r_pole * exp(-M_pole)) • θ)` →
   `W_l.extMap⁻¹ (T_ref α (torusNormalScale (1/2) (torusChordMap (((63/64) * r_pole) • refl_q θ, ρ_w • refl_w ξ))))`
   with `(58/64) * r_pole * exp(-M_pole) < ‖(A_col.F z).2‖` everywhere!
2. For every `0 < R_in < (59/64) * r_pole * exp(-M_pole)`, emits the unsheared-to-sheared meridian ramp
   `A_ramp` from `(ρ_w • ξ, R_in • θ)` to `A_col`'s `s = 1` rim with `R_in ≤ ‖(A_ramp.F z).2‖` everywhere! -/
theorem swP1MidJ_uniform_unitWidth_pole_collar_over_small_alpha
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) :
    ∃ (x_l : ClosedD2) (α_cut r_pole M_pole C_bd δ_W : ℝ) (b_q b_w : Bool)
      (φ_cut : ℝ → Euc 2 → Euc 2) (S_u : ℝ → SmoothEucDiffeo 4),
      (Qv.Q.S.whitney l).core x_l = Qv.Q.q l ∧
      0 < α_cut ∧ α_cut ≤ 1 / 200 ∧ 0 < r_pole ∧ r_pole < 1 / 8 ∧ 0 < M_pole ∧ 0 < C_bd ∧ 0 < δ_W ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => φ_cut p.1 p.2) (Metric.ball (0 : ℝ) α_cut ×ˢ univ) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, φ_cut α 0 = 0) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ z : Euc4, euc4SndCLM ((S_u α).toEquiv z) = euc4SndCLM z) ∧
      ∀ (α : ℝ) (_hα0 : 0 < α) (_hα_le : α < α_cut) (hα16 : |α| ≤ 1 / 16)
        (T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα16 (by norm_num) le_rfl)
        (z_α : ClosedD2),
        ‖z_α.1 - x_l.1‖ < δ_W →
        (Qv.Q.S.whitney l).core z_α = T_ref.torusMap (torusChordMap 0) →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r_pole ∧
          ∀ ρ_w : ℝ, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_col : Cdx25B2RegularAnnulus Euc4,
              (∀ q : attachingRegion,
                A_col.F (handleToEuc4 q.1) =
                  (S_u α).toEquiv.symm (euc2ProdToEuc4 (ρ_w • q.1.2.1,
                    ((59 / 64 : ℝ) * (r_pole * Real.exp (-M_pole))) • q.1.1.1))) ∧
              (∀ q : attachingRegion,
                (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1, 0) +
                  A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) =
                  (T_ref.torusMap ∘ torusNormalScale (1 / 2)) (torusChordMap
                    (euc2ProdToEuc4 (((63 / 64 : ℝ) * r_pole) • tgReflX2D b_q q.1.1.1,
                      ρ_w • tgReflX2D b_w q.1.2.1)))) ∧
              (∀ z ∈ cdx25B_annulus,
                (58 / 64 : ℝ) * (r_pole * Real.exp (-M_pole)) < ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * r_pole ∧
                ‖(euc4ToEuc2Prod ((S_u α).toEquiv (A_col.F z))).1‖ ≤ C_bd * ρ_w) ∧
              (∀ R_in : ℝ, 0 < R_in → R_in < (59 / 64 : ℝ) * (r_pole * Real.exp (-M_pole)) →
                ∃ A_ramp : Cdx25B2RegularAnnulus Euc4,
                  (∀ q : attachingRegion,
                    A_ramp.F (handleToEuc4 q.1) = euc2ProdToEuc4 (ρ_w • q.1.2.1, R_in • q.1.1.1)) ∧
                  (∀ q : attachingRegion,
                    A_ramp.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                      A_col.F (handleToEuc4 q.1)) ∧
                  (∀ z ∈ cdx25B_annulus,
                    R_in ≤ ‖(euc4ToEuc2Prod (A_ramp.F z)).2‖ ∧
                    ‖(euc4ToEuc2Prod (A_ramp.F z)).2‖ ≤ (59 / 64 : ℝ) * (r_pole * Real.exp (-M_pole)) ∧
                    ‖(euc4ToEuc2Prod (A_ramp.F z)).1‖ ≤ ρ_w + ‖φ_cut α (euc4SndCLM (A_ramp.F z))‖)) := by
  obtain ⟨hFmod_cd, hFmod_ball4, hFmod00, hdFmod0, hFmod0_bij, hFmod0_norm⟩ := swP1MidJ_modelParTorus_joint
  obtain ⟨x_l, δ_W, α_H, r_H, G, H_loc, hxl_hit, hδW0, hαH0, _, hrH0, hrH8,
    hHloc_cd, hHloc0, hHloc_sub, hHloc0_bij, hTrans, hG_lift, hGα0_of⟩ :=
    swP1MidJ_whitney_pullback_germ Qv l swP1MidJ_Fmod hFmod_cd hFmod_ball4 hFmod00 hdFmod0 hFmod0_bij hFmod0_norm
  obtain ⟨φ_cut, S_u, b_q, b_w, α_cut0, M_pole, C_bd, r_max, hαcut0, hαcut_le, hM0, hC0, hrmax0,
    hφ_cd, hφ0, hSu_snd, hSu_inv, hCol⟩ :=
    swP1MidJ_param_transverse_pole_collar_euc hαH0 hrH0 hHloc_cd hHloc0 hHloc0_bij hTrans
  let α_cut : ℝ := min α_cut0 (1 / 200)
  let r_pole : ℝ := min r_max (r_H / 2)
  have hαcut_pos : 0 < α_cut := lt_min hαcut0 (by norm_num)
  have hrpole_pos : 0 < r_pole := lt_min hrmax0 (half_pos hrH0)
  have hrpole_lt8 : r_pole < 1 / 8 :=
    (min_le_right _ _).trans_lt ((half_lt_self hrH0).trans_le hrH8)
  refine ⟨x_l, α_cut, r_pole, M_pole, C_bd, δ_W, b_q, b_w, φ_cut, S_u,
    hxl_hit, hαcut_pos, min_le_right _ _, hrpole_pos, hrpole_lt8, hM0, hC0, hδW0,
    hφ_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl),
    fun α hα => hφ0 α (Metric.ball_subset_ball (min_le_left _ _) hα),
    fun α hα => hSu_snd α (Metric.ball_subset_ball (min_le_left _ _) hα), ?_⟩
  intro α hα0 hα_lt hα16 T_ref z_α hzW hhit
  have hα_mem : α ∈ Metric.ball (0 : ℝ) α_cut0 := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hα0]
    exact hα_lt.trans_le (min_le_left _ _)
  have hα_H : α ∈ Metric.ball (0 : ℝ) α_H := Metric.ball_subset_ball hαcut_le hα_mem
  have hGα0 : G α 0 = euc2ProdToEuc4 (z_α.1, 0) := by
    apply hGα0_of α hα_H z_α hzW
    rw [hhit]
    unfold swP1MidJ_Fmod
    have h0_sc : torusNormalScale (1 / 2) (torusChordMap 0) = torusChordMap 0 := by
      rw [swP1MidJ_torusChordMap_zero, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero]
    rw [h0_sc]; exact T_ref.torusMap_eq _
  obtain ⟨ρ_max0, hρmax0, hρmax_le, hBuild⟩ := hCol α hα_mem r_pole hrpole_pos (min_le_left _ _)
  let ρ_max : ℝ := min ρ_max0 (r_H / 4)
  refine ⟨ρ_max, lt_min hρmax0 (by positivity), (min_le_left _ _).trans hρmax_le, fun ρ_w hρ0 hρle => ?_⟩
  obtain ⟨A_col, hAc_in, hAc_out, hAc_bd⟩ := hBuild ρ_w hρ0 (hρle.trans (min_le_left _ _))
  have hφ_α_cd : ContDiff ℝ ∞ (φ_cut α) := contDiff_iff_contDiffAt.mpr fun y => by
    have hnh : Metric.ball (0 : ℝ) α_cut0 ×ˢ (univ : Set (Euc 2)) ∈ 𝓝 (α, y) := by
      have hα' : dist α 0 < α_cut0 := mem_ball.mp hα_mem
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (α, y) (sub_pos.mpr hα')) fun q hq => ⟨?_, trivial⟩
      exact mem_ball.mpr ((dist_triangle q.1 α 0).trans_lt (by linarith [(le_max_left _ _).trans_lt (mem_ball.mp hq)]))
    exact (hφ_cd.contDiffAt hnh).comp y ((contDiffAt_const (c := α)).prodMk contDiffAt_id)
  refine ⟨A_col, hAc_in, ?_, hAc_bd, ?_⟩
  · intro q
    rw [hAc_out q]
    set z_q := euc2ProdToEuc4 (((63 / 64 : ℝ) * r_pole) • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1)
    have hzq_mem : z_q ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have h1 : ‖((63 / 64 : ℝ) * r_pole) • tgReflX2D b_q q.1.1.1‖ ≤ r_H / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
        have := min_le_right r_max (r_H / 2); nlinarith only [this, hrpole_pos]
      have h2 : ‖ρ_w • tgReflX2D b_w q.1.2.1‖ ≤ r_H / 4 := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
        have hq2 := mem_closedBall_zero_iff.mp q.1.2.2
        have hρ4 := hρle.trans (min_le_right _ _)
        nlinarith only [hρ0, hq2, hρ4]
      have hsq : ‖z_q‖ ^ 2 = ‖((63 / 64 : ℝ) * r_pole) • tgReflX2D b_q q.1.1.1‖ ^ 2 + ‖ρ_w • tgReflX2D b_w q.1.2.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [z_q, euc2ProdToEuc4, Real.norm_eq_abs]; ring
      nlinarith only [hsq, h1, h2, hrH0, norm_nonneg z_q, norm_nonneg (((63 / 64 : ℝ) * r_pole) • tgReflX2D b_q q.1.1.1),
        norm_nonneg (ρ_w • tgReflX2D b_w q.1.2.1)]
    have hsum : euc2ProdToEuc4 (z_α.1, 0) + H_loc α z_q = G α z_q := by
      rw [hHloc_sub, hGα0]; abel
    rw [hsum, hG_lift α hα_H z_q hzq_mem]
    unfold swP1MidJ_Fmod
    exact (T_ref.torusMap_eq _).symm
  · intro R_in hRin0 hRin_lt
    obtain ⟨A_ramp, hR_in, hR_out, hR_bd⟩ :=
      swP1MidJ_unsheared_to_sheared_meridian_annulus hφ_α_cd hRin0 hRin_lt hρ0 true true
    have hRefl_true : ∀ x : Euc 2, tgReflX2D true x = x := fun x => by ext i; fin_cases i <;> simp [tgReflX2D]
    refine ⟨A_ramp, fun q => by simpa only [hRefl_true] using hR_in q, fun q => ?_, hR_bd⟩
    rw [hR_out q, hAc_in q, hSu_inv α hα_mem]
    simp only [hRefl_true, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]

/-- **Unconditional `Qv`-Only Pole-Threshold Enriched Stage-1 Supply
(`swP1MidJ_unconditional_poleThreshold_enriched_supply`)**:
Combines `swP1MidJ_uniform_unitWidth_pole_collar_over_small_alpha` + compiled
`SwP1MidJ_01B.swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond` to produce the full
enriched Stage-1 + `sep` + `SwM1DonorSepExtra` + `Sub24ProtStage1HalfwayNeck` + extended
angular reserve `Z_res` package satisfying **UNCONDITIONALLY**:
- `∀ l, (9 / 8 : ℝ) * (S1.ρ l).1 < (58 / 64 : ℝ) * (r_pole l * Real.exp (-M_pole l))`
- `∀ l, r_res l = (1 / 2 : ℝ) * ((63 / 64 : ℝ) * r_pole l)`
- `∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res`! -/
theorem swP1MidJ_unconditional_poleThreshold_enriched_supply
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (α_cut r_pole M_pole : Qv.Q.S.κ → ℝ)
      (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M),
      (∀ l, 0 < α_cut l ∧ α_cut l ≤ 1 / 200 ∧ 0 < r_pole l ∧ r_pole l < 1 / 8 ∧ 0 < M_pole l) ∧
      (∀ l, (9 / 8 : ℝ) * (S1.ρ l).1 < (58 / 64 : ℝ) * (r_pole l * Real.exp (-M_pole l))) ∧
      cdxUltra25B_angularReserveUnion Qv ⊆ Z_res ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw_le : w ≤ α / 8)
        (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
        {z : Euc4}, (1 / 2 : ℝ) * ((63 / 64 : ℝ) * r_pole l) ≤ ‖(euc4ToEuc2Prod z).1‖ →
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
          T.torusMap (torusChordMap z) ∈ Z_res) := by
  classical
  have hU (l : Qv.Q.S.κ) := swP1MidJ_uniform_unitWidth_pole_collar_over_small_alpha Qv l
  choose x_l α_cut r_pole M_pole C_bd δ_W b_q b_w φ_cut S_u hspec using hU
  let r_res : Qv.Q.S.κ → ℝ := fun l => (1 / 2 : ℝ) * ((63 / 64 : ℝ) * r_pole l)
  let ρ_user : Qv.Q.S.κ → ℝ := fun l => (1 / 2 : ℝ) * ((58 / 64 : ℝ) * (r_pole l * Real.exp (-M_pole l)))
  have hr_pos : ∀ l, 0 < r_res l := fun l => by dsimp only [r_res]; have := (hspec l).2.2.2.1; positivity
  have hr_le : ∀ l, r_res l ≤ 1 / 4 := fun l => by dsimp only [r_res]; have := (hspec l).2.2.2.2.1; linarith
  have hρ_pos : ∀ l, 0 < ρ_user l := fun l => by
    dsimp only [ρ_user]; have := (hspec l).2.2.2.1; have := Real.exp_pos (-M_pole l); positivity
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, Z_res, hZsub, hClear, hHalf, hExtra, hρ_le, hRetClear, hZcont⟩ :=
    swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond η_fill Qv hLift hEx r_res hr_pos hr_le ρ_user hρ_pos
  refine ⟨α_cut, r_pole, M_pole, oc, probe, ε, hε, hεA, S1, sep, Z_res,
    fun l => ⟨(hspec l).2.1, (hspec l).2.2.1, (hspec l).2.2.2.1, (hspec l).2.2.2.2.1, (hspec l).2.2.2.2.2.1⟩,
    fun l => ?_, hZsub, hClear, hHalf, hExtra, hRetClear, hZcont⟩
  have h1 := hρ_le l; dsimp only [ρ_user] at h1
  have hpos : 0 < (58 / 64 : ℝ) * (r_pole l * Real.exp (-M_pole l)) := by
    have := (hspec l).2.2.2.1; have := Real.exp_pos (-M_pole l); positivity
  linarith

end JointModelAndPoleThreshold

#print axioms swP1MidJ_uniform_unitWidth_pole_collar_over_small_alpha
#print axioms swP1MidJ_unconditional_poleThreshold_enriched_supply

end Poincare4DModern.Core
