/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4_CartesianDropAndSlow4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_01_A4A5ToInstAPack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice B2A: Stage-2 `GroupA0B4` Support, Boundary & Flank Helpers (`SwFinal_99B_Step1BaseCapPushB2A_4D`)
Compact (`≤ 15 KiB`, zero `SwFinal_99B` dependency) helper slice for `Step1BaseCapPushB2_4D` / `B_4D`:
- `s1bpKpush`, `s1bp_isCompact_Kpush`, `s1bp_Kpush_sub_Usub`,
- `s1bp_stage2_push_bdy_avoid` (`hPush_bdy` on `‖u_loc‖ < 3/80`),
- `s1bp_stage2_rimTgt_flank` (`rimTgt ∈ Usub ∧ 3/8 ≤ |rimTgt 1| ≤ 5/8`).
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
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

section Stage2SupportHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

def s1bpKpush : Set Euc4 :=
  {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 21 / 32 ∧ |z 2| ≤ 43 / 32 ∧ |z 3| ≤ 21 / 16}

lemma s1bp_isCompact_Kpush : IsCompact s1bpKpush := by
  have hpC (k : Fin 4) : Continuous (fun z : Euc4 => |z k|) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
  have hcl : IsClosed s1bpKpush :=
    (isClosed_le (hpC 0) continuous_const).inter ((isClosed_le (hpC 1) continuous_const).inter
      ((isClosed_le (hpC 2) continuous_const).inter (isClosed_le (hpC 3) continuous_const)))
  refine (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
  have h1 : (z 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
  have h2 : (z 2) ^ 2 ≤ (43 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
  have h3 : (z 3) ^ 2 ≤ (21 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
  nlinarith [norm_nonneg z]

lemma s1bp_Kpush_sub_Usub : s1bpKpush ⊆ swFinalGroupA4Usub := by
  intro z hz
  refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
  have hsq := s1bp_snd_norm_sq z
  have h2 : (z 2) ^ 2 ≤ (43 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
  have h3 : (z 3) ^ 2 ≤ (21 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
  nlinarith [norm_nonneg (euc4SndCLM z)]

omit [SecondCountableTopology M] in
lemma s1bp_stage2_push_bdy_avoid
    {Φ_ch : Euc4 → M} {Φ_push : SmoothDiffeo4D M} {B_set : Set M} {c₁ : ℝ}
    (hBdy_ch : ∀ w ∈ swFinalGroupA4Usub, Φ_ch w ∈ B_set → |w 1| ≤ 3 / 8 ∧ ‖euc4SndCLM w‖ ≤ 1)
    (hPush_idHi : ∀ (s₁ z₂ : ℝ) (u : Euc 2), 19 / 16 ≤ z₂ → 1 / 64 ≤ ‖u‖ →
      WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1] ∈ swFinalGroupA4Usub →
      Φ_push (Φ_ch (WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1])) = Φ_ch (WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1]))
    (hPush_pos : ∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) →
      |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
      Φ_push (Φ_ch (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4 + dv, u 1])) =
        Φ_ch (WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * (1 / 4096)) / (1 / 4096), u 1 / (1 / 4096)]))
    (hPush_neg : ∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) →
      |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
      Φ_push (Φ_ch (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4 + dv, u 1])) =
        Φ_ch (WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * (1 / 4096)) / (1 / 4096)), u 1 / (1 / 4096)]))
    (hPush_kept : ∀ (s₁ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → ‖u‖ ≤ 1 / 64 →
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0]‖ →
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0]‖ →
      ∃ w ∈ swFinalGroupA4Usub, Φ_push (Φ_ch (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1])) = Φ_ch w ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)
    {u_loc : Euc 2} (hU : WithLp.toLp 2 ![(0 : ℝ), c₁ + u_loc 0, 5 / 4, u_loc 1] ∈ swFinalGroupA4Usub) :
    Φ_push (Φ_ch (WithLp.toLp 2 ![0, c₁ + u_loc 0, 5 / 4, u_loc 1])) ∉ B_set := by
  intro hbdy
  by_cases h164 : 1 / 64 ≤ ‖u_loc‖
  · rw [hPush_idHi 0 (5 / 4) u_loc (by norm_num) h164 hU] at hbdy
    have hbd := (hBdy_ch _ hU hbdy).2
    have hsq := s1bp_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), c₁ + u_loc 0, 5 / 4, u_loc 1])
    change ‖euc4SndCLM _‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + (u_loc 1) ^ 2 at hsq
    nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), c₁ + u_loc 0, 5 / 4, u_loc 1])), sq_nonneg (u_loc 1)]
  · push Not at h164
    by_cases hP : ‖u_loc - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (17 / 16 : ℝ) * (1 / 4096)
    · have hp := hPush_pos u_loc 0 0 (by linarith) (by norm_num) (by norm_num)
      rw [add_zero] at hp; rw [hp] at hbdy
      have hU_P : WithLp.toLp 2 ![(0 : ℝ), 1 / 2 - 0 / 9, (u_loc 0 - 9 / 2 * (1 / 4096)) / (1 / 4096), u_loc 1 / (1 / 4096)] ∈ swFinalGroupA4Usub := by
        refine ⟨by norm_num, by norm_num, ?_⟩
        have hsq := s1bp_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), 1 / 2 - 0 / 9, (u_loc 0 - 9 / 2 * (1 / 4096)) / (1 / 4096), u_loc 1 / (1 / 4096)])
        have hdu : (u_loc 0 - 9 / 2 * (1 / 4096)) ^ 2 + (u_loc 1) ^ 2 ≤ ((17 / 16 : ℝ) * (1 / 4096)) ^ 2 := by
          have h0 := EuclideanSpace.norm_sq_eq (u_loc - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0])
          rw [Fin.sum_univ_two] at h0; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at h0
          nlinarith [norm_nonneg (u_loc - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0])]
        change ‖euc4SndCLM _‖ ^ 2 = ((u_loc 0 - 9 / 2 * (1 / 4096)) / (1 / 4096)) ^ 2 + (u_loc 1 / (1 / 4096)) ^ 2 at hsq
        nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), 1 / 2 - 0 / 9, (u_loc 0 - 9 / 2 * (1 / 4096)) / (1 / 4096), u_loc 1 / (1 / 4096)]))]
      have hbd := (hBdy_ch _ hU_P hbdy).1; norm_num at hbd
    · by_cases hM : ‖u_loc - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (17 / 16 : ℝ) * (1 / 4096)
      · have hm := hPush_neg u_loc 0 0 (by linarith) (by norm_num) (by norm_num)
        rw [add_zero] at hm; rw [hm] at hbdy
        have hU_M : WithLp.toLp 2 ![(0 : ℝ), -(1 / 2) + 0 / 9, -((u_loc 0 + 9 / 2 * (1 / 4096)) / (1 / 4096)), u_loc 1 / (1 / 4096)] ∈ swFinalGroupA4Usub := by
          refine ⟨by norm_num, by norm_num, ?_⟩
          have hsq := s1bp_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2) + 0 / 9, -((u_loc 0 + 9 / 2 * (1 / 4096)) / (1 / 4096)), u_loc 1 / (1 / 4096)])
          have hdu : (u_loc 0 + 9 / 2 * (1 / 4096)) ^ 2 + (u_loc 1) ^ 2 ≤ ((17 / 16 : ℝ) * (1 / 4096)) ^ 2 := by
            have h0 := EuclideanSpace.norm_sq_eq (u_loc - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0])
            rw [Fin.sum_univ_two] at h0; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at h0
            nlinarith [norm_nonneg (u_loc - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0])]
          change ‖euc4SndCLM _‖ ^ 2 = (-((u_loc 0 + 9 / 2 * (1 / 4096)) / (1 / 4096))) ^ 2 + (u_loc 1 / (1 / 4096)) ^ 2 at hsq
          nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2) + 0 / 9, -((u_loc 0 + 9 / 2 * (1 / 4096)) / (1 / 4096)), u_loc 1 / (1 / 4096)]))]
        have hbd := (hBdy_ch _ hU_M hbdy).1; norm_num at hbd
      · push Not at hP hM
        obtain ⟨w, hwU, hwEq, hw17⟩ := hPush_kept 0 u_loc (by norm_num) h164.le hP.le hM.le
        rw [hwEq] at hbdy; linarith [(hBdy_ch w hwU hbdy).2]

lemma s1bp_stage2_rimTgt_flank {isPos : Bool} {scale s_sig : ℝ} {q : attachingRegion}
    (hs1 : |scale * q.1.2.1 0| ≤ 1 / 16)
    (hdv : |-(s_sig * ((1 / 512 : ℝ) * scale) * q.1.2.1 1)| ≤ 1 / 8192) :
    let rimTgt : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![scale * q.1.2.1 0,
      if isPos then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale / 9)) * q.1.2.1 1
      else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale / 9)) * q.1.2.1 1],
      (17 / 16 : ℝ) • tgReflX2D isPos q.1.1.1)
    rimTgt ∈ swFinalGroupA4Usub ∧ 3 / 8 ≤ |rimTgt 1| ∧ |rimTgt 1| ≤ 5 / 8 := by
  intro rimTgt
  have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hdv9 : |s_sig * ((1 / 512 : ℝ) * (scale / 9)) * q.1.2.1 1| ≤ 1 / (9 * 8192) := by
    have : s_sig * ((1 / 512 : ℝ) * (scale / 9)) * q.1.2.1 1 = -(-(s_sig * ((1 / 512 : ℝ) * scale) * q.1.2.1 1) / 9) := by ring
    rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
  have h1 : |rimTgt 1| ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    change |if isPos then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale / 9)) * q.1.2.1 1
      else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale / 9)) * q.1.2.1 1| ∈ _
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_neg (by linarith [(abs_le.mp hdv9).1, (abs_le.mp hdv9).2])]
      exact ⟨by linarith [(abs_le.mp hdv9).1], by linarith [(abs_le.mp hdv9).2]⟩
    · simp only [↓reduceIte]
      rw [abs_of_pos (by linarith [(abs_le.mp hdv9).1, (abs_le.mp hdv9).2])]
      exact ⟨by linarith [(abs_le.mp hdv9).1], by linarith [(abs_le.mp hdv9).2]⟩
  have hsn : ‖euc4SndCLM rimTgt‖ = 17 / 16 := by
    have hsq : ‖euc4SndCLM rimTgt‖ ^ 2 = (17 / 16 : ℝ) ^ 2 := by
      rw [s1bp_snd_norm_sq]; change ((17 / 16 : ℝ) * (tgReflX2D isPos q.1.1.1) 0) ^ 2 + ((17 / 16 : ℝ) * (tgReflX2D isPos q.1.1.1) 1) ^ 2 = _
      have hq1 : (q.1.1.1 0) ^ 2 + (q.1.1.1 1) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq q.1.1.1; rw [Fin.sum_univ_two, hu1] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
      cases isPos <;> simp [tgReflX2D] <;> nlinarith
    nlinarith [norm_nonneg (euc4SndCLM rimTgt)]
  exact ⟨⟨by change |scale * q.1.2.1 0| < 3 / 16; linarith, by linarith [h1.2], by linarith⟩, h1.1, h1.2⟩

end Stage2SupportHelpers

#print axioms Poincare4DModern.Core.s1bp_stage2_push_bdy_avoid
#print axioms Poincare4DModern.Core.s1bp_stage2_rimTgt_flank

end Poincare4DModern.Core
