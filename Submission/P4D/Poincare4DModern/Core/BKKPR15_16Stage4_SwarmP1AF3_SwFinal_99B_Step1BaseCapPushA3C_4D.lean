/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3B_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A3C: Front Chart & `hD1_away_disj_push` Core (`SwFinal_99B_Step1BaseCapPushA3C_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3C_4D`)

Compact (`≤ 20 KiB`), zero-`SwFinal_99B`-dependency Stage-1 B1 helper lemmas for `Step1BaseCapPushA3_4D`:
1. `s1bp_a3_frontChart_props`: smoothness, bijective derivative, injectivity, and `Usub` mapping of `F_hi = Φ_ch ∘ L_hi`.
2. `s1bp_a3_exp_prop`: `{w 1 = c₁ ∧ w 3 = 0}` preservation, `0 < w 0 → 0 < w' 0`, and `w 2 ≤ 39/32 ∨ 45/32 ≤ w 2` fixity for `Φ_exp`.
3. `s1bp_a3_away_disj_push_inner`: inner-ball (`k_p * (3/80) ≤ ‖u' - p‖ < a`) proof of `hD1_away_disj_push` (`w 0 = 0`).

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

section Stage1A3Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Front-door affine chart `L_hi c₁ z := ![z 2, c₁ + z 0, 11/8 + (1/512)*z 3, z 1]` at `z₂₀ = 11/8`. -/
def s1bpA3Lhi (c₁ : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 2, c₁ + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]

/-- Smoothness, bijective derivative, injectivity, and `Usub` mapping of `Φ_ch ∘ s1bpA3Lhi c₁` on `ball 0 (1/16)`. -/
lemma s1bp_a3_frontChart_props
    {Φ_ch : Euc4 → M} {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch z) ∘ Φ_ch) z))
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub) :
    let U_fr : Set Euc4 := Metric.ball (0 : Euc4) (1 / 16)
    let F_hi : Euc4 → M := Φ_ch ∘ s1bpA3Lhi c₁
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_hi U_fr ∧
    (∀ z ∈ U_fr, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_hi z) ∘ F_hi) z)) ∧
    Set.InjOn F_hi U_fr ∧ MapsTo (s1bpA3Lhi c₁) U_fr swFinalGroupA4Usub := by
  intro U_fr F_hi
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let Linv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 1 - c₁, w 3, w 0, 512 * (w 2 - 11 / 8)]
  have hLcd : ContDiff ℝ ∞ (s1bpA3Lhi c₁) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  have hIcd : ContDiff ℝ ∞ Linv :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
  have hleft (z : Euc4) : Linv (s1bpA3Lhi c₁ z) = z := by ext k; fin_cases k <;> simp [s1bpA3Lhi, Linv]
  have hLbij (z : Euc4) : Function.Bijective (fderiv ℝ (s1bpA3Lhi c₁) z) := by
    have hcomp : fderiv ℝ Linv (s1bpA3Lhi c₁ z) ∘L fderiv ℝ (s1bpA3Lhi c₁) z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hIcd.differentiable (by simp) _) (hLcd.differentiable (by simp) z),
        show Linv ∘ s1bpA3Lhi c₁ = id from funext hleft, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (s1bpA3Lhi c₁) z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans ((congrArg _ hv).trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hLmap : MapsTo (s1bpA3Lhi c₁) U_fr swFinalGroupA4Usub := fun z hz => by
    have hc (k : Fin 4) : |z k| < 1 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans_lt (mem_ball_zero_iff.mp hz)
    refine ⟨by change |z 2| < 3 / 16; linarith [hc 2],
      by change |c₁ + z 0| < 11 / 16; exact (abs_add_le c₁ (z 0)).trans_lt (by linarith [hc 0]), ?_⟩
    have hsq := s1bp_snd_norm_sq (s1bpA3Lhi c₁ z)
    change ‖euc4SndCLM (s1bpA3Lhi c₁ z)‖ ^ 2 = (11 / 8 + (1 / 512 : ℝ) * z 3) ^ 2 + (z 1) ^ 2 at hsq
    have h1s : (z 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hc 1]
    have h3b := abs_lt.mp (hc 3)
    nlinarith [norm_nonneg (euc4SndCLM (s1bpA3Lhi c₁ z)), h3b.1, h3b.2]
  refine ⟨hΦ_cd.comp hLcd.contMDiff.contMDiffOn hLmap, fun z hz => ?_,
    fun z₁ hz₁ z₂ hz₂ hEq => Function.LeftInverse.injective hleft (hΦ_inj (hLmap hz₁) (hLmap hz₂) hEq), hLmap⟩
  let e := chartAt Euc4 (F_hi z)
  have hD1 : DifferentiableAt ℝ (e ∘ Φ_ch) (s1bpA3Lhi c₁ z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (s1bpA3Lhi c₁ z)
        (hΦ_cd.contMDiffAt (hU_open.mem_nhds (hLmap hz))))).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((e ∘ Φ_ch) ∘ s1bpA3Lhi c₁) z)
  rw [fderiv_comp z hD1 (hLcd.differentiable (by simp) z)]
  exact (hΦ_bij (s1bpA3Lhi c₁ z) (hLmap hz)).comp (hLbij z)

/-- Radial-expansion properties in `Φ_ch`-coordinates: `{w 1 = c₁ ∧ w 3 = 0}` preservation,
`0 < w 0 → 0 < w' 0`, and fixity outside `w 2 ∈ (39/32, 45/32)`. -/
lemma s1bp_a3_exp_prop
    {Φ_ch : Euc4 → M} {c₁ : ℝ} {Φ_exp : SmoothDiffeo4D M}
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub)
    (hLmap : MapsTo (s1bpA3Lhi c₁) (Metric.ball (0 : Euc4) (1 / 16)) swFinalGroupA4Usub)
    (hExp_out : ∀ y, y ∉ (Φ_ch ∘ s1bpA3Lhi c₁) '' Metric.ball (0 : Euc4) (3 / 64) → Φ_exp y = y)
    (hExp_rad : ∀ z ∈ Metric.ball (0 : Euc4) (3 / 64), ∃ c : ℝ, 0 < c ∧ c • z ∈ Metric.ball (0 : Euc4) (3 / 64) ∧
      Φ_exp (Φ_ch (s1bpA3Lhi c₁ z)) = Φ_ch (s1bpA3Lhi c₁ (c • z)))
    (w : Euc4) (hwU : w ∈ swFinalGroupA4Usub) :
    ∃ w' ∈ swFinalGroupA4Usub, Φ_exp (Φ_ch w) = Φ_ch w' ∧
      ((w' 1 = c₁ ∧ w' 3 = 0) ↔ (w 1 = c₁ ∧ w 3 = 0)) ∧
      (0 < w 0 → 0 < w' 0) ∧ (w 2 ≤ 39 / 32 ∨ 179 / 128 ≤ w 2 → w' = w) := by
  have hRoom : Metric.closedBall (0 : Euc4) (3 / 64) ⊆ Metric.ball (0 : Euc4) (1 / 16) :=
    Metric.closedBall_subset_ball (by norm_num)
  by_cases hB : Φ_ch w ∈ (Φ_ch ∘ s1bpA3Lhi c₁) '' Metric.ball (0 : Euc4) (3 / 64)
  · rcases hB with ⟨z, hz, hEz⟩
    have hwz : w = s1bpA3Lhi c₁ z := hΦ_inj hwU (hLmap (hRoom (Metric.ball_subset_closedBall hz))) hEz.symm
    obtain ⟨c, hc0, hczB, hEc⟩ := hExp_rad z hz
    refine ⟨s1bpA3Lhi c₁ (c • z), hLmap (hRoom (Metric.ball_subset_closedBall hczB)),
      hEz.symm ▸ hEc, ?_, ?_, ?_⟩
    · rw [hwz]; simp [s1bpA3Lhi, hc0.ne']
    · rw [hwz]; intro h0; change c * z 2 > 0; exact mul_pos hc0 h0
    · intro h2out; exfalso
      have hz3 : |z 3| < 3 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 3).trans_lt (mem_ball_zero_iff.mp hz)
      have hw2 : w 2 = 11 / 8 + (1 / 512 : ℝ) * z 3 := by rw [hwz]; rfl
      have h3b := abs_lt.mp hz3
      rcases h2out with h | h <;> linarith
  · exact ⟨w, hwU, hExp_out (Φ_ch w) hB, Iff.rfl, id, fun _ => rfl⟩

/-- Inner-ball (`k_p * (3/80) ≤ ‖u' - p‖ < a`) proof of `hD1_away_disj_push` (`w 0 = 0`). -/
lemma s1bp_a3_away_disj_push_inner
    {Φ_ch : Euc4 → M} {c₁ k_p d_g r_ax : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hk0 : 0 < k_p) (hd_le : d_g ≤ 1 / 32)
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub)
    (hLmap : MapsTo (s1bpA3Lhi c₁) (Metric.ball (0 : Euc4) (1 / 16)) swFinalGroupA4Usub)
    {Φ_shift Φ_exp Φ_drop : SmoothDiffeo4D M}
    (h1B_out : ∀ y, y ∉ Φ_ch '' s1bpKShiftCore c₁ → Φ_drop (Φ_exp (Φ_shift y)) = y)
    (hShift_prop : ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
      Φ_shift (Φ_ch w) = Φ_ch w' ∧ w' 1 = w 1 ∧ w' 2 = w 2 ∧ w' 3 = w 3 ∧
      (‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ r_ax / 2 → w' = w) ∧
      (|w 0| ≤ 3 / 64 → r_ax ≤ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ →
        ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 64 → 67 / 64 ≤ w 2 → w 2 ≤ 179 / 128 →
        1 / 64 ≤ w' 0) ∧
      (w 0 = 0 → ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 64 → 67 / 64 ≤ w 2 → w 2 ≤ 179 / 128 →
        0 ≤ w' 0 ∧ (w' 0 = 0 → w' = w)))
    (hExp_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) (3 / 80 + 1 / 8192),
      Φ_exp (Φ_ch (s1bpA3Lhi c₁ (k_p • z))) = Φ_ch (s1bpA3Lhi c₁ z))
    (hExp_rad : ∀ z ∈ Metric.ball (0 : Euc4) (3 / 64), ∃ c : ℝ, 0 < c ∧ c • z ∈ Metric.ball (0 : Euc4) (3 / 64) ∧
      Φ_exp (Φ_ch (s1bpA3Lhi c₁ z)) = Φ_ch (s1bpA3Lhi c₁ (c • z)) ∧
      (k_p * (3 / 80 + 1 / 8192 : ℝ) < ‖z‖ → (3 / 80 + 1 / 8192 : ℝ) < ‖c • z‖))
    (hExp_prop : ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub, Φ_exp (Φ_ch w) = Φ_ch w' ∧
      ((w' 1 = c₁ ∧ w' 3 = 0) ↔ (w 1 = c₁ ∧ w 3 = 0)) ∧
      (0 < w 0 → 0 < w' 0) ∧ (w 2 ≤ 39 / 32 ∨ 179 / 128 ≤ w 2 → w' = w))
    (hDrop_prop : ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
      Φ_drop (Φ_ch w) = Φ_ch w' ∧ w' 0 = w 0 ∧ w' 1 = w 1 ∧ w' 3 = w 3 ∧
      (w 2 = 11 / 8 → 5 / 4 ≤ w' 2) ∧ (w 2 ≤ 39 / 32 ∨ 179 / 128 ≤ w 2 → w' = w))
    {y0 : M} {dist_u : ℝ} (hdist_ge : k_p * (3 / 80 : ℝ) ≤ dist_u)
    (hGerm_lt : dist_u < d_g → ∃ z_u : Euc4, z_u 2 = 0 ∧ z_u 3 = 0 ∧ ‖z_u‖ = dist_u ∧ y0 = Φ_ch (s1bpA3Lhi c₁ z_u))
    (hAxis_ge : d_g ≤ dist_u → ∀ w0 ∈ s1bpKShiftCore c₁, y0 = Φ_ch w0 → r_ax ≤ ‖WithLp.toLp 2 ![w0 1 - c₁, w0 3]‖)
    (hSmall_ge : d_g ≤ dist_u → ∀ w0 ∈ swFinalGroupA4Usub, y0 = Φ_ch w0 →
      (w0 ∈ s1bpKShiftCore c₁ ∨
        (w0 0 = 0 ∧ |w0 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w0‖ ∧ ¬(w0 1 = c₁ ∧ w0 3 = 0 ∧ 1 ≤ w0 2))) →
      |w0 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w0 1 - c₁, w0 3]‖ ≤ 3 / 64 ∧ 1 + 1 / 32 ≤ w0 2 ∧ w0 2 ≤ 45 / 32)
    {w : Euc4} (hwU : w ∈ swFinalGroupA4Usub) (hw0 : w 0 = 0) (hw2_lt : |w 2| < 43 / 32)
    (hw17 : (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖) (hwSig : ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2))
    (hwPush : w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) :
    Φ_drop (Φ_exp (Φ_shift y0)) ≠ Φ_ch w := by
  intro hEq
  have hRoom : Metric.closedBall (0 : Euc4) (3 / 64) ⊆ Metric.ball (0 : Euc4) (1 / 16) :=
    Metric.closedBall_subset_ball (by norm_num)
  by_cases hu_g : dist_u < d_g
  · obtain ⟨z_u, hz2, hz3, hzu_norm, hy0⟩ := hGerm_lt hu_g
    rw [hy0] at hEq
    have hz_lt364 : ‖z_u‖ < 3 / 64 := hzu_norm.trans_lt (hu_g.trans_le (hd_le.trans (by norm_num)))
    have hz_inB : z_u ∈ Metric.ball (0 : Euc4) (3 / 64) := mem_ball_zero_iff.mpr hz_lt364
    have hLzU : s1bpA3Lhi c₁ z_u ∈ swFinalGroupA4Usub := hLmap (hRoom (Metric.ball_subset_closedBall hz_inB))
    have hLz13 : ‖WithLp.toLp 2 ![s1bpA3Lhi c₁ z_u 1 - c₁, s1bpA3Lhi c₁ z_u 3]‖ = ‖z_u‖ := by
      have hsq : ‖WithLp.toLp 2 ![s1bpA3Lhi c₁ z_u 1 - c₁, s1bpA3Lhi c₁ z_u 3]‖ ^ 2 = ‖z_u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp [s1bpA3Lhi, hz2, hz3, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s1bpA3Lhi c₁ z_u 1 - c₁, s1bpA3Lhi c₁ z_u 3]), norm_nonneg z_u]
    obtain ⟨w₁, hw₁U, hE₁, _, _, _, _, _, hShift_z0⟩ := hShift_prop (s1bpA3Lhi c₁ z_u) hLzU
    obtain ⟨hw1_nn, hw1_zero⟩ := hShift_z0 (by simp [s1bpA3Lhi, hz2]) (hLz13.trans_le hz_lt364.le)
      (by simp [s1bpA3Lhi, hz3]; norm_num) (by simp [s1bpA3Lhi, hz3]; norm_num)
    by_cases hw1_pos : 0 < w₁ 0
    · obtain ⟨w₂, hw₂U, hE₂, _, hExp_pos, _⟩ := hExp_prop w₁ hw₁U
      obtain ⟨w₃, hw₃U, hE₃, h30, _, _, _, _⟩ := hDrop_prop w₂ hw₂U
      rw [hE₁, hE₂, hE₃] at hEq
      have hwEq := hΦ_inj hw₃U hwU hEq
      have : 0 < w 0 := by rw [← hwEq, h30]; exact hExp_pos hw1_pos
      linarith
    · have hw1_0 : w₁ 0 = 0 := le_antisymm (not_lt.mp hw1_pos) hw1_nn
      rw [hE₁, hw1_zero hw1_0] at hEq
      have hcontra_of_sc (z_sc : Euc4) (hz_scB : z_sc ∈ Metric.ball (0 : Euc4) (3 / 64))
          (h2 : z_sc 2 = 0) (h3 : z_sc 3 = 0) (hnorm_ge : 3 / 80 ≤ ‖z_sc‖)
          (hE_exp : Φ_exp (Φ_ch (s1bpA3Lhi c₁ z_u)) = Φ_ch (s1bpA3Lhi c₁ z_sc)) : False := by
        have hLscU : s1bpA3Lhi c₁ z_sc ∈ swFinalGroupA4Usub := hLmap (hRoom (Metric.ball_subset_closedBall hz_scB))
        obtain ⟨w₃, hw₃U, hE₃, _, h31, h33, hDrop_118, _⟩ := hDrop_prop (s1bpA3Lhi c₁ z_sc) hLscU
        rw [hE_exp, hE₃] at hEq
        have hwEq := hΦ_inj hw₃U hwU hEq
        have hw2_ge : 5 / 4 ≤ w 2 := by rw [← hwEq]; exact hDrop_118 (by simp [s1bpA3Lhi, h3])
        have h13_eq : ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ = ‖z_sc‖ := by
          have hsq : ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ^ 2 = ‖z_sc‖ ^ 2 := by
            rw [← hwEq, h31, h33, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp [s1bpA3Lhi, h2, h3, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3]), norm_nonneg z_sc]
        rcases hwPush with hlt2 | hlt13 <;> linarith
      by_cases hle_kr : ‖z_u‖ ≤ k_p * (3 / 80 + 1 / 8192 : ℝ)
      · let z_sc : Euc4 := k_p⁻¹ • z_u
        have hzsc_le : ‖z_sc‖ ≤ 3 / 80 + 1 / 8192 := by
          dsimp only [z_sc]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), inv_mul_le_iff₀ hk0]; exact hle_kr
        have hzsc_ge : 3 / 80 ≤ ‖z_sc‖ := by
          dsimp only [z_sc]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), le_inv_mul_iff₀ hk0]
          linarith
        have hkz : k_p • z_sc = z_u := by dsimp only [z_sc]; rw [smul_inv_smul₀ hk0.ne']
        exact hcontra_of_sc z_sc (mem_ball_zero_iff.mpr (hzsc_le.trans_lt (by norm_num)))
          (by simp [z_sc, hz2]) (by simp [z_sc, hz3]) hzsc_ge
          (by rw [← hkz]; exact hExp_eq z_sc (mem_closedBall_zero_iff.mpr hzsc_le))
      · push Not at hle_kr
        obtain ⟨c, _, hczB, hEc, hgt_r⟩ := hExp_rad z_u hz_inB
        exact hcontra_of_sc (c • z_u) hczB (by simp [hz2]) (by simp [hz3]) (by linarith [hgt_r hle_kr]) hEc
  · push Not at hu_g
    by_cases hCore : y0 ∈ Φ_ch '' s1bpKShiftCore c₁
    · rcases hCore with ⟨w0, hw0C, hy0⟩
      have hw0U : w0 ∈ swFinalGroupA4Usub := s1bp_KShiftTall_sub_Usub hc1 (s1bp_KShiftCore_sub_KShiftTall c₁ hw0C)
      by_cases hw2_179 : w0 2 ≤ 179 / 128
      · obtain ⟨hw0_364, h13_364, _, _⟩ := hSmall_ge hu_g w0 hw0U hy0.symm (Or.inl hw0C)
        have hrax_le := hAxis_ge hu_g w0 hw0C hy0.symm
        obtain ⟨w₁, hw₁U, hE₁, _, h12, h13, _, hShift_pos, _⟩ := hShift_prop w0 hw0U
        by_cases hw2_67 : 67 / 64 ≤ w0 2
        · have hw1_pos : 0 < w₁ 0 := by linarith [hShift_pos hw0_364 hrax_le h13_364 hw2_67 hw2_179]
          obtain ⟨w₂, hw₂U, hE₂, _, hExp_pos, _⟩ := hExp_prop w₁ hw₁U
          obtain ⟨w₃, hw₃U, hE₃, h30, _, _, _, _⟩ := hDrop_prop w₂ hw₂U
          rw [← hy0, hE₁, hE₂, hE₃] at hEq
          have hwEq := hΦ_inj hw₃U hwU hEq
          have : 0 < w 0 := by rw [← hwEq, h30]; exact hExp_pos hw1_pos
          linarith
        · push Not at hw2_67
          have hw1_2 : w₁ 2 ≤ 39 / 32 := by linarith
          obtain ⟨w₂, hw₂U, hE₂, _, _, hExp_fix⟩ := hExp_prop w₁ hw₁U
          obtain ⟨w₃, hw₃U, hE₃, _, _, _, _, hDrop_fix⟩ := hDrop_prop w₂ hw₂U
          have hw2_eq : w₂ = w₁ := hExp_fix (Or.inl hw1_2)
          have hw3_eq : w₃ = w₁ := (hDrop_fix (by rw [hw2_eq]; exact Or.inl hw1_2)).trans hw2_eq
          rw [← hy0, hE₁, hE₂, hE₃, hw3_eq] at hEq
          have hwEq := hΦ_inj hw₁U hwU hEq
          have hsq := s1bp_snd_norm_sq w
          have hw3_le : |w 3| ≤ 3 / 64 := by
            rw [← hwEq, h13]; exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w0 1 - c₁, w0 3]) 1).trans h13_364
          have h3s : (w 3) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
          have hw2_w : w 2 = w0 2 := by rw [← hwEq, h12]
          nlinarith [norm_nonneg (euc4SndCLM w), hw0C.2.2.1]
      · push Not at hw2_179
        obtain ⟨w₁, hw₁U, hE₁, _, h12, _, _, _, _⟩ := hShift_prop w0 hw0U
        have hw1_179 : 179 / 128 ≤ w₁ 2 := by linarith
        obtain ⟨w₂, hw₂U, hE₂, _, _, hExp_fix⟩ := hExp_prop w₁ hw₁U
        obtain ⟨w₃, hw₃U, hE₃, _, _, _, _, hDrop_fix⟩ := hDrop_prop w₂ hw₂U
        have hw2_eq : w₂ = w₁ := hExp_fix (Or.inr hw1_179)
        have hw3_eq : w₃ = w₁ := (hDrop_fix (by rw [hw2_eq]; exact Or.inr hw1_179)).trans hw2_eq
        rw [← hy0, hE₁, hE₂, hE₃, hw3_eq] at hEq
        have hwEq := hΦ_inj hw₁U hwU hEq
        have h2b := abs_lt.mp hw2_lt; linarith [show w 2 = w0 2 by rw [← hwEq, h12]]
    · rw [h1B_out y0 hCore] at hEq
      obtain ⟨hw0_364, h13_364, hw2_lo, hw2_hi⟩ := hSmall_ge hu_g w hwU hEq (Or.inr ⟨hw0, hw2_lt, hw17, hwSig⟩)
      exact hCore ⟨w, ⟨hw0_364.trans (by norm_num), h13_364.trans (by norm_num), hw2_lo, hw2_hi⟩, hEq.symm⟩

/-- Germ algebra helper: evaluates `Φ_drop (Φ_exp (Φ_shift (Φ_ch (L_hi (normalFlip (k_p • w_loc_u))))))`
to the exact `z₂₀ = 5/4` germ with `τ_u` sign `s_u`. -/
lemma s1bp_a3_germ_eval
    {Φ_ch : Euc4 → M} {c₁ k_p sc r_ax : ℝ} {τ_u σ_n : Bool}
    (hk0 : 0 < k_p) (hsc : 0 < sc ∧ sc ≤ 1 / 8192) (hr_lt : r_ax < 1 / 64)
    (hLmap : MapsTo (s1bpA3Lhi c₁) (Metric.ball (0 : Euc4) (1 / 16)) swFinalGroupA4Usub)
    {Φ_shift Φ_exp Φ_drop : SmoothDiffeo4D M}
    (hShift_prop : ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
      Φ_shift (Φ_ch w) = Φ_ch w' ∧ (‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ r_ax / 2 → w' = w))
    (hExp_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) (3 / 80 + 1 / 8192),
      Φ_exp (Φ_ch (s1bpA3Lhi c₁ (k_p • z))) = Φ_ch (s1bpA3Lhi c₁ z))
    (hDrop_shift : ∀ w : Euc4, |w 0| ≤ 1 / 64 → ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 80 → |w 2 - 11 / 8| ≤ 1 / 64 →
      Φ_drop (Φ_ch w) = Φ_ch (WithLp.toLp 2 ![w 0, w 1, w 2 - 1 / 8, w 3]))
    {u_loc : Euc 2} {v : ClosedD2} (hu_loc : ‖u_loc‖ ≤ 3 / 80)
    (hkw_rax : k_p * (3 / 80 + 1 / 8192 : ℝ) < r_ax / 2) :
    let s_u : ℝ := if τ_u then -1 else 1
    let s_sig : ℝ := if σ_n then 1 else -1
    let w_loc : Euc4 := euc2ProdToEuc4 (u_loc, sc • v.1)
    let z_u : Euc4 := WithLp.toLp 2 ![s_u * (k_p • w_loc) 0, (k_p • w_loc) 1, (k_p • w_loc) 2, (k_p • w_loc) 3]
    Φ_drop (Φ_exp (Φ_shift (Φ_ch (s1bpA3Lhi c₁ (cdxAstraV3B_normalFlip σ_n z_u))))) =
      Φ_ch (WithLp.toLp 2 ![sc * v.1 0, c₁ + s_u * u_loc 0, 5 / 4 - s_sig * ((1 / 512 : ℝ) * sc) * v.1 1, u_loc 1]) := by
  intro s_u s_sig w_loc z_u
  let w_loc_u : Euc4 := WithLp.toLp 2 ![s_u * w_loc 0, w_loc 1, w_loc 2, w_loc 3]
  have hsu_abs : |s_u| = 1 := by dsimp only [s_u]; split_ifs <;> norm_num
  have hw_norm : ‖w_loc‖ ≤ 3 / 80 + 1 / 8192 := by
    have hsq : ‖w_loc‖ ^ 2 = ‖u_loc‖ ^ 2 + ‖sc • v.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]; simp [w_loc, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have hv1 : ‖sc • v.1‖ ≤ 1 / 8192 := by
      rw [norm_smul, Real.norm_of_nonneg hsc.1.le]
      exact (mul_le_of_le_one_right hsc.1.le (mem_closedBall_zero_iff.mp v.2)).trans hsc.2
    nlinarith [norm_nonneg w_loc, norm_nonneg u_loc, norm_nonneg (sc • v.1)]
  have hzu_smul : z_u = k_p • w_loc_u := by ext k; fin_cases k <;> simp [z_u, w_loc_u, mul_left_comm]
  have hflip_smul : cdxAstraV3B_normalFlip σ_n (k_p • w_loc_u) = k_p • cdxAstraV3B_normalFlip σ_n w_loc_u := by
    ext k; fin_cases k <;> cases σ_n <;> simp [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip]
  have hwu_norm : ‖w_loc_u‖ = ‖w_loc‖ := by
    have hsq : ‖w_loc_u‖ ^ 2 = ‖w_loc‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [w_loc_u, Real.norm_eq_abs, sq_abs, mul_pow, show s_u ^ 2 = 1 by rw [← sq_abs, hsu_abs]; norm_num]
    nlinarith [norm_nonneg w_loc_u, norm_nonneg w_loc]
  let z_f : Euc4 := cdxAstraV3B_normalFlip σ_n w_loc_u
  let u_s : Euc 2 := WithLp.toLp 2 ![s_u * u_loc 0, u_loc 1]
  have hwlu_eq : w_loc_u = euc2ProdToEuc4 (u_s, sc • v.1) := by
    ext k; fin_cases k <;> simp [w_loc_u, w_loc, u_s, euc2ProdToEuc4, mkEuc4]
  have hzf_eq : z_f = euc2ProdToEuc4 (u_s, swRSpliceReflY2D (!σ_n) (sc • v.1)) := by
    dsimp only [z_f]; rw [hwlu_eq]; exact s1bp_normalFlip_euc2Prod σ_n u_s (sc • v.1)
  have hflip_norm : ‖z_f‖ = ‖w_loc‖ := by
    have hsq : ‖z_f‖ ^ 2 = ‖w_loc_u‖ ^ 2 := by
      have hr := swRSpliceReflY2D_apply (!σ_n) v.1
      rw [hzf_eq, hwlu_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs, hr.1, hr.2, mul_pow]
    nlinarith [norm_nonneg z_f, norm_nonneg w_loc_u, hwu_norm]
  rw [hzu_smul, hflip_smul]
  have hkn : ‖k_p • z_f‖ < r_ax / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hk0.le, hflip_norm]
    exact (mul_le_mul_of_nonneg_left hw_norm hk0.le).trans_lt hkw_rax
  have hkz_in : k_p • z_f ∈ Metric.ball (0 : Euc4) (1 / 16) := mem_ball_zero_iff.mpr (by linarith)
  have hShift_fix : Φ_shift (Φ_ch (s1bpA3Lhi c₁ (k_p • z_f))) = Φ_ch (s1bpA3Lhi c₁ (k_p • z_f)) := by
    obtain ⟨w', _, hE, hfix⟩ := hShift_prop (s1bpA3Lhi c₁ (k_p • z_f)) (hLmap hkz_in)
    have h13_le : ‖WithLp.toLp 2 ![s1bpA3Lhi c₁ (k_p • z_f) 1 - c₁, s1bpA3Lhi c₁ (k_p • z_f) 3]‖ ≤ r_ax / 2 := by
      have hsq : ‖WithLp.toLp 2 ![s1bpA3Lhi c₁ (k_p • z_f) 1 - c₁, s1bpA3Lhi c₁ (k_p • z_f) 3]‖ ^ 2 ≤ ‖k_p • z_f‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [s1bpA3Lhi, Real.norm_eq_abs]; nlinarith [sq_nonneg ((k_p • z_f) 2), sq_nonneg ((k_p • z_f) 3)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s1bpA3Lhi c₁ (k_p • z_f) 1 - c₁, s1bpA3Lhi c₁ (k_p • z_f) 3]),
        norm_nonneg (k_p • z_f)]
    rw [hE, hfix h13_le]
  rw [hShift_fix, hExp_eq z_f (mem_closedBall_zero_iff.mpr (hflip_norm.trans_le hw_norm))]
  have hwhi_eq : s1bpA3Lhi c₁ z_f = WithLp.toLp 2 ![sc * v.1 0, c₁ + s_u * u_loc 0,
      11 / 8 - s_sig * ((1 / 512 : ℝ) * sc) * v.1 1, u_loc 1] := by
    rw [hzf_eq]; have hr := swRSpliceReflY2D_apply (!σ_n) v.1
    ext k; fin_cases k
    · simp [s1bpA3Lhi, euc2ProdToEuc4, mkEuc4, hr.1]
    · simp [s1bpA3Lhi, euc2ProdToEuc4, mkEuc4, u_s]
    · simp only [s1bpA3Lhi, WithLp.ofLp_toLp, Matrix.cons_val, euc2ProdToEuc4, mkEuc4, map_smul, PiLp.smul_apply, smul_eq_mul, hr.2]
      cases hσ : σ_n <;> simp [s_sig, hσ] <;> ring
    · simp [s1bpA3Lhi, euc2ProdToEuc4, mkEuc4, u_s]
  have hv0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)
  have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  have hs_abs : |s_sig| = 1 := by dsimp only [s_sig]; split_ifs <;> norm_num
  rw [hwhi_eq, hDrop_shift _ (by
      change |sc * v.1 0| ≤ 1 / 64; rw [abs_mul, abs_of_pos hsc.1]; nlinarith [hsc.2, abs_nonneg (v.1 0)])
    (by have hsq : ‖WithLp.toLp 2 ![c₁ + s_u * u_loc 0 - c₁, u_loc 1]‖ ^ 2 = ‖u_loc‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs, mul_pow, show s_u ^ 2 = 1 by rw [← sq_abs, hsu_abs]; norm_num]
        change ‖WithLp.toLp 2 ![_, _]‖ ≤ 3 / 80
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![c₁ + s_u * u_loc 0 - c₁, u_loc 1]), norm_nonneg u_loc])
    (by change |11 / 8 - s_sig * ((1 / 512 : ℝ) * sc) * v.1 1 - 11 / 8| ≤ 1 / 64
        rw [show 11 / 8 - s_sig * ((1 / 512 : ℝ) * sc) * v.1 1 - 11 / 8 = -(s_sig * ((1 / 512 : ℝ) * sc) * v.1 1) by ring,
          abs_neg, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos (mul_pos (by norm_num) hsc.1)]
        nlinarith [hsc.1, hsc.2, abs_nonneg (v.1 1)])]
  congr 1; ext k; fin_cases k <;> (simp; try ring)

end Stage1A3Helpers

#print axioms s1bp_a3_frontChart_props
#print axioms s1bp_a3_exp_prop
#print axioms s1bp_a3_away_disj_push_inner
#print axioms s1bp_a3_germ_eval

end Poincare4DModern.Core
