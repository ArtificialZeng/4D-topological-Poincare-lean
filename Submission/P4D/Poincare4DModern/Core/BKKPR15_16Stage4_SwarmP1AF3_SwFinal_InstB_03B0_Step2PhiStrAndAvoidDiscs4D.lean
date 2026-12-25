/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C_PoleCeilingExport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Wide `Φ_str` & Same-Base Avoid-Disc Helpers (`SwFinal_InstB_03B0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03B0_Step2PhiStrAndAvoidDiscs4D`)

Compact (`≤ 20 KB`), zero-`SwFinal_99B`-import helper layer for `SwFinal_InstB_03B`:
1. `swFinalInstB03B_exists_widePhiStr_of_graphClamp`: builds `Φ_str : κ → SmoothEucDiffeo 4`
   matching `W_ext ∘ Φ_l ∘ (u, ρ • v)` identically on `closedBall (x₀ l).1 ((5/16) * δ₀ l) × closedBall 0 (1 + ε_post l)`
   without `S2BOwnBaseProbe.hForce_thin`.
2. `swFinalInstB03B_sameBase_avoidDiscs`: builds finite avoid-disc arrays covering `(x₀ l, r_x0 l)`
   and all same-base sibling poles `((swFinal03_z_p R j).1, 2 * ρ_cap j)` (`j ≠ i`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

section Step2PhiStrAndAvoidDiscs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **1. Wide `Φ_str` Matching `W.extMap ∘ Φ_l` on `closedBall x₀ ((5/16)*δ₀) × closedBall 0 (1 + ε_post)`**
without `S2BOwnBaseProbe.hForce_thin`. -/
theorem swFinalInstB03B_exists_widePhiStr_of_graphClamp
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ δ_far ε_post : Qv.Q.S.κ → ℝ)
    (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (hCorner : ∀ l : Qv.Q.S.κ,
      0 < δ₀ l ∧ δ_far l ≤ δ₀ l ∧ 0 < ε_post l ∧ ε_post l < 1 / 2 ∧
      ‖(x₀ l).1‖ + 4 * δ₀ l < Qv.Q.bandStart l ∧
      ContDiff ℝ ∞ (a_k l) ∧ (∀ v : Euc 2, ‖a_k l v - (x₀ l).1‖ ≤ δ₀ l / 4) ∧
      (∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8) ∧
      (∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
        (Φ_l l).toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + (a_k l v - (x₀ l).1), v))) :
    ∃ Φ_str : Qv.Q.S.κ → SmoothEucDiffeo 4,
      (∀ l z, euc4SndCLM ((Φ_str l).toEquiv z) = euc4SndCLM z) ∧
      (∀ l u v, ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4) →
        (Φ_str l).toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ l u v, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
        (Φ_str l).toEquiv (euc2ProdToEuc4 (u, v)) =
          euc2ProdToEuc4 (u + (a_k l ((S1.ρ l).1 • v) - (x₀ l).1), v)) ∧
      (∀ l u v, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
        (S1.B.base l).F (S1.ρ l) ((Φ_str l).toEquiv (euc2ProdToEuc4 (u, v))) =
          (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv (euc2ProdToEuc4 (u, (S1.ρ l).1 • v)))) := by
  have hEx (l : Qv.Q.S.κ) : ∃ Φ : SmoothEucDiffeo 4,
      (∀ z, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v, ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4) →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u v, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + (a_k l ((S1.ρ l).1 • v) - (x₀ l).1), v)) ∧
      (∀ u v, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
        (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) =
          (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv (euc2ProdToEuc4 (u, (S1.ρ l).1 • v)))) := by
    obtain ⟨hδ₀0, hδf_le, hεp0, hεp_lt, hx₀_band, ha_cd, ha_all, ha_tight, hΦl_eq⟩ := hCorner l
    let δ : ℝ := (7 / 8 : ℝ) * δ₀ l
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨c₁, hc₁0, hSh₁⟩ := s2b_exists_flat_graph_shear4D (a₀ := (x₀ l).1 0) (b₀ := (x₀ l).1 1)
      hδ_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 7 / 4)
    obtain ⟨c₀, hc₀0, hSh₀⟩ := s2b_exists_flat_graph_shear4D (a₀ := (x₀ l).1 1) (b₀ := (x₀ l).1 0)
      hδ_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 7 / 4)
    let c_max : ℝ := min (min c₀ c₁) (δ₀ l / 8)
    have hcmax0 : 0 < c_max := lt_min (lt_min hc₀0 hc₁0) (by positivity)
    let Δ : Euc 2 → Euc 2 := fun v => a_k l ((S1.ρ l).1 • v) - (x₀ l).1
    have hΔ_cd : ContDiff ℝ ∞ Δ := (ha_cd.comp (contDiff_id.const_smul (S1.ρ l).1)).sub contDiff_const
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((δ₀ l / 4) / c_max)
    let n_steps : ℕ := max 1 N
    have hn_pos : (0 : ℝ) < n_steps := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
    let δ_step : Euc 2 → Euc 2 := fun v => ((n_steps : ℝ)⁻¹) • Δ v
    have hδstep_bd : ∀ v : Euc 2, ‖δ_step v‖ ≤ c_max := fun v => by
      dsimp only [δ_step]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hNle : (δ₀ l / 4) / c_max < (n_steps : ℝ) := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_right 1 N)
      rw [div_lt_iff₀ hcmax0] at hNle
      exact (mul_le_mul_of_nonneg_left (ha_all ((S1.ρ l).1 • v)) (inv_nonneg.mpr hn_pos.le)).trans
        ((inv_mul_le_iff₀ hn_pos).mpr (by linarith))
    have hδ_def : δ = (7 / 8 : ℝ) * δ₀ l := rfl
    have hδstep_cd : ContDiff ℝ ∞ δ_step := hΔ_cd.const_smul ((n_steps : ℝ)⁻¹)
    have hΔ0_cd : ContDiff ℝ ∞ (fun v : Euc 2 => δ_step v 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hδstep_cd
    have hΔ1_cd : ContDiff ℝ ∞ (fun v : Euc 2 => δ_step v 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hδstep_cd
    obtain ⟨Sh₁, hSh1_fix, hSh1_out, hSh1_in⟩ := hSh₁ hΔ1_cd fun v _ =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (δ_step v) 1).trans (hδstep_bd v)).trans
        ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨Sh₀_sw, hSh0_fix, hSh0_out, hSh0_in⟩ := hSh₀ hΔ0_cd fun v _ =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (δ_step v) 0).trans (hδstep_bd v)).trans
        ((min_le_left _ _).trans (min_le_left _ _))
    let Sh₀ : SmoothEucDiffeo 4 := (s2bSwap01.trans Sh₀_sw).trans s2bSwap01
    let Φ₁ : SmoothEucDiffeo 4 := Sh₁.trans Sh₀
    have hSwap_snd (z : Euc4) : euc4SndCLM (s2bSwap01.toEquiv z) = euc4SndCLM z := by ext i; fin_cases i <;> rfl
    have hΦ1_snd (z : Euc4) : euc4SndCLM (Φ₁.toEquiv z) = euc4SndCLM z := by
      change euc4SndCLM (s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv (Sh₁.toEquiv z)))) = _
      rw [hSwap_snd, (hSh0_fix _).2, hSwap_snd, (hSh1_fix _).2]
    let Φ : SmoothEucDiffeo 4 := Φ₁.iterate n_steps
    have hΦ_snd (z : Euc4) : euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z := by
      dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
      induction n_steps with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', hΦ1_snd, ih]
    have hNotBox (u v : Euc 2) (hnot : ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4)) :
        ¬ (u 0 ∈ Set.Ioo ((x₀ l).1 0 - 3 * δ) ((x₀ l).1 0 + 3 * δ) ∧
           u 1 ∈ Set.Ioo ((x₀ l).1 1 - 3 * δ) ((x₀ l).1 1 + 3 * δ) ∧ ‖v‖ < 7 / 4) := fun ⟨h0, h1, hv⟩ => by
      apply hnot; refine ⟨?_, hv⟩; rw [Metric.mem_ball, dist_eq_norm]
      have h0' : |u 0 - (x₀ l).1 0| < (21 / 8 : ℝ) * δ₀ l := abs_lt.mpr ⟨by linarith [h0.1, hδ_def], by linarith [h0.2, hδ_def]⟩
      have h1' : |u 1 - (x₀ l).1 1| < (21 / 8 : ℝ) * δ₀ l := abs_lt.mpr ⟨by linarith [h1.1, hδ_def], by linarith [h1.2, hδ_def]⟩
      have hsq : ‖u - (x₀ l).1‖ ^ 2 = (u 0 - (x₀ l).1 0) ^ 2 + (u 1 - (x₀ l).1 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0sq : (u 0 - (x₀ l).1 0) ^ 2 < ((21 / 8 : ℝ) * δ₀ l) ^ 2 := by
        rw [← sq_abs]; nlinarith only [h0', abs_nonneg (u 0 - (x₀ l).1 0), hδ₀0]
      have h1sq : (u 1 - (x₀ l).1 1) ^ 2 < ((21 / 8 : ℝ) * δ₀ l) ^ 2 := by
        rw [← sq_abs]; nlinarith only [h1', abs_nonneg (u 1 - (x₀ l).1 1), hδ₀0]
      nlinarith only [hsq, h0sq, h1sq, hδ₀0, norm_nonneg (u - (x₀ l).1)]
    have hΦ1_out_ball : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4) →
        Φ₁.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hnot => by
      have h1 : Sh₁.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) :=
        hSh1_out _ fun ⟨ha, hb, hv⟩ => hNotBox u v hnot ⟨ha, hb, by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv⟩
      change s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv (Sh₁.toEquiv (euc2ProdToEuc4 (u, v))))) = _
      rw [h1]
      have h0 : Sh₀_sw.toEquiv (s2bSwap01.toEquiv (euc2ProdToEuc4 (u, v))) = s2bSwap01.toEquiv (euc2ProdToEuc4 (u, v)) :=
        hSh0_out _ fun ⟨hb, ha, hv⟩ => by
          have hv' : ‖v‖ < 7 / 4 := by rw [hSwap_snd] at hv; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
          exact hNotBox u v hnot ⟨ha, hb, hv'⟩
      rw [h0]; ext i; fin_cases i <;> rfl
    have hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4) →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hnot => by
      dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
      induction n_steps with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih]; exact hΦ1_out_ball u v hnot
    have hΦ1_in : ∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ₀ l → ‖v‖ ≤ 3 / 2 →
        Φ₁.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + δ_step v, v) := fun u v hu hv => by
      have hu0 : |u 0 - (x₀ l).1 0| ≤ (5 / 8 : ℝ) * δ₀ l := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (u - (x₀ l).1) 0).trans hu
      have hu1 : |u 1 - (x₀ l).1 1| ≤ (5 / 8 : ℝ) * δ₀ l := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (u - (x₀ l).1) 1).trans hu
      have hz1_0 : (euc2ProdToEuc4 (u, v)) 0 ∈ Set.Icc ((x₀ l).1 0 - δ) ((x₀ l).1 0 + δ) := by
        change u 0 ∈ _; rcases abs_le.mp hu0 with ⟨h1, h2⟩; exact ⟨by linarith [hδ_def], by linarith [hδ_def]⟩
      have hz1_1 : (euc2ProdToEuc4 (u, v)) 1 ∈ Set.Icc ((x₀ l).1 1 - δ) ((x₀ l).1 1 + δ) := by
        change u 1 ∈ _; rcases abs_le.mp hu1 with ⟨h1, h2⟩; exact ⟨by linarith [hδ_def], by linarith [hδ_def]⟩
      have hvsnd : ‖euc4SndCLM (euc2ProdToEuc4 (u, v))‖ ≤ 3 / 2 := by
        simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
      have hSh1_c1 := hSh1_in (euc2ProdToEuc4 (u, v)) hz1_0 hz1_1 hvsnd
      have hSh1_c0 := (hSh1_fix (euc2ProdToEuc4 (u, v))).1
      have hSh1_snd := (hSh1_fix (euc2ProdToEuc4 (u, v))).2
      have hds1 : |δ_step v 1| ≤ δ₀ l / 8 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (δ_step v) 1).trans (hδstep_bd v)).trans (min_le_right _ _)
      let w : Euc4 := s2bSwap01.toEquiv (Sh₁.toEquiv (euc2ProdToEuc4 (u, v)))
      have hw0 : w 0 = u 1 + δ_step v 1 := by
        change Sh₁.toEquiv (euc2ProdToEuc4 (u, v)) 1 = _
        rw [hSh1_c1]; change u 1 + δ_step (euc4SndCLM (euc2ProdToEuc4 (u, v))) 1 = _
        rw [show euc4SndCLM (euc2ProdToEuc4 (u, v)) = v from by ext j; fin_cases j <;> rfl]
      have hw1 : w 1 = u 0 := by
        change Sh₁.toEquiv (euc2ProdToEuc4 (u, v)) 0 = _; rw [hSh1_c0]; rfl
      have hwsnd : euc4SndCLM w = v := by
        dsimp only [w]; rw [hSwap_snd, hSh1_snd]; ext j; fin_cases j <;> rfl
      have hw0_in : w 0 ∈ Set.Icc ((x₀ l).1 1 - δ) ((x₀ l).1 1 + δ) := by
        rw [hw0]; rcases abs_le.mp hu1 with ⟨h1, h2⟩; rcases abs_le.mp hds1 with ⟨d1, d2⟩
        exact ⟨by linarith [hδ_def], by linarith [hδ_def]⟩
      have hw1_in : w 1 ∈ Set.Icc ((x₀ l).1 0 - δ) ((x₀ l).1 0 + δ) := by
        rw [hw1]; rcases abs_le.mp hu0 with ⟨h1, h2⟩; exact ⟨by linarith [hδ_def], by linarith [hδ_def]⟩
      have hSh0_c1 := hSh0_in w hw0_in hw1_in (by rw [hwsnd]; exact hv)
      have hSh0_c0 := (hSh0_fix w).1
      have hSh0_snd := (hSh0_fix w).2
      change s2bSwap01.toEquiv (Sh₀_sw.toEquiv w) = euc2ProdToEuc4 (u + δ_step v, v)
      ext i; fin_cases i
      · change Sh₀_sw.toEquiv w 1 = u 0 + δ_step v 0; rw [hSh0_c1, hw1, hwsnd]
      · change Sh₀_sw.toEquiv w 0 = u 1 + δ_step v 1; rw [hSh0_c0, hw0]
      · have h2 := congrArg (fun x : Euc 2 => x 0) (hSh0_snd.trans hwsnd); exact h2
      · have h3 := congrArg (fun x : Euc 2 => x 1) (hSh0_snd.trans hwsnd); exact h3
    have hΦ_exact : ∀ u v : Euc 2, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + Δ v, v) := fun u v hu hv => by
      have hu_d : ‖u - (x₀ l).1‖ ≤ (1 / 2 : ℝ) * δ₀ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hρv : ‖(S1.ρ l).1 • v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 := by
        rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le, mul_comm]; exact mul_le_mul_of_nonneg_right hv (S1.ρ l).2.1.le
      have hΔ_bd : ‖Δ v‖ ≤ δ₀ l / 8 := (ha_tight _ hρv).trans (by linarith)
      have hv32 : ‖v‖ ≤ 3 / 2 := by linarith
      have hstep (m : ℕ) (hm : m ≤ n_steps) :
          Φ₁.toEquiv^[m] (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + ((m : ℝ) / (n_steps : ℝ)) • Δ v, v) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
          let u_m : Euc 2 := u + ((m : ℝ) / (n_steps : ℝ)) • Δ v
          have hm_le : (m : ℝ) / (n_steps : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
          have hm_nn : 0 ≤ (m : ℝ) / (n_steps : ℝ) := by positivity
          have hum_dist : ‖u_m - (x₀ l).1‖ ≤ (5 / 8 : ℝ) * δ₀ l := by
            have htri := norm_add_le (u - (x₀ l).1) (((m : ℝ) / (n_steps : ℝ)) • Δ v)
            rw [show (u - (x₀ l).1) + ((m : ℝ) / (n_steps : ℝ)) • Δ v = u_m - (x₀ l).1 by dsimp only [u_m]; module,
              norm_smul, Real.norm_of_nonneg hm_nn] at htri
            nlinarith only [htri, hu_d, hm_nn, hm_le, hΔ_bd, norm_nonneg (Δ v), hδ₀0]
          rw [hΦ1_in u_m v hum_dist hv32]; congr 1; refine Prod.ext ?_ rfl
          dsimp only [u_m, δ_step]; rw [add_assoc, ← add_smul, Nat.cast_succ, add_div, div_eq_mul_inv, one_div]
      have hfin := hstep n_steps le_rfl
      rw [div_self hn_pos.ne', one_smul] at hfin
      dsimp only [Φ]; rwa [SmoothEucDiffeo.iterate_apply]
    refine ⟨Φ, hΦ_snd, hΦ_out, hΦ_exact, fun u v hu hv => ?_⟩
    rw [hΦ_exact u v hu hv]
    have hu_d : ‖u - (x₀ l).1‖ ≤ (1 / 2 : ℝ) * δ₀ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hρv : ‖(S1.ρ l).1 • v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 := by
      rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le, mul_comm]; exact mul_le_mul_of_nonneg_right hv (S1.ρ l).2.1.le
    have hu'_a : ‖u + Δ v‖ ≤ S1.B.a l := by
      have ht1 := norm_add_le (u - (x₀ l).1) (x₀ l).1; rw [sub_add_cancel] at ht1
      have ht2 := norm_add_le u (Δ v)
      linarith [ht1, ht2, hu_d, ha_all ((S1.ρ l).1 • v), hx₀_band, (S1.B.a_room l).1, hδ₀0]
    change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u + Δ v, v))) = _
    rw [preparedThinMap_product_eq_v3,
      thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by linarith),
      hΦl_eq u ((S1.ρ l).1 • v) (by linarith) hρv]
  choose Φ_str h1 h2 h3 h4 using hEx
  exact ⟨Φ_str, h1, h2, h3, h4⟩

/-- **2. Same-Base Finite Avoid-Disc Arrays (`(x₀ l, r_x0 l)` + all same-base sibling `(z_p j, 2 * ρ_cap j)`)**. -/
theorem swFinalInstB03B_sameBase_avoidDiscs
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ δ_far : Qv.Q.S.κ → ℝ) (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hBase : ∀ l : Qv.Q.S.κ, 0 < δ₀ l ∧ δ_far l ≤ δ₀ l ∧
      ‖(x₀ l).1‖ + 4 * δ₀ l < Qv.Q.bandStart l ∧
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m + 4 * δ₀ l < ‖(x₀ l).1 - (S1.C l).u m‖))
    (hSlot : ∀ i : Bool × S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel i.2
      0 < ρ_cap i ∧ ρ_cap i ≤ δ_far l / 16 ∧
      ‖(swFinal03_z_p R i).1 - (x₀ l).1‖ < δ_far l / 4 ∧
      2 * ρ_cap i < ‖(swFinal03_z_p R i).1 - (x₀ l).1‖)
    (hZp_pw : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      cdxAstra25_partnerBase Sel j.2 = cdxAstra25_partnerBase Sel i.2 →
      2 * ρ_cap i + 2 * ρ_cap j < ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    ∃ (n_av : J → ℕ) (u_av : ∀ i, Fin (n_av i) → Euc 2) (r_av : ∀ i, Fin (n_av i) → ℝ),
      (∀ i a, 0 < r_av i a) ∧
      (∀ i a, ‖u_av i a‖ + r_av i a < 1 / 2) ∧
      (∀ i, Pairwise fun a b : Fin (n_av i) => r_av i a + r_av i b < ‖u_av i a - u_av i b‖) ∧
      (∀ i (m : Fin (S1.C (torOf i).1).g) (a : Fin (n_av i)),
        (S1.δ (torOf i).1).1 m + r_av i a < ‖(S1.C (torOf i).1).u m - u_av i a‖) ∧
      (∀ i, ∀ u ∈ Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i),
        ‖u‖ < 1 / 2 ∧
        (∀ m : Fin (S1.C (torOf i).1).g, (S1.δ (torOf i).1).1 m < ‖u - (S1.C (torOf i).1).u m‖) ∧
        (∀ a : Fin (n_av i), r_av i a < ‖u - u_av i a‖)) ∧
      (∀ i, ∃ a₀ : Fin (n_av i), u_av i a₀ = (x₀ (torOf i).1).1 ∧ 0 < r_av i a₀) ∧
      (∀ i j : J, j ≠ i → cdxAstra25_partnerBase Sel j.2 = cdxAstra25_partnerBase Sel i.2 →
        ∃ a : Fin (n_av i), u_av i a = (swFinal03_z_p R j).1 ∧ r_av i a = 2 * ρ_cap j) := by
  classical
  intro J torOf
  have hBaseEq (i : J) : cdxAstra25_partnerBase Sel i.2 = (torOf i).1 := by
    dsimp only [cdxAstra25_partnerBase, torOf]
    rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  have hFibFin (l : Qv.Q.S.κ) : {j : J | cdxAstra25_partnerBase Sel j.2 = l}.Finite :=
    (Set.finite_univ.prod (partnerBase_finite Sel l)).subset fun j hj => ⟨trivial, hj⟩
  have hPer (i : J) :
      ∃ (n : ℕ) (u_a : Fin n → Euc 2) (r_a : Fin n → ℝ),
        (∀ a, 0 < r_a a) ∧ (∀ a, ‖u_a a‖ + r_a a < 1 / 2) ∧
        (Pairwise fun a b : Fin n => r_a a + r_a b < ‖u_a a - u_a b‖) ∧
        (∀ (m : Fin (S1.C (torOf i).1).g) (a : Fin n),
          (S1.δ (torOf i).1).1 m + r_a a < ‖(S1.C (torOf i).1).u m - u_a a‖) ∧
        (∀ u ∈ Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i),
          ‖u‖ < 1 / 2 ∧
          (∀ m : Fin (S1.C (torOf i).1).g, (S1.δ (torOf i).1).1 m < ‖u - (S1.C (torOf i).1).u m‖) ∧
          (∀ a : Fin n, r_a a < ‖u - u_a a‖)) ∧
        (∃ a₀ : Fin n, u_a a₀ = (x₀ (torOf i).1).1 ∧ 0 < r_a a₀) ∧
        (∀ j : J, j ≠ i → cdxAstra25_partnerBase Sel j.2 = cdxAstra25_partnerBase Sel i.2 →
          ∃ a : Fin n, u_a a = (swFinal03_z_p R j).1 ∧ r_a a = 2 * ρ_cap j) := by
    let l := (torOf i).1
    have hli : cdxAstra25_partnerBase Sel i.2 = l := hBaseEq i
    obtain ⟨hδ₀0, hδf_le, hx₀_band, hx₀_punc⟩ := hBase l
    let Sib : Set J := {j : J | cdxAstra25_partnerBase Sel j.2 = l ∧ j ≠ i}
    have hSib_fin : Sib.Finite := (hFibFin l).subset fun _ h => h.1
    let F_all : Finset J := (hFibFin l).toFinset
    have hi_mem : i ∈ F_all := (hFibFin l).mem_toFinset.mpr hli
    have hGap_pos (j : J) (hj : j ∈ F_all) : 0 < ‖(swFinal03_z_p R j).1 - (x₀ l).1‖ - 2 * ρ_cap j := by
      have hlj : cdxAstra25_partnerBase Sel j.2 = l := (hFibFin l).mem_toFinset.mp hj
      have hs := hSlot j; dsimp only at hs; rw [hlj] at hs; linarith [hs.2.2.2]
    let g_min : ℝ := F_all.inf' ⟨i, hi_mem⟩ fun j => ‖(swFinal03_z_p R j).1 - (x₀ l).1‖ - 2 * ρ_cap j
    have hgmin0 : 0 < g_min := (Finset.lt_inf'_iff ⟨i, hi_mem⟩).mpr hGap_pos
    let r_x0 : ℝ := min (δ₀ l / 4) (g_min / 2)
    have hrx0_pos : 0 < r_x0 := lt_min (by positivity) (half_pos hgmin0)
    have hrx0_le_d : r_x0 ≤ δ₀ l / 4 := min_le_left _ _
    have hrx0_lt_gap (j : J) (hlj : cdxAstra25_partnerBase Sel j.2 = l) :
        r_x0 + 2 * ρ_cap j < ‖(swFinal03_z_p R j).1 - (x₀ l).1‖ := by
      have h1 : g_min ≤ ‖(swFinal03_z_p R j).1 - (x₀ l).1‖ - 2 * ρ_cap j :=
        Finset.inf'_le _ ((hFibFin l).mem_toFinset.mpr hlj)
      have h2 : r_x0 ≤ g_min / 2 := min_le_right _ _
      linarith
    have hF_sib : Fintype ↑Sib := hSib_fin.fintype
    let eqv : Fin (Fintype.card ↑Sib) ≃ ↑Sib := (Fintype.equivFin ↑Sib).symm
    let u_a : Fin (Fintype.card ↑Sib + 1) → Euc 2 := Fin.cons (x₀ l).1 fun a => (swFinal03_z_p R (eqv a).1).1
    let r_a : Fin (Fintype.card ↑Sib + 1) → ℝ := Fin.cons r_x0 fun a => 2 * ρ_cap (eqv a).1
    have hZp_close (j : J) (hlj : cdxAstra25_partnerBase Sel j.2 = l) :
        ‖(swFinal03_z_p R j).1 - (x₀ l).1‖ + 2 * ρ_cap j < (3 / 8 : ℝ) * δ₀ l := by
      have hs := hSlot j; dsimp only at hs; rw [hlj] at hs; linarith [hs.2.1, hs.2.2.1, hδf_le]
    refine ⟨Fintype.card ↑Sib + 1, u_a, r_a, ?_, ?_, ?_, ?_, ?_, ⟨0, rfl, hrx0_pos⟩, ?_⟩
    · refine Fin.cases hrx0_pos fun a => ?_
      have hs := hSlot (eqv a).1; simp only [r_a, Fin.cons_succ]; linarith [hs.1]
    · refine Fin.cases (by simp only [u_a, r_a, Fin.cons_zero]; linarith [Qv.Q.bandStart_lt_half l]) fun a => ?_
      simp only [u_a, r_a, Fin.cons_succ]
      have ht := norm_add_le ((swFinal03_z_p R (eqv a).1).1 - (x₀ l).1) (x₀ l).1; rw [sub_add_cancel] at ht
      linarith [hZp_close (eqv a).1 (eqv a).2.1, Qv.Q.bandStart_lt_half l]
    · intro a b; revert b
      refine Fin.cases ?_ (fun p => ?_) a
      · refine Fin.cases (fun h => absurd rfl h) (fun q _ => ?_)
        simp only [u_a, r_a, Fin.cons_zero, Fin.cons_succ]; rw [norm_sub_rev]
        exact hrx0_lt_gap (eqv q).1 (eqv q).2.1
      · refine Fin.cases (fun _ => ?_) (fun q hab => ?_)
        · simp only [u_a, r_a, Fin.cons_zero, Fin.cons_succ]; rw [add_comm]
          exact hrx0_lt_gap (eqv p).1 (eqv p).2.1
        · simp only [u_a, r_a, Fin.cons_succ]
          have hne : (eqv p).1 ≠ (eqv q).1 := fun h => hab (congrArg Fin.succ (eqv.injective (Subtype.ext h)))
          rw [add_comm, norm_sub_rev]
          exact hZp_pw (eqv q).1 (eqv p).1 hne ((eqv p).2.1.trans (eqv q).2.1.symm)
    · intro m; refine Fin.cases ?_ fun a => ?_
      · simp only [u_a, r_a, Fin.cons_zero]; rw [norm_sub_rev]; linarith [hx₀_punc m]
      · simp only [u_a, r_a, Fin.cons_succ]
        have ht := norm_add_le ((x₀ l).1 - (swFinal03_z_p R (eqv a).1).1) ((swFinal03_z_p R (eqv a).1).1 - (S1.C l).u m)
        rw [sub_add_sub_cancel, norm_sub_rev (x₀ l).1 (swFinal03_z_p R (eqv a).1).1,
          norm_sub_rev (swFinal03_z_p R (eqv a).1).1 ((S1.C l).u m)] at ht
        linarith [hx₀_punc m, hZp_close (eqv a).1 (eqv a).2.1]
    · intro u hu
      have hud : ‖u - (swFinal03_z_p R i).1‖ ≤ 2 * ρ_cap i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hi_sl := hSlot i; dsimp only at hi_sl; rw [hli] at hi_sl
      have hux0 : ‖u - (x₀ l).1‖ < (3 / 8 : ℝ) * δ₀ l := by
        have ht := norm_add_le (u - (swFinal03_z_p R i).1) ((swFinal03_z_p R i).1 - (x₀ l).1)
        rw [sub_add_sub_cancel] at ht; linarith [hi_sl.2.1, hi_sl.2.2.1, hδf_le]
      refine ⟨?_, fun m => ?_, Fin.cases ?_ fun a => ?_⟩
      · have ht := norm_add_le (u - (x₀ l).1) (x₀ l).1; rw [sub_add_cancel] at ht
        linarith [Qv.Q.bandStart_lt_half l]
      · have ht := norm_add_le ((x₀ l).1 - u) (u - (S1.C l).u m)
        rw [sub_add_sub_cancel, norm_sub_rev (x₀ l).1 u] at ht; linarith [hx₀_punc m]
      · simp only [u_a, r_a, Fin.cons_zero]
        have ht := norm_add_le ((swFinal03_z_p R i).1 - u) (u - (x₀ l).1)
        rw [sub_add_sub_cancel, norm_sub_rev (swFinal03_z_p R i).1 u] at ht
        linarith [hrx0_lt_gap i hli, hi_sl.1]
      · simp only [u_a, r_a, Fin.cons_succ]
        have ht := norm_add_le ((swFinal03_z_p R i).1 - u) (u - (swFinal03_z_p R (eqv a).1).1)
        rw [sub_add_sub_cancel, norm_sub_rev (swFinal03_z_p R i).1 u] at ht
        have hpw := hZp_pw i (eqv a).1 (eqv a).2.2 ((eqv a).2.1.trans hli.symm)
        linarith [hi_sl.1]
    · intro j hjne hlj
      have hmem : j ∈ Sib := ⟨hlj.trans hli, hjne⟩
      refine ⟨(eqv.symm ⟨j, hmem⟩).succ, ?_, ?_⟩ <;> simp [u_a, r_a]
  choose n_av u_av r_av h1 h2 h3 h4 h5 h6 h7 using hPer
  exact ⟨n_av, u_av, r_av, h1, h2, h3, h4, h5, h6, h7⟩

end Step2PhiStrAndAvoidDiscs

#print axioms swFinalInstB03B_exists_widePhiStr_of_graphClamp
#print axioms swFinalInstB03B_sameBase_avoidDiscs

end Poincare4DModern.Core
