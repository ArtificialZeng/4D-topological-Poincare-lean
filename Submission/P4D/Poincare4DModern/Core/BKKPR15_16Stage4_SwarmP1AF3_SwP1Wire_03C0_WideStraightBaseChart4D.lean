/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B1_OpenTorSeamAndGeneralAngleBridge4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Wide Graph-Straightened Base Chart & Avoid-Disc Half-Disc (`SwP1Wire_03C0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C0_WideStraightBaseChart4D`)

Compact (`≤ 24 KB`) base layer of the `SwP1Wire_03C` upgrade (`#521` Catch #1 / `#524`):
- `swP1Wire03C0WhitneyStraightMap` (`W_str`): pure `Qv`-only graph-straightened Whitney map
  `(u', v) ↦ W.extMap (u' + (own.a_k k v - (own.x₀ k).1), v)`.
- `swP1Wire03C0RetHalfAvoid`: retained half-disc in `Φ_B ∘ Φ_str` coordinates excluding `closedBall u_av r_av`.
- `swP1Wire03C0_exists_wideStraightenedBaseChart`: normal-preserving `SmoothEucDiffeo 4` `Φ_wide`
  supported in `ball (own.x₀ k).1 ((15/4)*δ₀) × ball 0 (7/4)` matching `W_str (u, (S1.ρ k).1 • v)`
  point-for-point on `closedBall (own.x₀ k).1 ((3/16)*δ₀) × closedBall 0 (3/2)` and straightening
  `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` to `{u = (own.x₀ k).1}` on `{‖u‖ ≤ 1, ‖v‖ ≤ 1 + 2 * ε_max}`.
- `swP1Wire03C0_wideStraight_retHalfAvoid_clear_allNeckSlab`: clears `⋃ m, exactNeckAndSlab Qv m` for any `r_av > 0`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private s2b_ownNeckSlab_isClosed from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

section WideStraightBaseChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Pure `Qv`-only graph-straightened Whitney map `W_str k (u', v) = W.extMap (u' + (a_k v - x₀), v)`. -/
def swP1Wire03C0WhitneyStraightMap
    {η : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv' : P1APreparedStage3Output_v5 η P'} {hLift' : SwarmCliffordModelLiftEq_v5 Qv'}
    (own : S2BOwnBaseProbe Qv' hLift') (k : Qv'.Q.S.κ) : Euc4 → M :=
  fun z => (Qv'.Q.S.whitney k).extMap (euc2ProdToEuc4
    ((euc4ToEuc2Prod z).1 + (own.a_k k (euc4ToEuc2Prod z).2 - (own.x₀ k).1),
     (euc4ToEuc2Prod z).2))

/-- Retained base half-disc in `Φ_B ∘ Φ_str` coordinates excluding `⋃ a, closedBall (u_av a) (r_av a)`. -/
def swP1Wire03C0RetHalfAvoid
    {n_av : ℕ} (Φ_str : SmoothEucDiffeo 4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ) : Set M :=
  (S1.B.base k).F (S1.ρ k) '' (Φ_str.toEquiv '' (euc2ProdToEuc4 ''
    ({u : Euc 2 | ‖u‖ < 1 / 2 ∧
        (∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖) ∧
        (∀ a : Fin n_av, r_av a < ‖u - u_av a‖)} ×ˢ ClosedD2)))

/-- Normal-preserving `Φ_str` supported in `ball u_fix r_fix × ball 0 (7/4)` keeps `RetHalfAvoid ⊆ RetHalf`. -/
lemma swP1Wire03C0_retHalfAvoid_subset_retHalf
    {n_av : ℕ} (Φ_str : SmoothEucDiffeo 4) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ) (u_fix : Euc 2) {r_fix : ℝ}
    (hufix_half : ‖u_fix‖ + r_fix < 1 / 2)
    (hufix_punc : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m + r_fix < ‖u_fix - (S1.C k).u m‖)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) →
      Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) :
    swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av ⊆
      (S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2)) := by
  rintro _ ⟨_, ⟨_, ⟨⟨u, v⟩, ⟨⟨hu_half, hu_ret, _⟩, hv⟩, rfl⟩, rfl⟩, rfl⟩
  by_cases hub : u ∈ Metric.ball u_fix r_fix
  · let u' : Euc 2 := euc4FstCLM (Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))
    have hEq : Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))]
      change euc2ProdToEuc4 (u', euc4SndCLM (Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))) = _
      rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu'_ball : u' ∈ Metric.ball u_fix r_fix := by
      by_contra hout
      have hfix := hΦ_out u' v fun h => hout h.1
      have huu' : u = u' := by
        have := congrArg euc4FstCLM (Φ_str.toEquiv.injective (hEq.trans hfix.symm))
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      exact hout (huu' ▸ hub)
    have hd : ‖u' - u_fix‖ < r_fix := by simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball
    refine ⟨euc2ProdToEuc4 (u', v), ⟨(u', v), ⟨⟨?_, fun m => ?_⟩, hv⟩, rfl⟩, by rw [hEq]⟩
    · have htri := norm_add_le (u' - u_fix) u_fix; rw [sub_add_cancel] at htri; linarith
    · have htri := norm_add_le (u_fix - u') (u' - (S1.C k).u m)
      rw [sub_add_sub_cancel, norm_sub_rev u_fix u'] at htri
      linarith [hufix_punc m]
  · rw [hΦ_out u v fun h => hub h.1]
    exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨hu_half, hu_ret⟩, hv⟩, rfl⟩, rfl⟩

/-- **Wide Graph-Straightened Base Chart (`swP1Wire03C0_exists_wideStraightenedBaseChart`)**:
Matches `swP1Wire03C0WhitneyStraightMap own k (u, (S1.ρ k).1 • v)` identically on
`closedBall (own.x₀ k).1 ((3/16)*δ₀) × closedBall 0 (3/2)` and straightens `exactNeckAndSlab Qv k`
to `{u = (own.x₀ k).1}` on `{‖u‖ ≤ 1, ‖v‖ ≤ 1 + 2 * ε_max}`. -/
theorem swP1Wire03C0_exists_wideStraightenedBaseChart
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) own.Z_own_probe)
    (k : Qv.Q.S.κ) :
    let x₀ := own.x₀ k
    let δ₀ := own.δ₀ k
    ∃ (Φ_wide : SmoothEucDiffeo 4) (ε_max : ℝ),
      0 < ε_max ∧ ε_max ≤ 1 / 4 ∧
      (∀ z : Euc4, euc4SndCLM (Φ_wide.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, ¬ (u ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀) ∧ ‖v‖ < 7 / 4) →
        Φ_wide.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u v : Euc 2, u ∈ Metric.closedBall x₀.1 ((3 / 16 : ℝ) * δ₀) → ‖v‖ ≤ 3 / 2 →
        Φ_wide.toEquiv (euc2ProdToEuc4 (u, v)) =
          euc2ProdToEuc4 (u + (own.a_k k ((S1.ρ k).1 • v) - x₀.1), v)) ∧
      (∀ u v : Euc 2, u ∈ Metric.closedBall x₀.1 ((3 / 16 : ℝ) * δ₀) → ‖v‖ ≤ 3 / 2 →
        (S1.B.base k).F (S1.ρ k) (Φ_wide.toEquiv (euc2ProdToEuc4 (u, v))) =
          swP1Wire03C0WhitneyStraightMap own k (euc2ProdToEuc4 (u, (S1.ρ k).1 • v))) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
        ((S1.B.base k).F (S1.ρ k) (Φ_wide.toEquiv (euc2ProdToEuc4 (u, v))) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = x₀.1)) := by
  intro x₀ δ₀
  let r₁ := own.r₁ k
  let ρ_own := own.ρ_own k
  let a_k := own.a_k k
  have hδ₀0 : 0 < δ₀ := own.hδ₀_pos k
  have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  have hThin_r1 : thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * r₁) < ρ_own :=
    own.hForce_thin S1 hOwn k
  have hρk_lt : (S1.ρ k).1 < ρ_own := lt_of_le_of_lt (thinNormalScale_bounds hρ1 _).1 hThin_r1
  obtain ⟨c_max, hcmax0, hMk⟩ := s2b_exists_2d_graph_shear4D x₀.1
    (δ := (7 / 8 : ℝ) * δ₀) (R_mid := 3 / 2) (R_out := 7 / 4) (by positivity) (by norm_num) (by norm_num)
  let Δ : Euc 2 → Euc 2 := fun v => a_k ((S1.ρ k).1 • v) - x₀.1
  have hΔ_cd : ContDiff ℝ ∞ Δ := ((own.ha_cd k).comp (contDiff_id.const_smul (S1.ρ k).1)).sub contDiff_const
  have hΔ_bd_all (v : Euc 2) : ‖Δ v‖ ≤ δ₀ / 4 := own.ha_bd k ((S1.ρ k).1 • v)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((δ₀ / 4) / c_max)
  let n_steps : ℕ := max 1 N
  have hn_pos : (0 : ℝ) < n_steps := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
  let δ_step : Euc 2 → Euc 2 := fun v => ((n_steps : ℝ)⁻¹) • Δ v
  have hδstep_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → ‖δ_step v‖ ≤ c_max := fun v _ => by
    dsimp only [δ_step]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hNle : (δ₀ / 4) / c_max < (n_steps : ℝ) := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_right 1 N)
    rw [div_lt_iff₀ hcmax0] at hNle
    exact (mul_le_mul_of_nonneg_left (hΔ_bd_all v) (inv_nonneg.mpr hn_pos.le)).trans
      ((inv_mul_le_iff₀ hn_pos).mpr (by linarith))
  obtain ⟨Φ₁, hΦ1_snd, hΦ1_out, hΦ1_in⟩ := hMk (hΔ_cd.const_smul ((n_steps : ℝ)⁻¹)) hδstep_bd
  let Φ : SmoothEucDiffeo 4 := Φ₁.iterate n_steps
  have hΦ_snd (z : Euc4) : euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z := by
    dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
    induction n_steps with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hΦ1_snd, ih]
  have hΦ1_out_ball : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀) ∧ ‖v‖ < 7 / 4) →
      Φ₁.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hnot => by
    apply hΦ1_out; intro ⟨h0, h1, hv⟩
    change u 0 ∈ Set.Ioo (x₀.1 0 - 3 * ((7 / 8 : ℝ) * δ₀)) (x₀.1 0 + 3 * ((7 / 8 : ℝ) * δ₀)) at h0
    change u 1 ∈ Set.Ioo (x₀.1 1 - 3 * ((7 / 8 : ℝ) * δ₀)) (x₀.1 1 + 3 * ((7 / 8 : ℝ) * δ₀)) at h1
    apply hnot; refine ⟨?_, by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h0' : |u 0 - x₀.1 0| < (21 / 8 : ℝ) * δ₀ := abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have h1' : |u 1 - x₀.1 1| < (21 / 8 : ℝ) * δ₀ := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hsq : ‖u - x₀.1‖ ^ 2 = (u 0 - x₀.1 0) ^ 2 + (u 1 - x₀.1 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0sq : (u 0 - x₀.1 0) ^ 2 < ((21 / 8 : ℝ) * δ₀) ^ 2 := by
      rw [← sq_abs]; nlinarith only [h0', abs_nonneg (u 0 - x₀.1 0), hδ₀0]
    have h1sq : (u 1 - x₀.1 1) ^ 2 < ((21 / 8 : ℝ) * δ₀) ^ 2 := by
      rw [← sq_abs]; nlinarith only [h1', abs_nonneg (u 1 - x₀.1 1), hδ₀0]
    nlinarith only [hsq, h0sq, h1sq, hδ₀0, norm_nonneg (u - x₀.1)]
  have hΦ_out_ball : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀) ∧ ‖v‖ < 7 / 4) →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hnot => by
    dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
    induction n_steps with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; exact hΦ1_out_ball u v hnot
  have hΦ_exact : ∀ u v : Euc 2, u ∈ Metric.closedBall x₀.1 ((3 / 16 : ℝ) * δ₀) → ‖v‖ ≤ 3 / 2 →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + Δ v, v) := fun u v hu hv => by
    have hu_d : ‖u - x₀.1‖ ≤ (3 / 16 : ℝ) * δ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hstep (m : ℕ) (hm : m ≤ n_steps) :
        Φ₁.toEquiv^[m] (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + ((m : ℝ) / (n_steps : ℝ)) • Δ v, v) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
        let u_m : Euc 2 := u + ((m : ℝ) / (n_steps : ℝ)) • Δ v
        have hm_le : (m : ℝ) / (n_steps : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
        have hm_nn : 0 ≤ (m : ℝ) / (n_steps : ℝ) := by positivity
        have hum_dist : ‖u_m - x₀.1‖ ≤ (7 / 16 : ℝ) * δ₀ := by
          have htri := norm_add_le (u - x₀.1) (((m : ℝ) / (n_steps : ℝ)) • Δ v)
          rw [show (u - x₀.1) + ((m : ℝ) / (n_steps : ℝ)) • Δ v = u_m - x₀.1 by dsimp only [u_m]; module,
            norm_smul, Real.norm_of_nonneg hm_nn] at htri
          nlinarith only [htri, hu_d, hm_nn, hm_le, hΔ_bd_all v, norm_nonneg (Δ v), hδ₀0]
        have hu0 : u_m 0 ∈ Set.Icc (x₀.1 0 - (7 / 8 : ℝ) * δ₀ / 2) (x₀.1 0 + (7 / 8 : ℝ) * δ₀ / 2) := by
          have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u_m - x₀.1) 0).trans hum_dist
          simp only [PiLp.sub_apply] at h; rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        have hu1 : u_m 1 ∈ Set.Icc (x₀.1 1 - (7 / 8 : ℝ) * δ₀ / 2) (x₀.1 1 + (7 / 8 : ℝ) * δ₀ / 2) := by
          have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u_m - x₀.1) 1).trans hum_dist
          simp only [PiLp.sub_apply] at h; rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        rw [hΦ1_in u_m v hu0 hu1 hv]; congr 1; refine Prod.ext ?_ rfl
        dsimp only [u_m, δ_step]; rw [add_assoc, ← add_smul, Nat.cast_succ, add_div, div_eq_mul_inv, one_div]
    have hfin := hstep n_steps le_rfl
    rw [div_self hn_pos.ne', one_smul] at hfin
    dsimp only [Φ]; rwa [SmoothEucDiffeo.iterate_apply]
  have hΦ_Wstr : ∀ u v : Euc 2, u ∈ Metric.closedBall x₀.1 ((3 / 16 : ℝ) * δ₀) → ‖v‖ ≤ 3 / 2 →
      (S1.B.base k).F (S1.ρ k) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) =
        swP1Wire03C0WhitneyStraightMap own k (euc2ProdToEuc4 (u, (S1.ρ k).1 • v)) := fun u v hu hv => by
    rw [hΦ_exact u v hu hv]
    have hu_d : ‖u - x₀.1‖ ≤ (3 / 16 : ℝ) * δ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu'_a : ‖u + Δ v‖ ≤ S1.B.a k := by
      have ht1 := norm_add_le (u - x₀.1) x₀.1; rw [sub_add_cancel] at ht1
      have ht2 := norm_add_le u (Δ v)
      linarith [ht1, ht2, hu_d, hΔ_bd_all v, own.hx₀_band k, (S1.B.a_room k).1, hδ₀0]
    change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u + Δ v, v))) = _
    rw [preparedThinMap_product_eq_v3,
      thinNormalScale_eq_rho (by linarith [(S1.B.a_room k).2]) (by linarith)]
    simp [swP1Wire03C0WhitneyStraightMap, euc4ToEuc2Prod_euc2ProdToEuc4, Δ, a_k, x₀]
  let K_outer : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKout_cpt : IsCompact K_outer :=
    (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2).prod
      (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKout_sub : K_outer ⊆ ((S1.B.base k).F (S1.ρ k)) ⁻¹' (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu_ge, hu_le⟩, hv⟩, rfl⟩ hmem
    let s : ℝ := thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * ‖u‖)
    have hs0 : 0 ≤ s := le_trans (S1.ρ k).2.1.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩,
      ⟨s • v, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v])⟩)
    have hFeq : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) = (Qv.Q.S.whitney k).framing p := by
      change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u, v))) = _
      have hprep : preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u, v)) = handleToEuc4 p := by
        simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
          handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
        rfl
      rw [hprep, (Qv.Q.S.whitney k).extMap_eq]
    rw [hFeq] at hmem; exact own.hr₁_clear k p hu_ge hmem
  have hF_cont : Continuous ((S1.B.base k).F (S1.ρ k)) :=
    (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp
      ((contDiff_affDisc4DInv 0 2).comp
        ((contDiff_thinNormalMap4D (by linarith [(S1.B.a_room k).1, Qv.Q.bandStart_pos k])
          (by linarith [(S1.B.a_room k).2])).comp (contDiff_affDisc4D 0 2))).continuous
  obtain ⟨r_out, hrout0, hrout_sub⟩ :=
    hKout_cpt.exists_thickening_subset_open ((s2b_ownNeckSlab_isClosed Qv k).isOpen_compl.preimage hF_cont) hKout_sub
  let ε_max : ℝ := min (r_out / 4) (1 / 4)
  have hεmax0 : 0 < ε_max := lt_min (by positivity) (by norm_num)
  refine ⟨Φ, ε_max, hεmax0, min_le_right _ _, hΦ_snd, hΦ_out_ball, hΦ_exact, hΦ_Wstr, fun u v hu1 hv => ?_⟩
  have hv32 : ‖v‖ ≤ 3 / 2 := by have : ε_max ≤ 1 / 4 := min_le_right _ _; linarith
  by_cases huball : u ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀)
  · let u' : Euc 2 := euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))
    have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ.toEquiv (euc2ProdToEuc4 (u, v)))]
      change euc2ProdToEuc4 (u', euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))) = _
      rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu'_ball : u' ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀) := by
      by_contra hout
      have hfix := hΦ_out_ball u' v fun h => hout h.1
      have huu' : u = u' := by
        have := congrArg euc4FstCLM (Φ.toEquiv.injective (hΦ_eq.trans hfix.symm))
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      exact hout (huu' ▸ huball)
    have hu'_lt_band : ‖u'‖ < Qv.Q.bandStart k := by
      have h1 := norm_add_le (u' - x₀.1) x₀.1; rw [sub_add_cancel] at h1
      have h2 : ‖u' - x₀.1‖ < (15 / 4 : ℝ) * δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball
      linarith [own.hx₀_band k]
    have hu'_lt_a : ‖u'‖ < S1.B.a k := hu'_lt_band.trans (S1.B.a_room k).1
    have hu'_le1 : ‖u'‖ ≤ 1 := by linarith [hu'_lt_a, (S1.B.a_room k).2]
    have hFeq : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u', v)) =
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u', (S1.ρ k).1 • v)) := by
      change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u', v))) = _
      rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [(S1.B.a_room k).2]) (by linarith)]
    have hρv_le : ‖(S1.ρ k).1 • v‖ ≤ 2 * ρ_own := by
      rw [norm_smul, Real.norm_of_nonneg (S1.ρ k).2.1.le]
      nlinarith only [hρk_lt, hv32, own.hρown_pos k, (S1.ρ k).2.1, norm_nonneg v]
    have hΦ_x0 : Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) = euc2ProdToEuc4 (a_k ((S1.ρ k).1 • v), v) := by
      simpa [Δ, add_sub_cancel] using hΦ_exact x₀.1 v (mem_closedBall_self (by positivity)) hv32
    rw [hΦ_eq, hFeq, own.hGraph_iff k u' ((S1.ρ k).1 • v) hu'_le1 hρv_le]
    constructor
    · intro hu'eq
      have hΦ_x0' : Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) = euc2ProdToEuc4 (own.a_k k ((S1.ρ k).1 • v), v) := hΦ_x0
      have hEq1 : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) := by
        rw [hΦ_eq, hu'eq, hΦ_x0']
      have := congrArg euc4FstCLM (Φ.toEquiv.injective hEq1)
      simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    · rintro rfl
      have := congrArg euc4FstCLM hΦ_x0
      simpa [u', a_k, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  · rw [hΦ_out_ball u v fun h => huball h.1]
    have hne : u ≠ x₀.1 := fun h => huball (h ▸ Metric.mem_ball_self (by positivity))
    refine ⟨fun hmem => False.elim ?_, fun h => (hne h).elim⟩
    by_cases hr1 : r₁ ≤ ‖u‖
    · by_cases hv1 : ‖v‖ ≤ 1
      · exact hKout_sub ⟨(u, v), ⟨⟨hr1, hu1⟩, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩ hmem
      · push Not at hv1
        have hvpos : 0 < ‖v‖ := by linarith
        let v1 : Euc 2 := ‖v‖⁻¹ • v
        have hv1_norm : ‖v1‖ = 1 := by
          dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
        have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_out K_outer := by
          refine Metric.mem_thickening_iff.mpr
            ⟨euc2ProdToEuc4 (u, v1), ⟨(u, v1), ⟨⟨hr1, hu1⟩, mem_closedBall_zero_iff.mpr hv1_norm.le⟩, rfl⟩, ?_⟩
          rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v1) = euc2ProdToEuc4 (0, v - v1) by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
          have hs := swP1Wire03_norm_sq_euc2Prod 0 (v - v1); rw [norm_zero, zero_pow two_ne_zero, zero_add] at hs
          have hvv1 : ‖v - v1‖ = ‖v‖ - 1 := by
            rw [show v - v1 = (‖v‖ - 1) • v1 by dsimp only [v1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul],
              norm_smul, Real.norm_of_nonneg (by linarith), hv1_norm, mul_one]
          have hle : ε_max ≤ r_out / 4 := min_le_left _ _
          nlinarith only [hs, hvv1, hv, hle, hrout0, norm_nonneg (euc2ProdToEuc4 (0, v - v1)), norm_nonneg (v - v1)]
        exact hrout_sub hth hmem
    · push Not at hr1
      let s : ℝ := thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * ‖u‖)
      have hs0 : 0 ≤ s := le_trans (S1.ρ k).2.1.le (thinNormalScale_bounds hρ1 _).1
      have hs_lt : s < ρ_own := lt_of_le_of_lt (by
        dsimp only [s]; unfold thinNormalScale
        have htr := Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (by linarith : 2 * ‖u‖ - 2 * S1.B.a k ≤ 2 * r₁ - 2 * S1.B.a k)
            (by linarith [(S1.B.a_room k).2] : 0 ≤ (1 - 2 * S1.B.a k) / 2))
        nlinarith only [htr, hρ1]) hThin_r1
      have hsv_le : ‖s • v‖ ≤ 2 * ρ_own := by
        rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith only [hs_lt, hv32, own.hρown_pos k, hs0, norm_nonneg v]
      have hFeq : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u, s • v)) := by
        change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u, v))) = _
        rw [preparedThinMap_product_eq_v3]
      rw [hFeq, own.hGraph_iff k u (s • v) hu1 hsv_le] at hmem
      have hdist : ‖u - x₀.1‖ ≤ δ₀ / 4 := hmem ▸ own.ha_bd k (s • v)
      exact huball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)

/-- `RetHalfAvoid` clears `⋃ m, exactNeckAndSlab Qv m` under `Φ_wide` whenever some avoid disc covers `(own.x₀ k).1`. -/
theorem swP1Wire03C0_wideStraight_retHalfAvoid_clear_allNeckSlab
    {n_av : ℕ} (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (own : S2BOwnBaseProbe Qv hLift) (k : Qv.Q.S.κ)
    (Φ_wide : SmoothEucDiffeo 4) (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ)
    {ε_max : ℝ} (hεmax0 : 0 < ε_max)
    (hHasX0 : ∃ a₀ : Fin n_av, u_av a₀ = (own.x₀ k).1 ∧ 0 < r_av a₀)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_wide.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (own.x₀ k).1 ((15 / 4 : ℝ) * own.δ₀ k) ∧ ‖v‖ < 7 / 4) →
      Φ_wide.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (hΦ_neck : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
      ((S1.B.base k).F (S1.ρ k) (Φ_wide.toEquiv (euc2ProdToEuc4 (u, v))) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = (own.x₀ k).1)) :
    Disjoint (swP1Wire03C0RetHalfAvoid Φ_wide S1 k u_av r_av)
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hmk : m = k
  · subst hmk; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨_, ⟨⟨u, v⟩, ⟨⟨hu_half, _, hu_av⟩, hv⟩, rfl⟩, rfl⟩, rfl⟩ hmem
    obtain ⟨a₀, hu0, hr0⟩ := hHasX0
    have hEq := (hΦ_neck u v (hu_half.le.trans (by norm_num))
      ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).mp hmem
    have h1 := hu_av a₀; rw [hEq, hu0, sub_self, norm_zero] at h1; linarith
  · have hFor : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
      extra05E_retBase_clear_foreignNeckSlab_of_probe probe
        (fun l => (hClear.1.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)) m k hmk
    have hSub : swP1Wire03C0RetHalfAvoid Φ_wide S1 k u_av r_av ⊆ S1.B.swarmRetainedBase S1.ρ k := by
      refine (swP1Wire03C0_retHalfAvoid_subset_retHalf Φ_wide S1 k u_av r_av (own.x₀ k).1 ?_ ?_ hΦ_snd hΦ_out).trans ?_
      · linarith [own.hx₀_band k, Qv.Q.bandStart_lt_half k, own.hδ₀_pos k]
      · intro j; linarith [own.hx₀_punc k j, ((S1.δ k).2 j).2, own.hδ₀_pos k]
      · rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, huR⟩, hv⟩, rfl⟩, rfl⟩
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
        exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩
    exact hFor.mono_left hSub

end WideStraightBaseChart

#print axioms swP1Wire03C0_retHalfAvoid_subset_retHalf
#print axioms swP1Wire03C0_exists_wideStraightenedBaseChart
#print axioms swP1Wire03C0_wideStraight_retHalfAvoid_clear_allNeckSlab

end Poincare4DModern.Core
