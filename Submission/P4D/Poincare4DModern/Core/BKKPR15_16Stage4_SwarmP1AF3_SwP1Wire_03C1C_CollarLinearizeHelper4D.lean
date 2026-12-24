/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1B_RetBaseAndPoleCeilCyl4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Collar Frame Linearization Helper (`SwP1Wire_03C1C`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1C_CollarLinearizeHelper4D`)

Compact (`≤ 12 KB`) local diffeomorphism lemma for `ψ₁(n) := u_j + δ_j • swarmNeckU b_q (angleToChord (a_tgt + L_turn n))`.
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

/-- Local `C^∞` regularity and bijective `fderiv` at `0` for the collar pull-back map `ψ₁`. -/
theorem swP1Wire03C1C_collar_psi1_localDiffeo
    (u_j : Euc 2) {δ_j η_s : ℝ} (b_q : Bool) (hδj0 : 0 < δ_j) (hηs0 : 0 < η_s) (hηs2048 : η_s ≤ 1 / 2048)
    (L_turn : Euc 2 →L[ℝ] Euc 2) (hLt_bij : Function.Bijective L_turn) :
    let u_seam : Euc 2 := u_j + δ_j • torusBaseE0
    let u_in : Euc 2 := u_j + ((1 - η_s) * δ_j) • torusBaseE0
    let a_tgt : Euc 2 := sub24Prot_chordToAngle (sub24Prot_collarQInv b_q u_j δ_j u_in)
    let ψ₁ : Euc 2 → Euc 2 := fun n => u_j + δ_j • swarmNeckU b_q (swP1Wire03AngleToChord (a_tgt + L_turn n))
    ψ₁ 0 = u_in ∧
    ∃ r_p : ℝ, 0 < r_p ∧ ContDiffOn ℝ ∞ ψ₁ (Metric.ball 0 r_p) ∧
      Function.Bijective (fderiv ℝ ψ₁ 0) ∧
      ∀ n ∈ Metric.ball 0 r_p,
        |(a_tgt + L_turn n) 0| < Real.pi / 2 ∧ |(a_tgt + L_turn n) 1| < Real.pi / 2 ∧
        (1 / 4 - 1 / 1024 : ℝ) < ‖swP1Wire03AngleToChord (a_tgt + L_turn n)‖ ∧
        ‖swP1Wire03AngleToChord (a_tgt + L_turn n)‖ < 1 / 4 + 1 / 1024 ∧
        ψ₁ n ∈ Metric.ball u_seam (2 * η_s * δ_j) := by
  intro u_seam u_in a_tgt ψ₁
  let eLt : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L_turn.toLinearMap hLt_bij).toContinuousLinearEquiv
  let ψ₁_inv : Euc 2 → Euc 2 := fun u => eLt.symm (sub24Prot_chordToAngle (sub24Prot_collarQInv b_q u_j δ_j u) - a_tgt)
  have huin_j : ‖u_in - u_j‖ = (1 - η_s) * δ_j := by
    dsimp only [u_in]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith), norm_torusBaseE0, mul_one]
  have huin_dist : ‖u_in - u_seam‖ = η_s * δ_j := by
    dsimp only [u_in, u_seam]
    rw [show u_j + ((1 - η_s) * δ_j) • torusBaseE0 - (u_j + δ_j • torusBaseE0) = (-(η_s * δ_j)) • torusBaseE0 by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_torusBaseE0, mul_one]
  set q_in : Euc 2 := sub24Prot_collarQInv b_q u_j δ_j u_in
  have hqin_n : ‖q_in‖ = 1 / 4 + η_s / 8 := by
    have hnq := sub24Prot_collarQInv_norm b_q hδj0 (by rw [huin_j]; nlinarith) (by rw [huin_j]; nlinarith)
    change ‖q_in‖ = _ at hnq; rw [hnq, huin_j]; field_simp [hδj0.ne']; ring
  have hψ₁_0 : ψ₁ 0 = u_in := by
    dsimp only [ψ₁]; rw [map_zero, add_zero]
    rw [swP1Wire03_angleToChord_chordToAngle
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 0).trans (by rw [hqin_n]; linarith))
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 1).trans (by rw [hqin_n]; linarith))]
    exact sub24Prot_collarQInv_rightInv b_q hδj0 (by rw [huin_j]; nlinarith) (by rw [huin_j]; nlinarith)
  refine ⟨hψ₁_0, ?_⟩
  have hA2C_cd : ContDiff ℝ ∞ swP1Wire03AngleToChord := by
    have hEq : swP1Wire03AngleToChord = fun a =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.sin (a 0 / 2), 2 * Real.sin (a 1 / 2)] := by
      funext a; ext i; fin_cases i <;> rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_sin.comp (((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff).div_const 2))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff).div_const 2))
  let q_fn : Euc 2 → Euc 2 := fun n => swP1Wire03AngleToChord (a_tgt + L_turn n)
  have hqfn_cd : ContDiff ℝ ∞ q_fn := hA2C_cd.comp (contDiff_const.add L_turn.contDiff)
  have hqfn_0 : q_fn 0 = q_in := by
    dsimp only [q_fn]; rw [map_zero, add_zero]
    exact swP1Wire03_angleToChord_chordToAngle
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 0).trans (by rw [hqin_n]; linarith))
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in 1).trans (by rw [hqin_n]; linarith))
  have hatgt_coord : ∀ idx : Fin 2, |a_tgt idx| ≤ 7 / 16 := fun idx => by
    have hqi : |q_in idx| < 1 / 4 + 1 / 1024 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in idx).trans_lt (by rw [hqin_n]; linarith)
    have hq_abs : |q_in idx / 2| < 7 / 32 * (3 / 4) := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hsin_gt : |q_in idx / 2| < Real.sin (7 / 32) := by have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 7 / 32); linarith
    have hpi := Real.pi_gt_three
    have harc : |Real.arcsin (q_in idx / 2)| < 7 / 32 := abs_lt.mpr ⟨by
      have h1 := Real.arcsin_lt_arcsin (x := Real.sin (-(7 / 32))) (y := q_in idx / 2)
        (Real.neg_one_le_sin _) (by rw [Real.sin_neg]; linarith [(abs_lt.mp hsin_gt).1]) (by linarith [(abs_lt.mp hq_abs).2])
      rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1, by
      have h2 := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hq_abs).1]) (abs_lt.mp hsin_gt).2 (Real.sin_le_one _)
      rwa [Real.arcsin_sin (by linarith) (by linarith)] at h2⟩
    have hv : a_tgt idx = 2 * Real.arcsin (q_in idx / 2) := by fin_cases idx <;> rfl
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  let O_n : Set (Euc 2) := {n | |(a_tgt + L_turn n) 0| < Real.pi / 2 ∧ |(a_tgt + L_turn n) 1| < Real.pi / 2 ∧
    (1 / 4 - 1 / 1024 : ℝ) < ‖q_fn n‖ ∧ ‖q_fn n‖ < 1 / 4 + 1 / 1024}
  have hOn_open : IsOpen O_n := by
    have ha_cont : Continuous (fun n => a_tgt + L_turn n) := continuous_const.add L_turn.continuous
    exact (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp ha_cont).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp ha_cont).abs continuous_const).inter
        ((isOpen_lt continuous_const hqfn_cd.continuous.norm).inter (isOpen_lt hqfn_cd.continuous.norm continuous_const)))
  have hpi := Real.pi_gt_three
  have h0_On : (0 : Euc 2) ∈ O_n :=
    ⟨by rw [map_zero, add_zero]; linarith [hatgt_coord 0], by rw [map_zero, add_zero]; linarith [hatgt_coord 1],
     by rw [hqfn_0, hqin_n]; linarith, by rw [hqfn_0, hqin_n]; linarith⟩
  have hψ_cd_On : ContDiffOn ℝ ∞ ψ₁ O_n := fun n hn => by
    have hqne : q_fn n ≠ 0 := by intro h; have := hn.2.2.1; rw [h, norm_zero] at this; linarith
    have hq_n_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖q_fn x‖) n :=
      (contDiffAt_norm (𝕜 := ℝ) hqne).comp n hqfn_cd.contDiffAt
    have hsc_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => (3 - 8 * ‖q_fn x‖) * ‖q_fn x‖⁻¹) n :=
      ((contDiffAt_const (c := (3 : ℝ))).sub ((contDiffAt_const (c := (8 : ℝ))).mul hq_n_cd)).mul
        (hq_n_cd.inv (norm_ne_zero_iff.mpr hqne))
    exact (contDiffAt_const.add (((tgReflX2D b_q).contDiff.contDiffAt.comp n (hsc_cd.smul hqfn_cd.contDiffAt)).const_smul δ_j)).contDiffWithinAt
  have hO2 : IsOpen (O_n ∩ ψ₁ ⁻¹' Metric.ball u_seam (2 * η_s * δ_j)) :=
    hψ_cd_On.continuousOn.isOpen_inter_preimage hOn_open Metric.isOpen_ball
  obtain ⟨r_p, hrp0, hrp_sub⟩ := Metric.isOpen_iff.mp hO2 0
    ⟨h0_On, by rw [mem_preimage, hψ₁_0, Metric.mem_ball, dist_eq_norm, huin_dist]; nlinarith⟩
  have hψinv_at : ContDiffAt ℝ ∞ ψ₁_inv u_in := by
    let w_fn : Euc 2 → Euc 2 := fun u => δ_j⁻¹ • (u - u_j)
    have hw_cd : ContDiffAt ℝ ∞ w_fn u_in := (contDiffAt_id.sub contDiffAt_const).const_smul δ_j⁻¹
    have hw_ne : w_fn u_in ≠ 0 := fun h => by
      have := congrArg norm h; rw [norm_zero] at this; dsimp only [w_fn] at this
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδj0.le), huin_j] at this
      have hpos : 0 < δ_j⁻¹ * ((1 - η_s) * δ_j) := mul_pos (inv_pos.mpr hδj0) (mul_pos (by linarith) hδj0); linarith
    have hwn_cd := (contDiffAt_norm (𝕜 := ℝ) hw_ne).comp u_in hw_cd
    have hqinv_cd : ContDiffAt ℝ ∞ (sub24Prot_collarQInv b_q u_j δ_j) u_in :=
      (((contDiffAt_const.sub hwn_cd).div_const 8).mul (hwn_cd.inv (norm_ne_zero_iff.mpr hw_ne))).smul
        ((tgReflX2D b_q).contDiff.contDiffAt.comp u_in hw_cd)
    have hca_cd : ContDiffAt ℝ ∞ sub24Prot_chordToAngle q_in := by
      have hEq : sub24Prot_chordToAngle = fun q =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.arcsin (q 0 / 2), 2 * Real.arcsin (q 1 / 2)] := by
        funext q; ext i; fin_cases i <;> rfl
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp q_in (contDiffAt_pi.mpr fun i => ?_)
      have hi : |q_in i / 2| < 1 := by
        have h1 : |q_in i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in i).trans_lt (by rw [hqin_n]; linarith)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have harc : ContDiffAt ℝ ∞ (fun q : Euc 2 => 2 * Real.arcsin (q i / 2)) q_in :=
        contDiffAt_const.mul ((Real.contDiffAt_arcsin (n := ∞) (abs_lt.mp hi).1.ne' (abs_lt.mp hi).2.ne).comp
          (f := fun q : Euc 2 => q i / 2) (g := Real.arcsin) q_in
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.div_const 2))
      fin_cases i <;> exact harc
    exact eLt.symm.toContinuousLinearMap.contDiff.contDiffAt.comp _ ((hca_cd.comp u_in hqinv_cd).sub contDiffAt_const)
  have hLeft_ev : ψ₁_inv ∘ ψ₁ =ᶠ[𝓝 0] id :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrp0)) fun n hn => by
      have hO := (hrp_sub hn).1
      have hqn_pos : 0 < ‖q_fn n‖ := by linarith [hO.2.2.1]
      have hqn_lt : ‖q_fn n‖ < 3 / 8 := by linarith [hO.2.2.2]
      have hqinv_eq : sub24Prot_collarQInv b_q u_j δ_j (ψ₁ n) = q_fn n := by
        dsimp only [ψ₁, sub24Prot_collarQInv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδj0.ne', one_smul]
        have hns : ‖swarmNeckU b_q (q_fn n)‖ = 3 - 8 * ‖q_fn n‖ := by
          unfold swarmNeckU; rw [tgReflX2D_norm, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqn_pos.le)),
            mul_assoc, inv_mul_cancel₀ hqn_pos.ne', mul_one]
        rw [hns]; unfold swarmNeckU; rw [tgReflX2D_invol, smul_smul]
        have hcoef : (3 - (3 - 8 * ‖q_fn n‖)) / 8 * (3 - 8 * ‖q_fn n‖)⁻¹ * ((3 - 8 * ‖q_fn n‖) * ‖q_fn n‖⁻¹) = 1 := by
          have h1 : 3 - 8 * ‖q_fn n‖ ≠ 0 := by linarith
          field_simp [h1, hqn_pos.ne']; ring
        rw [hcoef, one_smul]
      have hca_eq : sub24Prot_chordToAngle (q_fn n) = a_tgt + L_turn n := by
        ext i; fin_cases i
        · change 2 * Real.arcsin (2 * Real.sin ((a_tgt + L_turn n) 0 / 2) / 2) = (a_tgt + L_turn n) 0
          rw [show 2 * Real.sin ((a_tgt + L_turn n) 0 / 2) / 2 = Real.sin ((a_tgt + L_turn n) 0 / 2) by ring,
            Real.arcsin_sin (by linarith [(abs_lt.mp hO.1).1]) (by linarith [(abs_lt.mp hO.1).2])]; ring
        · change 2 * Real.arcsin (2 * Real.sin ((a_tgt + L_turn n) 1 / 2) / 2) = (a_tgt + L_turn n) 1
          rw [show 2 * Real.sin ((a_tgt + L_turn n) 1 / 2) / 2 = Real.sin ((a_tgt + L_turn n) 1 / 2) by ring,
            Real.arcsin_sin (by linarith [(abs_lt.mp hO.2.1).1]) (by linarith [(abs_lt.mp hO.2.1).2])]; ring
      change ψ₁_inv (ψ₁ n) = n; dsimp only [ψ₁_inv]; rw [hqinv_eq, hca_eq, add_sub_cancel_left]; exact eLt.symm_apply_apply n
  have hcomp : (fderiv ℝ ψ₁_inv (ψ₁ 0)).comp (fderiv ℝ ψ₁ 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp 0 (by rw [hψ₁_0]; exact hψinv_at.differentiableAt (by simp))
      ((hψ_cd_On.contDiffAt (hOn_open.mem_nhds h0_On)).differentiableAt (by simp)), hLeft_ev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ ψ₁ 0) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T v₁) hcomp
    have h2 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [← h1, hv, h2]
  exact ⟨r_p, hrp0, hψ_cd_On.mono (fun n hn => (hrp_sub hn).1),
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩,
    fun n hn => ⟨(hrp_sub hn).1.1, (hrp_sub hn).1.2.1, (hrp_sub hn).1.2.2.1, (hrp_sub hn).1.2.2.2, (hrp_sub hn).2⟩⟩

#print axioms swP1Wire03C1C_collar_psi1_localDiffeo

section OwnNeckSlabHelper

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Own `exactNeckAndSlab Qv l` clearance on `RetHalfAvoid` via `Φ` injectivity at `x₀` + `S2BOwnBaseProbe.hForce_thin`. -/
theorem swP1Wire03C1C_retHalfAvoid_disj_ownNeckSlab
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) own.Z_own_probe)
    (l : Qv.Q.S.κ) (Φ : SmoothEucDiffeo 4)
    (x₀ : ClosedD2) {δ₀ ρ_graph ε_post : ℝ} {a_k : Euc 2 → Euc 2}
    (hδ₀0 : 0 < δ₀) (hεp0 : 0 < ε_post)
    (hx₀_band : ‖x₀.1‖ + 4 * δ₀ < Qv.Q.bandStart l)
    (hρ_le_g : (1 + ε_post) * (S1.ρ l).1 ≤ ρ_graph)
    (ha_bd : ∀ v : Euc 2, ‖a_k v - x₀.1‖ ≤ δ₀ / 4)
    (hGraph : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph →
      ((Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k v))
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀) ∧ ‖v‖ < 7 / 4) →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (hΦ_x0 : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_post →
      Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) = euc2ProdToEuc4 (a_k ((S1.ρ l).1 • v), v))
    {n_av : ℕ} (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ)
    (hHasX0 : ∃ a₀ : Fin n_av, u_av a₀ = x₀.1 ∧ 0 < r_av a₀) :
    Disjoint (swP1Wire03C0RetHalfAvoid Φ S1 l u_av r_av)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨_, ⟨_, ⟨⟨u, v⟩, ⟨⟨hu_half, _, hu_av⟩, hv⟩, rfl⟩, rfl⟩, rfl⟩ hNeck
  have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  obtain ⟨a₀, ha₀_eq, ha₀_pos⟩ := hHasX0
  have hu_ne : u ≠ x₀.1 := fun h => by
    have := hu_av a₀; rw [h, ha₀_eq, sub_self, norm_zero] at this; linarith
  have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  have hρv_g : ‖(S1.ρ l).1 • v‖ ≤ ρ_graph := by
    rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]; nlinarith [(S1.ρ l).2.1]
  by_cases hub : u ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀)
  · let u' : Euc 2 := euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))
    have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ.toEquiv (euc2ProdToEuc4 (u, v)))]
      change euc2ProdToEuc4 (u', euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))) = _
      rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu'_ball : u' ∈ Metric.ball x₀.1 ((15 / 4 : ℝ) * δ₀) := by
      by_contra hout
      have hfix := hΦ_out u' v fun h => hout h.1
      have hinj := Φ.toEquiv.injective (hΦ_eq.trans hfix.symm)
      have huu' : u = u' := by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hinj
      exact hout (huu' ▸ hub)
    have hu'_lt_a : ‖u'‖ < S1.B.a l := by
      have ht := norm_add_le (u' - x₀.1) x₀.1; rw [sub_add_cancel] at ht
      have hd : ‖u' - x₀.1‖ < (15 / 4 : ℝ) * δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball
      linarith [ht, hx₀_band, (S1.B.a_room l).1]
    rw [hΦ_eq] at hNeck
    change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u', v))) ∈ _ at hNeck
    rw [preparedThinMap_product_eq_v3,
      thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by linarith)] at hNeck
    have hu'_eq : u' = a_k ((S1.ρ l).1 • v) :=
      (hGraph u' ((S1.ρ l).1 • v) (by linarith [(S1.B.a_room l).2]) hρv_g).mp hNeck
    have hEq : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) :=
      hΦ_eq.trans ((congrArg (fun a => euc2ProdToEuc4 (a, v)) hu'_eq).trans (hΦ_x0 v (by linarith)).symm)
    exact hu_ne (by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM (Φ.toEquiv.injective hEq))
  · rw [hΦ_out u v fun h => hub h.1] at hNeck
    change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u, v))) ∈ _ at hNeck
    rw [preparedThinMap_product_eq_v3] at hNeck
    set s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖)
    have hs_b := thinNormalScale_bounds hρ1 (r₀ := 2 * S1.B.a l) (2 * ‖u‖)
    have hsv_le : ‖s • v‖ ≤ s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(S1.ρ l).2.1, hs_b.1])]
      exact mul_le_of_le_one_right (by linarith [(S1.ρ l).2.1, hs_b.1]) hv1
    by_cases hua : ‖u‖ ≤ S1.B.a l
    · have hs_eq : s = (S1.ρ l).1 := thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by linarith)
      rw [hs_eq] at hNeck
      have hu_eq : u = a_k ((S1.ρ l).1 • v) := (hGraph u ((S1.ρ l).1 • v) (by linarith) hρv_g).mp hNeck
      exact hub (by rw [Metric.mem_ball, dist_eq_norm, hu_eq]; linarith [ha_bd ((S1.ρ l).1 • v)])
    · push Not at hua
      by_cases hur : ‖u‖ < own.r₁ l
      · have hs_lt : s < own.ρ_own l := by
          have hmono : s ≤ thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * own.r₁ l) := by
            unfold s thinNormalScale
            have hdiv : (2 * ‖u‖ - 2 * S1.B.a l) / ((1 - 2 * S1.B.a l) / 2) ≤
                (2 * own.r₁ l - 2 * S1.B.a l) / ((1 - 2 * S1.B.a l) / 2) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith [(S1.B.a_room l).2])
            nlinarith [Real.smoothTransition.monotone hdiv]
          exact lt_of_le_of_lt hmono (own.hForce_thin S1 hOwn l)
        have hu_eq : u = own.a_k l (s • v) :=
          (own.hGraph_iff l u (s • v) (by linarith) (by linarith [own.hρown_pos l])).mp hNeck
        have hbd := own.ha_bd l (s • v); rw [← hu_eq] at hbd
        have ht := norm_add_le (u - (own.x₀ l).1) (own.x₀ l).1; rw [sub_add_cancel] at ht
        linarith [hbd, own.hx₀_band l, own.hδ₀_pos l, (S1.B.a_room l).1]
      · push Not at hur
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨s • v, mem_closedBall_zero_iff.mpr (hsv_le.trans hs_b.2)⟩)
        have hfr : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, s • v)) = (Qv.Q.S.whitney l).framing p :=
          (Qv.Q.S.whitney l).extMap_eq p
        rw [hfr] at hNeck
        exact own.hr₁_clear l p hur hNeck

end OwnNeckSlabHelper

#print axioms swP1Wire03C1C_retHalfAvoid_disj_ownNeckSlab

end Poincare4DModern.Core
