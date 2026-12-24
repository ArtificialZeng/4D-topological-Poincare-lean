/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2B_SingleTubeCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B_GeneralizedExitRimAndSeamReady4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Single-Index Straightened Pole-Ceiling & `Z_adapt` Tube (`SwP1Wire_03C2`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2_SingleTubePoleCeil4D`)

Compact (`≤ 15 KB`) single-index export over `SwP1Wire_03C2B` delivering:
1. `#521` Catch #1 / `#524`: Multi-avoid-disc (`Fin n_av`) retained half-disc under `Φ_str`, pole rim in `Φ_eff = Φ_B ∘ Φ_str`.
2. `#499`: Wide product-cylinder pole ceiling on `closedBall z_pole.1 r_u_req × (R_hi, R_hi + δ_ceil]`.
3. `#504` #3: Caller-capped `(R_v_cap, r_turn_cap)` + `Z_adapt` dichotomy across ALL `z ∈ cdx25B_annulus` + `W1/W2/W3`.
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

section SingleTube03C2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- **Single-Index Straightened Pole-Ceiling & `Z_adapt` Tube (`swP1Wire03C2_single_exitRim_to_pole_tube`)**. -/
theorem swP1Wire03C2_single_exitRim_to_pole_tube
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {n_av : ℕ} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (isB sgn flipW : Bool) (Φ_str : SmoothEucDiffeo 4) (u_fix : Euc 2) {r_fix : ℝ}
    (hufix_half : ‖u_fix‖ + r_fix < 1 / 2)
    (hufix_punc : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m + r_fix < ‖u_fix - (S1.C k).u m‖)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) →
      Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ)
    (hrav0 : ∀ a, 0 < r_av a) (huav_half : ∀ a, ‖u_av a‖ + r_av a < 1 / 2)
    (huav_pw : Pairwise fun a b : Fin n_av => r_av a + r_av b < ‖u_av a - u_av b‖)
    (huav_punc : ∀ (m : Fin (S1.C k).g) (a : Fin n_av), (S1.δ k).1 m + r_av a < ‖(S1.C k).u m - u_av a‖)
    {θ_exit φ_exit : ℝ}
    (hθ_lo : -Real.pi + 3 / 8 ≤ θ_exit) (hθ_hi : θ_exit ≤ 7 / 16)
    (hφ_lt : |φ_exit| < Real.pi - 1 / 4)
    (hNoBack :
      (isB = false → (sgn = true → φ_exit ≤ -(3 / 4)) ∧ (sgn = false → (3 / 4) ≤ φ_exit)) ∧
      (isB = true → (sgn = true → θ_exit ≤ -(3 / 4)) ∧ (sgn = false → -(1 / 2) ≤ θ_exit ∧ (3 / 4) ≤ |φ_exit|)))
    (z_pole : ClosedD2) {r_u_req ρ_cap R_hi_cap R_v_cap r_turn_cap : ℝ}
    (hru0 : 0 < r_u_req)
    (hru_ret : ∀ u ∈ Metric.closedBall z_pole.1 r_u_req,
      ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧
        (∀ a : Fin n_av, r_av a < ‖u - u_av a‖))
    (hρcap : 0 < ρ_cap) (hRhicap : 1 < R_hi_cap) (hRvcap : 1 < R_v_cap) (hrturn0 : 0 < r_turn_cap)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retAvoid : Disjoint (swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av) Z_ext)
    (hZext_cor : ∀ a ∈ swP1Wire03C2A0Corridor isB sgn θ_exit φ_exit,
      |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_ext)
    (K_hi : ℝ → Set M)
    (hKhi_cl : ∀ ε_c : ℝ, 0 < ε_c → IsClosed (K_hi ε_c))
    (hKhi_ret : ∀ ε_c : ℝ, 0 < ε_c → Disjoint (S1.B.swarmRetainedBase S1.ρ k) (K_hi ε_c))
    (hKhi_tor : ∀ ε_c : ℝ, 0 < ε_c → Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (K_hi ε_c))
    {Z_adapt : Set M} (hZadapt_cl : IsClosed Z_adapt)
    (hZadapt_retAvoid : Disjoint (swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av) Z_adapt)
    (hZadapt_torFar :
      let s_dir : ℝ := if sgn then 1 else -1
      let exitAng : ℝ := if isB then θ_exit else φ_exit
      let otherAng : ℝ := if isB then φ_exit else θ_exit
      ∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        (0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
          (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|) →
        ‖v‖ ≤ 1 →
        (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_adapt) :
    let Φ_eff : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv
    let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit, φ_exit]
    let s_dir : ℝ := if sgn then 1 else -1
    let exitAng : ℝ := if isB then θ_exit else φ_exit
    let Z_allObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ Z_ext
    ∃ (A_full : Cdx25B2RegularAnnulus M) (b_pole : Bool) (R_v δ_eff q_eff ρ_eff R_hi δ_ceil ε_hi_cut : ℝ)
      (V_ent : Set M),
      1 < R_v - δ_eff ∧ R_v + 2 * δ_eff < min (9 / 8) R_v_cap ∧ 0 < δ_eff ∧ 0 < q_eff ∧
      0 < ρ_eff ∧ ρ_eff ≤ min r_u_req ρ_cap ∧ 1 < R_hi ∧ R_hi < min (9 / 8) R_hi_cap ∧ 0 < δ_ceil ∧
      0 < ε_hi_cut ∧ 1 + ε_hi_cut ≤ R_hi + δ_ceil ∧ Disjoint (A_full.F '' cdx25B_annulus) (K_hi ε_hi_cut) ∧
      IsOpen V_ent ∧ A_full.F '' cdx25B_annulus ⊆ V_ent ∧ Disjoint V_ent Z_allObs ∧
      (∀ q : attachingRegion,
        A_full.F (handleToEuc4 q.1) =
          (S1.t k).torusMap j
            (if isB then
              torusThickMap (rotAngle2D θ_exit torusBaseE0)
                (rotAngle2D (q_eff * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
                ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1)
            else
              torusThickMap (rotAngle2D (q_eff * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
                (rotAngle2D φ_exit torusBaseE0)
                ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_eff (euc2ProdToEuc4 (z_pole.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_hi • q.1.1.1))) ∧
      Disjoint (A_full.F '' cdx25B_annulus) Z_allObs ∧
      (∀ u ∈ Metric.closedBall z_pole.1 r_u_req, ∀ v : Euc 2, R_hi < ‖v‖ → ‖v‖ ≤ R_hi + δ_ceil →
        Φ_eff (euc2ProdToEuc4 (u, v)) ∉ A_full.F '' cdx25B_annulus) ∧
      (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
        (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        1 < ‖v‖ →
        (‖v‖ < R_v - δ_eff →
          (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ A_full.F '' cdx25B_annulus) ∧
        (‖v‖ < R_v + 2 * δ_eff → s_dir * ((if isB then a 0 else a 1) - exitAng) < 0 →
          (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ A_full.F '' cdx25B_annulus) ∧
        (‖v‖ < R_v + 2 * δ_eff → s_dir * ((if isB then a 0 else a 1) - exitAng) ≤ 0 →
          ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
            A_full.F z ≠ (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) ∧
      (∀ z ∈ cdx25B_annulus, A_full.F z ∉ Z_adapt ∨
        ∃ a v : Euc 2,
          ‖a - a_start‖ < r_turn_cap ∧ R_v - δ_eff ≤ ‖v‖ ∧ ‖v‖ < R_v_cap ∧
          0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng) ∧
          (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * ((if isB then a 0 else a 1) - exitAng)) ∧
          A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))) := by
  intro Φ_eff a_start s_dir exitAng Z_allObs
  obtain ⟨A_full, B_shell, A_link, A_base_thin, A_euc, A_euc0, A_buf, K_ang, K_far, b_pole,
    r_tor, r_Abase, ε_sh, ε_base, R_v, δ_r, δ_eff, q_eff, R_1a, R_1, ρ_eff, R_4,
    hrtor0, hrAb0, hεsh0, hεsh_minr, hεb0, hRv_lo, h2δ_le, hR1a_gt, hR1a_lt_R1, hR1_sh, hR1_lt_cap,
    hδr0, hδeff0, hqeff0, hρeff0, hρeff_le, hR4_gt1, hR4_eb, hR4_lt,
    hZall_cl, hrtor_inj, hKang_bd, hBshell_eq, hAe0_bd, hBuf_bd, hKfar_clear, hAe_in, hAe_sub,
    hFull_inB, hFull_in, hFull_out, hFull_clear, hBshell_Kcyl, hKcyl_Alink, hKshell_Alink, hKshell_Abt,
    hAlink_adapt, hAbt_adapt, hAbt_khi, hPole_ceil_Abt, hFull_sub⟩ :=
    swP1Wire03C2B_single_tube_core (sep := sep) hFull hCar hClear H k j hpar isB sgn flipW
      Φ_str u_fix hufix_half hufix_punc hΦ_snd hΦ_out u_av r_av hrav0 huav_half huav_pw huav_punc
      hθ_lo hθ_hi hφ_lt hNoBack z_pole hru0 hru_ret hρcap hRhicap hRvcap hrturn0
      hZext_cl hZext_retAvoid hZext_cor K_hi hKhi_cl hKhi_ret hKhi_tor hZadapt_cl hZadapt_retAvoid hZadapt_torFar
  let δ_ceil : ℝ := (1 + ε_base) - R_4
  have hR1_lt98 : R_1 < 9 / 8 := (lt_min_iff.mp hR1_lt_cap).1
  have hR1_ltRvc : R_1 < R_v_cap := (lt_min_iff.mp hR1_lt_cap).2
  have h1_lt_of_eq : ∀ z z₁, z ∈ cdx25B_annulus → z₁ ∈ cdx25B_annulus → 1 < ‖(euc4ToEuc2Prod z).1‖ →
      A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc0.F z₁)) →
      1 < ‖(euc4ToEuc2Prod z₁).1‖ := fun z z₁ hz hz₁ h1z hF_eq => lt_of_le_of_ne hz₁.1 fun h1 => by
    let q₁ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr h1.symm.le⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩), mem_sphere_zero_iff_norm.mpr h1.symm⟩
    have hqz : handleToEuc4 q₁.1 = z₁ := by simp [handleToEuc4, q₁, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hq_mem : handleToEuc4 q₁.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q₁
    have hFeq : A_full.F z = A_full.F (handleToEuc4 q₁.1) := by
      rw [hF_eq, hFull_inB q₁, (hBshell_eq _ hq_mem).1, hAe_in q₁, hqz]
    have hzEq := A_full.hinj hz hq_mem hFeq
    have hnorm := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hzEq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₁, ← h1] at hnorm; linarith
  refine ⟨A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_4, δ_ceil, ε_base / 2, Z_allObsᶜ,
    hRv_lo, lt_min (by linarith) (by linarith), hδeff0, hqeff0, hρeff0, hρeff_le, hR4_gt1, hR4_lt,
    by dsimp only [δ_ceil]; linarith, half_pos hεb0, by dsimp only [δ_ceil]; linarith, ?_,
    hZall_cl.isOpen_compl, hFull_clear.subset_compl_right,
    disjoint_compl_left, hFull_in, hFull_out, hFull_clear, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun y hy hK => ?_
    rcases hFull_sub y hy with hB | hV | hL | hAb
    · exact Set.disjoint_left.mp hBshell_Kcyl hB (Or.inr hK)
    · exact hV.2.2.2 (Or.inr hK)
    · exact Set.disjoint_left.mp hKcyl_Alink (Or.inr hK) hL
    · exact Set.disjoint_left.mp hAbt_khi hAb hK
  · -- `#499` wide product-cylinder pole ceiling on `closedBall z_pole.1 r_u_req × (R_4, R_4 + δ_ceil]`:
    intro u hu v hv1 hv2 hmem
    have hv_eb : ‖v‖ ≤ 1 + ε_base := by dsimp only [δ_ceil] at hv2; linarith
    have hyK : Φ_eff (euc2ProdToEuc4 (u, v)) ∈ Φ_eff '' (euc2ProdToEuc4 ''
        (Metric.closedBall z_pole.1 r_u_req ×ˢ {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base})) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu, hv1.le, hv_eb⟩, rfl⟩, rfl⟩
    rcases hFull_sub _ hmem with hB | hV | hL | hAb
    · exact Set.disjoint_left.mp hBshell_Kcyl hB (Or.inl hyK)
    · exact hV.2.2.2 (Or.inl hyK)
    · exact Set.disjoint_left.mp hKcyl_Alink (Or.inl hyK) hL
    · exact hPole_ceil_Abt u hu v hv1 hv_eb hAb
  · -- `W3` sharp entrance-side separation across the torus exterior:
    intro a v ha0 ha1 hQ hv1
    have hHit : ∀ hv_lt : ‖v‖ < R_v + δ_r / 4, ∀ z ∈ cdx25B_annulus,
        A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) →
        ∃ z₁ ∈ cdx25B_annulus, A_euc0.F z₁ = euc2ProdToEuc4 (a, v) ∧
          A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc0.F z₁)) := fun hv_lt z hz hEqz => by
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hyK : (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∈
          (S1.t k).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            {p | (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R_v + δ_r / 4}) :=
        ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v), ⟨hQ, hv_lt.le⟩, rfl⟩,
          by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩
      rcases hFull_sub _ ⟨z, hz, hEqz⟩ with ⟨z_b, hz_b, hEqb⟩ | hV | hL | hAb
      · have hB := hBshell_eq z_b hz_b
        have hw_av : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D := by
          have h := Metric.thickening_mono (min_le_left r_tor r_Abase) _
            (swP1Wire03C2B0_torusThick_mem_thickening (lt_min hrtor0 hrAb0) hεsh_minr (θ := θ) (φ := φ) (v := v) hQ (by linarith))
          simpa [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ] using h
        have hweq := hrtor_inj hB.2.2 hw_av (hB.1.symm.trans hEqb)
        have hfull := swP1Wire03B3_torusThick_full_eq
          (θ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z_b)).1 0) torusBaseE0)
          (φ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z_b)).1 1) torusBaseE0)
          (v₁ := (euc4ToEuc2Prod (A_euc.F z_b)).2)
          (θ₂ := rotAngle2D (a 0) torusBaseE0) (φ₂ := rotAngle2D (a 1) torusBaseE0) (v₂ := v)
          (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
          (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
          (hB.2.1.trans_lt (by linarith)) (hv_lt.trans (by linarith))
          (by simpa [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4] using hweq)
        rcases hAe_sub _ ⟨z_b, hz_b, rfl⟩ with ⟨z₁, hz₁, hEq1⟩ | hVe | ⟨z₂, hz₂, hEq2⟩
        · have haK := (hAe0_bd z₁ hz₁).1; rw [hEq1] at haK
          have heq_a : (euc4ToEuc2Prod (A_euc.F z_b)).1 = a := by
            ext idx; fin_cases idx
            · exact swP1Wire03B_rotAngle2D_inj_Ioo ((hKang_bd _ haK).1.trans (by linarith)) ha0 hfull.1
            · exact swP1Wire03B_rotAngle2D_inj_Ioo ((hKang_bd _ haK).2.trans (by linarith)) ha1 hfull.2.1
          have heq_w : A_euc0.F z₁ = euc2ProdToEuc4 (a, v) := by
            rw [hEq1, ← euc2ProdToEuc4_euc4ToEuc2Prod (A_euc.F z_b)]; congr 1; exact Prod.ext heq_a hfull.2.2
          exact ⟨z₁, hz₁, heq_w, by rw [hEqz, heq_w]⟩
        · exfalso; have := hVe.1; rw [hfull.2.2] at this; linarith
        · exfalso; have := (hBuf_bd z₂ hz₂).1; rw [hEq2, hfull.2.2] at this; linarith
      · exact absurd hyK hV.2.2.1
      · exact absurd hyK (Set.disjoint_right.mp hKshell_Alink hL)
      · exact absurd hyK (Set.disjoint_right.mp hKshell_Abt hAb)
    refine ⟨fun hv_lt ⟨z, hz, hEqz⟩ => ?_, fun hv_lt hneg ⟨z, hz, hEqz⟩ => ?_, fun hv_lt hle z hz h1z hEqz => ?_⟩
    · obtain ⟨z₁, hz₁, hEq1, _⟩ := hHit (hv_lt.trans (by linarith)) z hz hEqz
      have hbd := (hAe0_bd z₁ hz₁).2.1; rw [hEq1, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd; linarith
    · obtain ⟨z₁, hz₁, hEq1, _⟩ := hHit (hv_lt.trans_le (by linarith)) z hz hEqz
      have hbd := (hAe0_bd z₁ hz₁).2.2.2.1; rw [hEq1, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd; rcases hbd with h | h <;> linarith
    · obtain ⟨z₁, hz₁, hEq1, hF_eq⟩ := hHit (hv_lt.trans_le (by linarith)) z hz hEqz
      have hbd := (hAe0_bd z₁ hz₁).2.2.2.2.1 (h1_lt_of_eq z z₁ hz hz₁ h1z hF_eq)
      rw [hEq1, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd; rcases hbd with h | h <;> linarith
  · -- `#504` #3 `Z_adapt` dichotomy across all `z ∈ cdx25B_annulus`:
    intro z hz
    rcases hFull_sub _ ⟨z, hz, rfl⟩ with ⟨z_b, hz_b, hEqb⟩ | hV | hL | hAb
    · have hB := hBshell_eq z_b hz_b
      rcases hAe_sub _ ⟨z_b, hz_b, rfl⟩ with ⟨z₁, hz₁, hEq1⟩ | hVe | ⟨z₂, hz₂, hEq2⟩
      · have hbd := hAe0_bd z₁ hz₁
        by_cases hfar : (euc4ToEuc2Prod (A_euc0.F z₁)).1 ∈ K_far
        · left; rw [← hEqb, hB.1, ← hEq1]
          have h := hKfar_clear _ hfar _ (hRv_lo.trans_le hbd.2.1) (hbd.2.2.1.trans hR1a_lt_R1.le)
          rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
        · right; have hF_eq : A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc0.F z₁)) := by rw [← hEqb, hB.1, hEq1]
          have hloc := hbd.2.2.2.2.2.1.resolve_left hfar
          refine ⟨(euc4ToEuc2Prod (A_euc0.F z₁)).1, (euc4ToEuc2Prod (A_euc0.F z₁)).2, hloc.1, hbd.2.1,
            hbd.2.2.1.trans_lt (hR1a_lt_R1.trans hR1_ltRvc), hloc.2, fun h1z =>
              ((hbd.2.2.2.2.2.2 (h1_lt_of_eq z z₁ hz hz₁ h1z hF_eq)).resolve_left hfar).2,
            by rwa [euc2ProdToEuc4_euc4ToEuc2Prod]⟩
      · exact Or.inl (by rw [← hEqb, hB.1]; exact hVe.2)
      · left; rw [← hEqb, hB.1, ← hEq2]
        have h := hKfar_clear _ (hBuf_bd z₂ hz₂).2.2 _ ((by linarith : (1 : ℝ) < R_1a).trans_le (hBuf_bd z₂ hz₂).1) (hBuf_bd z₂ hz₂).2.1
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
    · exact Or.inl hV.2.1
    · exact Or.inl (Set.disjoint_left.mp hAlink_adapt hL)
    · exact Or.inl (Set.disjoint_left.mp hAbt_adapt hAb)

/-- `swP1Wire03C0RetHalfAvoid ⊆ S1.B.swarmRetainedBase S1.ρ k`. -/
lemma swP1Wire03C3_retHalfAvoid_subset_retBase
    {n_av : ℕ} (Φ_str : SmoothEucDiffeo 4) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ) (u_fix : Euc 2) {r_fix : ℝ}
    (hufix_half : ‖u_fix‖ + r_fix < 1 / 2)
    (hufix_punc : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m + r_fix < ‖u_fix - (S1.C k).u m‖)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) →
      Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) :
    swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av ⊆ S1.B.swarmRetainedBase S1.ρ k :=
  (swP1Wire03C0_retHalfAvoid_subset_retHalf Φ_str S1 k u_av r_av u_fix hufix_half hufix_punc hΦ_snd hΦ_out).trans
    (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, huR⟩, hv⟩, rfl⟩, rfl⟩
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
        exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩)

/-- Static-obstacle clearance of `swP1Wire03BRetHalf` and `swP1Wire03BOpenTor` against localFill & outerCollar. -/
lemma swP1Wire03C3_static_clear_retAvoid_and_openTor
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    let Z_col : Set M := ⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf
    IsClosed (s2bLocalFillGropeUnion S1 ∪ Z_col) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) (s2bLocalFillGropeUnion S1 ∪ Z_col)) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) (s2bLocalFillGropeUnion S1 ∪ Z_col)) := by
  intro Z_col
  have hZcol_cl : IsClosed Z_col :=
    (Qv.Q.S.outerCollar_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  refine ⟨(s2bLocalFillGropeUnion_isClosed S1).union hZcol_cl, fun k => ?_, fun t => ?_⟩
  · refine Disjoint.union_right ?_ ?_
    · rw [Set.disjoint_left]; rintro y hy hyLoc
      have hyRet : y ∈ S1.B.swarmRetainedBase S1.ρ k := by
        rcases hy with ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, huR⟩, hv⟩, rfl⟩, rfl⟩
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
        exact ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩
      rcases mem_iUnion.mp hyLoc with ⟨⟨k₂, j₂⟩, hy₂⟩
      cases hk2 : S1.kind k₂ j₂ with
      | parallelTorus => simp [hk2] at hy₂
      | localFill _ fill _ hdisj_ret _ _ _ _ =>
        simp only [hk2] at hy₂
        have hyLB := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
        by_cases hkk : k₂ = k
        · subst hkk; exact Set.disjoint_left.mp hdisj_ret hyLB hyRet
        · have hfor := S1.localFill_disj_foreign_stage1 k₂ k hkk j₂; rw [hk2] at hfor
          exact Set.disjoint_left.mp hfor hyLB (Or.inl hyRet)
    · refine disjoint_iUnion_right.mpr fun m => ?_
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, _⟩, hv⟩, rfl⟩, rfl⟩ hm
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
      have hcol := (S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2
      by_cases hmk : m = k
      · subst hmk; exact hcol.1 p (huH.trans (by norm_num)) hm
      · exact hcol.2 m (Ne.symm hmk) p (Set.image_subset_range _ _ hm)
  · refine ((s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2).union_right ?_).mono_left (image_mono sdiff_subset)
    refine disjoint_iUnion_right.mpr fun m => ?_
    by_cases hmt : m = t.1
    · subst hmt; exact S1.torus_own_collar t.1 t.2.1
    · exact (S1.torus_foreign_collar t.1 m (Ne.symm hmt) t.2.1).mono_right (Set.image_subset_range _ _)

/-- Conjugates a Whitney-scale normal-preserving diffeomorphism `Φ_l` by `v ↦ (S1.ρ k).1 • v`. -/
lemma swP1Wire03C_rescaledWhitneyDiffeo
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    (Φ_l : SmoothEucDiffeo 4)
    (hΦl_snd : ∀ z : Euc4, euc4SndCLM (Φ_l.toEquiv z) = euc4SndCLM z) :
    ∃ Φ_str : SmoothEucDiffeo 4,
      (∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) =
        euc2ProdToEuc4 (euc4FstCLM (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v))), v)) ∧
      (∀ u v : Euc 2, ‖euc4FstCLM (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v)))‖ ≤ S1.B.a k →
        (S1.B.base k).F (S1.ρ k) (Φ_str.toEquiv (euc2ProdToEuc4 (u, v))) =
          (Qv.Q.S.whitney k).extMap (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v)))) := by
  have hρ0 : 0 < (S1.ρ k).1 := (S1.ρ k).2.1
  let S_fwd : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((S1.ρ k).1 • euc4SndCLM))
  let S_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (((S1.ρ k).1)⁻¹ • euc4SndCLM))
  have hLeft : ∀ z : Euc4, S_inv (S_fwd z) = z := fun z => by
    dsimp only [S_inv, S_fwd]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 _), ((S1.ρ k).1)⁻¹ • euc4SndCLM (euc2ProdToEuc4 _)) = z
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
  have hRight : ∀ z : Euc4, S_fwd (S_inv z) = z := fun z => by
    dsimp only [S_inv, S_fwd]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 _), (S1.ρ k).1 • euc4SndCLM (euc2ProdToEuc4 _)) = z
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
  let S_d : SmoothEucDiffeo 4 :=
    { toEquiv := { toFun := S_fwd, invFun := S_inv, left_inv := hLeft, right_inv := hRight }
      contDiff_toFun := S_fwd.contDiff
      contDiff_invFun := S_inv.contDiff }
  let Φ_str : SmoothEucDiffeo 4 :=
    { toEquiv := (S_d.toEquiv.trans Φ_l.toEquiv).trans S_d.toEquiv.symm
      contDiff_toFun := S_inv.contDiff.comp (Φ_l.contDiff_toFun.comp S_fwd.contDiff)
      contDiff_invFun := S_inv.contDiff.comp (Φ_l.contDiff_invFun.comp S_fwd.contDiff) }
  have hApply : ∀ z : Euc4, Φ_str.toEquiv z = S_inv (Φ_l.toEquiv (S_fwd z)) := fun _ => rfl
  have hSnd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z := fun z => by
    rw [hApply]; change (euc4ToEuc2Prod (S_inv (Φ_l.toEquiv (S_fwd z)))).2 = _
    dsimp only [S_inv]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (_, ((S1.ρ k).1)⁻¹ • euc4SndCLM (Φ_l.toEquiv (S_fwd z))))).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦl_snd]
    dsimp only [S_fwd]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    change ((S1.ρ k).1)⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 (_, (S1.ρ k).1 • euc4SndCLM z))).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
  have hForm : ∀ u v : Euc 2, Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (euc4FstCLM (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v))), v) := fun u v => by
    rw [hApply]
    have hSf : S_fwd (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, (S1.ρ k).1 • v) := by
      dsimp only [S_fwd]; simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [hSf]; dsimp only [S_inv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
    change euc2ProdToEuc4 (_, ((S1.ρ k).1)⁻¹ • euc4SndCLM (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v)))) = _
    rw [hΦl_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ0.ne']
  refine ⟨Φ_str, hSnd, hForm, fun u v hu => ?_⟩
  rw [hForm u v]
  change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k)
    (euc2ProdToEuc4 (euc4FstCLM (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v))), v))) = _
  rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [(S1.B.a_room k).2]) (by linarith)]
  congr 1; rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v)))]
  congr 1; refine Prod.ext rfl ?_
  change (S1.ρ k).1 • v = euc4SndCLM (Φ_l.toEquiv (euc2ProdToEuc4 (u, (S1.ρ k).1 • v)))
  rw [hΦl_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Any closed set clearing `swP1Wire03BOpenTor` automatically satisfies the `03C2A0` corridor avoidance condition. -/
lemma swP1Wire03C2_corridor_of_torOpen
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {Z : Set M}
    (hZ_torOpen : Disjoint ((S1.t k).torusMap j ''
      (modelPuncturedTorus4D \ (Set.range torusBasisAMap ∪ Set.range torusBasisBMap))) Z)
    (a v : Euc 2) (ha0 : |a 0| < Real.pi - 1 / 8) (ha1 : |a 1| < Real.pi - 1 / 8)
    (hq : (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2) (hv : ‖v‖ ≤ 1) :
    (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z := by
  let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  exact Set.disjoint_left.mp hZ_torOpen ⟨sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)),
    ⟨⟨((θ, φ), ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hq.le, trivial⟩,
      by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩,
      swP1Wire03B_torAngleChart_not_mem_basisAB ha0 ha1 hv⟩, rfl⟩

end SingleTube03C2

#print axioms swP1Wire03C2_single_exitRim_to_pole_tube
#print axioms swP1Wire03C2_corridor_of_torOpen
#print axioms swP1Wire03C3_retHalfAvoid_subset_retBase
#print axioms swP1Wire03C3_static_clear_retAvoid_and_openTor
#print axioms swP1Wire03C_rescaledWhitneyDiffeo

end Poincare4DModern.Core
