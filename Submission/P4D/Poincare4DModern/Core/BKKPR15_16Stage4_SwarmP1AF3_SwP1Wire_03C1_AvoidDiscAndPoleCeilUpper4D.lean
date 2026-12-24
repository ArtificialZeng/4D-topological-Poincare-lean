/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1C_CollarLinearizeHelper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04E_Collar2DFrameLinearize4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Straightened Avoid-Disc & Wide Pole-Ceiling Upper Factory (`SwP1Wire_03C1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1_AvoidDiscAndPoleCeilUpper4D`)

Compact (`≤ 24 KB`) upper-link factory combining `03C1A` + `03C1B` + `03C1C`:
constructs `A_base`, closed wide pole-ceiling cylinder `K_cyl_above` on
`closedBall z_pole.1 r_u_req × [R_4, 1 + ε_base]`, and `mkUpperLink` (`A_link, A_base_thin`)
with `Disjoint K_cyl_above (A_link.F '' cdx25B_annulus)`.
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
local notation "p2e" => euc2ProdToEuc4
local notation "e2p" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus

section UpperLinkAvoidDiscPoleCeil

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- **Straightened Avoid-Disc & Wide Pole-Ceiling Upper Factory (`swP1Wire03C1_upperLink_and_base_avoidDisc_poleCeil`)**. -/
theorem swP1Wire03C1_upperLink_and_base_avoidDisc_poleCeil
    {n_av : ℕ} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (flipW : Bool) (Φ_str : SmoothEucDiffeo 4) (u_fix : Euc 2) {r_fix : ℝ}
    (hufix_half : ‖u_fix‖ + r_fix < 1 / 2)
    (hufix_punc : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m + r_fix < ‖u_fix - (S1.C k).u m‖)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) →
      Φ_str.toEquiv (p2e (u, v)) = p2e (u, v))
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ)
    (hrav0 : ∀ a, 0 < r_av a) (huav_half : ∀ a, ‖u_av a‖ + r_av a < 1 / 2)
    (huav_pw : Pairwise fun a b : Fin n_av => r_av a + r_av b < ‖u_av a - u_av b‖)
    (huav_punc : ∀ (m : Fin (S1.C k).g) (a : Fin n_av), (S1.δ k).1 m + r_av a < ‖(S1.C k).u m - u_av a‖)
    (z_pole : ClosedD2) {r_u_req ρ_cap R_hi_cap : ℝ}
    (hru0 : 0 < r_u_req)
    (hru_ret : ∀ u ∈ Metric.closedBall z_pole.1 r_u_req,
      ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧
        (∀ a : Fin n_av, r_av a < ‖u - u_av a‖))
    (hρcap : 0 < ρ_cap) (hRhicap : 1 < R_hi_cap)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retAvoid : Disjoint (swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av) Z_ext)
    (K_hi : ℝ → Set M)
    (hKhi_cl : ∀ ε_c : ℝ, 0 < ε_c → IsClosed (K_hi ε_c))
    (hKhi_ret : ∀ ε_c : ℝ, 0 < ε_c → Disjoint (S1.B.swarmRetainedBase S1.ρ k) (K_hi ε_c))
    (hKhi_tor : ∀ ε_c : ℝ, 0 < ε_c → Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (K_hi ε_c)) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    let Φ_eff : Euc4 → M := Φ_B ∘ Φ_str.toEquiv
    let Z_allObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ Z_ext
    ∃ (a_tgt : Euc 2) (r_tor r_Abase ε_cross' ε_base R_3 R_4 : ℝ) (A_base : Cdx25B2RegularAnnulus M),
      let K_cyl_above := Φ_eff '' (euc2ProdToEuc4 ''
        (Metric.closedBall z_pole.1 r_u_req ×ˢ {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base})) ∪ K_hi (ε_base / 2)
      |a_tgt 0| ≤ 7 / 16 ∧ |a_tgt 1| ≤ 7 / 16 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
      0 < r_tor ∧ 0 < r_Abase ∧ 0 < ε_cross' ∧ ε_cross' < 1 / 8 ∧ 0 < ε_base ∧
      1 < R_3 ∧ R_3 < R_4 ∧ R_4 < 1 + ε_base ∧ R_4 < min (9 / 8) R_hi_cap ∧
      Set.InjOn ((S1.t k).torusMap j) (Metric.thickening r_tor modelPuncturedTorus4D) ∧
      Metric.thickening r_Abase modelPuncturedTorus4D ⊆
        (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' (A_base.F '' cdx25B_annulus)ᶜ ∧
      IsClosed (A_base.F '' cdx25B_annulus) ∧ IsClosed K_cyl_above ∧
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (A_base.F '' cdx25B_annulus ∪ K_cyl_above) ∧
      Disjoint (A_base.F '' cdx25B_annulus) Z_allObs ∧
      Disjoint (A_base.F '' cdx25B_annulus) (K_hi (ε_base / 2)) ∧
      (∀ u ∈ Metric.closedBall z_pole.1 r_u_req, ∀ v : Euc 2, R_4 < ‖v‖ → ‖v‖ ≤ 1 + ε_base →
        Φ_eff (euc2ProdToEuc4 (u, v)) ∉ A_base.F '' cdx25B_annulus) ∧
      ∀ (L_turn : Euc 2 →L[ℝ] Euc 2), Function.Bijective L_turn →
        ∀ {R_1 R_2 : ℝ}, 1 < R_1 → R_1 < R_2 → R_2 ≤ 1 + ε_cross' → R_2 < R_3 →
          ∃ (b_pole : Bool) (lam₁ ρ_eff : ℝ) (A_link A_base_thin : Cdx25B2RegularAnnulus M),
            0 < lam₁ ∧ lam₁ ≤ 1 ∧ 0 < ρ_eff ∧ ρ_eff ≤ min r_u_req ρ_cap ∧
            A_base_thin.F '' cdx25B_annulus ⊆ A_base.F '' cdx25B_annulus ∧
            (∀ q : attachingRegion,
              A_link.F (handleToEuc4 q.1) =
                (S1.t k).torusMap j (sub24Prot_torAngleChart
                  (euc2ProdToEuc4 (a_tgt + L_turn (lam₁ • q.1.2.1), R_1 • q.1.1.1)))) ∧
            (∀ q : attachingRegion,
              A_link.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                A_base_thin.F (handleToEuc4 q.1)) ∧
            (∀ q : attachingRegion,
              A_base_thin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                Φ_eff (euc2ProdToEuc4 (z_pole.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1),
                  R_4 • q.1.1.1))) ∧
            Disjoint (A_link.F '' cdx25B_annulus) Z_allObs ∧
            Disjoint (A_link.F '' cdx25B_openAnnulus) (A_base_thin.F '' cdx25B_annulus) ∧
            Disjoint K_cyl_above (A_link.F '' cdx25B_annulus) ∧
            (∀ y ∈ A_link.F '' cdx25B_annulus,
              ∃ w ∈ Metric.thickening r_tor modelPuncturedTorus4D,
                (S1.t k).torusMap j w = y ∧
                ∃ θ φ v : Euc 2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ R_1 ≤ ‖v‖ ∧ ‖v‖ < 2 ∧
                  w = torusThickMap θ φ v) := by
  intro Φ_B Φ_eff Z_allObs
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • torusBaseE0
  obtain ⟨b_q, η_s, r_tor, ε_cross, a_tgt, V_B_own, hηs0, hηs2048, hrtor0, hεc0, hεc8,
    hatgt0, hatgt1, hatgtQ, hatgt_eq, hVB_open, hVB_cd, hVB_bij, hVB_inj, hrtor_inj,
    huout_ok, hBcross_ok, hBcross_VB, hCross_safe⟩ :=
    swP1Wire03C1A_seamCross_avoidDisc (sep := sep) hCar hClear H k j hpar Φ_str u_fix
      hufix_punc hΦ_out u_av r_av huav_punc hZext_cl hZext_retAvoid
  let B_cross : Set (Euc 2) := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
  obtain ⟨r_Abase, ε_cross', ε_base, R_3, R_4, ρ_pole, δ_out, a_exit, V_base, A_base_euc, A_base,
    hrAb0, hεc'0, hεc'_le, hεb0, hR3_1, hR34, hR4_eb, hR3_ec, hR4_lt, hρpole0, hρpole_le, hδout0,
    ha_exit_seam, hBallExit_sub_Bcross, hVbase_open, hVbase_cd, hVbase_inj, hrAb_sub, hAbase_cl, hKcyl_cl,
    hBoth_disj_tor, hAbase_clear, hAbase_khi, hCross'_noBoth, hExit_Vbase, hPole_Vbase, hPole_ceil_Abase,
    hBe_V, hBe_in, hBe_out⟩ :=
    swP1Wire03C1B_retBase_and_poleCeilCyl (sep := sep) hCar hClear H k j hpar flipW Φ_str u_fix
      hufix_half hufix_punc hΦ_snd hΦ_out u_av r_av hrav0 huav_half huav_pw huav_punc
      z_pole hru0 hru_ret hρcap hRhicap hZext_cl hZext_retAvoid K_hi hKhi_cl hKhi_ret hKhi_tor hηs0 hεc0 hVB_open hVB_cd
      huout_ok (fun u hu => ⟨(hBcross_ok u hu).1, (hBcross_ok u hu).2.1⟩) hBcross_VB
      (fun u hu => by
        have h := hCross_safe u hu ((1 + ε_cross / 2) • torusBaseE0)
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]; linarith)
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]; linarith)
        exact ⟨h.2.1, h.2.2.1⟩)
  let u_in : Euc 2 := (S1.C k).u j + ((1 - η_s) * (S1.δ k).1 j) • torusBaseE0
  have huin_dist : ‖u_in - u_seam‖ = η_s * (S1.δ k).1 j := by
    dsimp only [u_in, u_seam]
    rw [show (S1.C k).u j + ((1 - η_s) * (S1.δ k).1 j) • torusBaseE0 -
      ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) = (-(η_s * (S1.δ k).1 j)) • torusBaseE0 by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_torusBaseE0, mul_one]
  refine ⟨a_tgt, r_tor, r_Abase, ε_cross', ε_base, R_3, R_4, A_base,
    hatgt0, hatgt1, hatgtQ, hrtor0, hrAb0, hεc'0, hεc'_le.trans_lt hεc8, hεb0,
    hR3_1, hR34, hR4_eb, lt_min ((lt_min_iff.mp hR4_lt).1.trans (by linarith)) (lt_min_iff.mp hR4_lt).2,
    hrtor_inj, hrAb_sub, hAbase_cl, hKcyl_cl, hBoth_disj_tor, hAbase_clear, hAbase_khi, hPole_ceil_Abase, ?_⟩
  intro L_turn hLt_bij R_1 R_2 hR1_gt1 hR1_lt_R2 hR2_le_ec' hR2_lt_R3
  obtain ⟨hψ₁_0, r_p, hrp0, hψ₁_cd, hψ₁_bij, hψ₁_good⟩ :=
    swP1Wire03C1C_collar_psi1_localDiffeo ((S1.C k).u j) b_q hδj0 hηs0 hηs2048 L_turn hLt_bij
  let ψ₁ : Euc 2 → Euc 2 := fun n =>
    (S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q (swP1Wire03AngleToChord (a_tgt + L_turn n))
  rw [← hatgt_eq] at hψ₁_0 hψ₁_cd hψ₁_bij hψ₁_good
  change ψ₁ 0 = u_in at hψ₁_0
  obtain ⟨ε_lin, C_lin, hεlin0, hClin0, hLin⟩ :=
    sub24Prot_04E_linearize_2d_frame_annulus Metric.isOpen_ball (Metric.mem_ball_self hrp0) hψ₁_cd hψ₁_bij false
  have hflip_bij : Function.Bijective (tgReflY2D flipW) :=
    Function.bijective_iff_has_inverse.mpr ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
  obtain ⟨b_pole, C_gl, hCgl1, hGL⟩ :=
    sub24Prot_04E_gl2_reframe_annulus u_in (fderiv ℝ ψ₁ 0) (tgReflY2D flipW) hψ₁_bij hflip_bij
  let r_room : ℝ := min (η_s * (S1.δ k).1 j / 4) (δ_out / 2)
  have hrroom0 : 0 < r_room := lt_min (by positivity) (half_pos hδout0)
  let lam₁ : ℝ := min (min 1 (r_p / 2)) (min ε_lin (min (r_room / (2 * C_lin)) (r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1)))))
  have hlam₁0 : 0 < lam₁ := lt_min (lt_min zero_lt_one (half_pos hrp0)) (lt_min hεlin0 (lt_min (by positivity) (by positivity)))
  let lam₂ : ℝ := min (r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1))) (r_room / 2)
  have hlam₂0 : 0 < lam₂ := lt_min (by positivity) (half_pos hrroom0)
  have hlam₂_le_δ : lam₂ ≤ δ_out :=
    ((min_le_right _ _).trans ((half_le_self hrroom0.le).trans (min_le_right _ _))).trans (half_le_self hδout0.le)
  have hlam₂_lt_δ : lam₂ < δ_out :=
    (min_le_right _ _).trans_lt ((half_lt_self hrroom0).trans_le ((min_le_right _ _).trans (half_le_self hδout0.le)))
  let R_12 : ℝ := R_1 + (R_2 - R_1) / 3; let R_15 : ℝ := R_1 + 2 * (R_2 - R_1) / 3
  have hR1_12 : R_1 < R_12 := by dsimp only [R_12]; linarith
  have hR12_15 : R_12 < R_15 := by dsimp only [R_12, R_15]; linarith
  have hR15_2 : R_15 < R_2 := by dsimp only [R_15]; linarith
  obtain ⟨A_lin, hLin_in, hLin_out, hLin_bd⟩ := hLin hlam₁0 ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith) hR1_12
  obtain ⟨A_gl, hGL_in, hGL_out, hGL_bd⟩ := hGL hlam₁0 hlam₂0 (by linarith) hR12_15
  let L_cr : Euc 2 →L[ℝ] Euc 2 := lam₂ • ((tgReflY2D flipW).comp (tgReflX2D b_pole))
  have hLcr_bij : Function.Bijective L_cr := by
    refine Function.bijective_iff_has_inverse.mpr ⟨lam₂⁻¹ • ((tgReflX2D b_pole).comp (tgReflY2D flipW)), fun v => ?_, fun v => ?_⟩
    · change lam₂⁻¹ • tgReflX2D b_pole (tgReflY2D flipW (lam₂ • tgReflY2D flipW (tgReflX2D b_pole v))) = v
      rw [map_smul, map_smul, tgReflY2D_invol, tgReflX2D_invol, smul_smul, inv_mul_cancel₀ hlam₂0.ne', one_smul]
    · change lam₂ • tgReflY2D flipW (tgReflX2D b_pole (lam₂⁻¹ • tgReflX2D b_pole (tgReflY2D flipW v))) = v
      rw [map_smul, map_smul, tgReflX2D_invol, tgReflY2D_invol, smul_smul, mul_inv_cancel₀ hlam₂0.ne', one_smul]
  obtain ⟨A_cr, hCr_in, hCr_out, hCr_bd⟩ := swP1Wire02_straightSlide_euc4 u_in a_exit L_cr hLcr_bij (by linarith) hR15_2
  obtain ⟨A_ri, hRi_in, hRi_out, hRi_bd⟩ := swP1Wire02_straightSlide_euc4 a_exit a_exit L_cr hLcr_bij (by linarith) hR2_lt_R3
  have hLcr_norm : ‖L_cr‖ ≤ lam₂ := ContinuousLinearMap.opNorm_le_bound _ hlam₂0.le fun v => by
    simp only [L_cr, smul_apply, ContinuousLinearMap.comp_apply, norm_smul, Real.norm_of_nonneg hlam₂0.le, tgReflY2D_norm, tgReflX2D_norm, le_refl]
  have hInBcross_of_uin : ∀ u : Euc 2, ‖u - u_in‖ < r_room → u ∈ Metric.ball u_seam (2 * η_s * (S1.δ k).1 j) := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm]; have htri := norm_add_le (u - u_in) (u_in - u_seam); rw [sub_add_sub_cancel] at htri
    have hr : r_room ≤ η_s * (S1.δ k).1 j / 4 := min_le_left _ _; linarith [huin_dist]
  have hInBcross_of_cr : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_cr.F z)).1 ∈ B_cross := fun z hz => by
    obtain ⟨t, ht, hdist⟩ := (hCr_bd z hz).1; rw [Metric.mem_closedBall, dist_eq_norm]
    have htri1 := norm_add_le ((euc4ToEuc2Prod (A_cr.F z)).1 - ((1 - t) • u_in + t • a_exit)) (((1 - t) • u_in + t • a_exit) - u_seam)
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_add_le ((1 - t) • (u_in - u_seam)) (t • (a_exit - u_seam))
    rw [show (1 - t) • (u_in - u_seam) + t • (a_exit - u_seam) = ((1 - t) • u_in + t • a_exit) - u_seam by module,
      norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1, huin_dist] at htri2
    have h1 : (1 - t) * (η_s * (S1.δ k).1 j) + t * ‖a_exit - u_seam‖ ≤ (3 / 2 : ℝ) * η_s * (S1.δ k).1 j := by
      nlinarith only [ht.1, ht.2, ha_exit_seam, mul_pos hηs0 hδj0]
    have h2 : lam₂ ≤ η_s * (S1.δ k).1 j / 4 := (min_le_right _ _).trans ((half_le_self hrroom0.le).trans (min_le_left _ _))
    linarith [hdist.trans hLcr_norm]
  have hInBallExit_of_ri : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_ri.F z)).1 ∈ Metric.ball a_exit δ_out := fun z hz => by
    obtain ⟨t, _, hdist⟩ := (hRi_bd z hz).1; rw [show (1 - t) • a_exit + t • a_exit = a_exit by module] at hdist
    rw [Metric.mem_ball, dist_eq_norm]; exact (hdist.trans hLcr_norm).trans_lt hlam₂_lt_δ
  have hCgl_bd : max lam₁ lam₂ * (C_gl * ‖fderiv ℝ ψ₁ 0‖) < r_room := by
    have h1 : lam₁ * (C_gl * ‖fderiv ℝ ψ₁ 0‖) < r_room := by
      have hla : lam₁ ≤ r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1))).mp hla
      nlinarith only [hmul, hlam₁0, hCgl1, hrroom0]
    have h2 : lam₂ * (C_gl * ‖fderiv ℝ ψ₁ 0‖) < r_room := by
      have hla : lam₂ ≤ r_room / (2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1)) := min_le_left _ _
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_gl * (‖fderiv ℝ ψ₁ 0‖ + 1))).mp hla
      nlinarith only [hmul, hlam₂0, hCgl1, hrroom0]
    rcases le_total lam₁ lam₂ with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]
  have hClin_bd : C_lin * lam₁ < r_room := by
    have hla : lam₁ ≤ r_room / (2 * C_lin) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_lin)).mp hla; linarith
  obtain ⟨A_lg, hLG_in, hLG_out, hLG_sub, _, hLG_bd⟩ := swP1Wire03_join_euc_vertical A_lin A_gl Metric.isOpen_ball
    (fun q => by rw [hLin_out q, hGL_in q]; simp only [Bool.false_eq_true, ↓reduceIte]; change euc2ProdToEuc4 (ψ₁ 0 + _, _) = _; rw [hψ₁_0])
    (fun z hz => (hLin_bd z hz).2) (fun z hz => (hGL_bd z hz).2)
    (fun q => hInBcross_of_uin _ ((hGL_bd _ (by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q)).1.trans_lt hCgl_bd))
    (by dsimp only [R_12]; linarith) (by dsimp only [R_12, R_15]; linarith)
  obtain ⟨A_low, hLow_in, hLow_out, hLow_sub, _, hLow_bd⟩ := swP1Wire03_join_euc_vertical A_lg A_cr Metric.isOpen_ball
    (fun q => by rw [hLG_out q, hGL_out q, hCr_in q]; simp [L_cr]) hLG_bd (fun z hz => (hCr_bd z hz).2)
    (fun q => hInBcross_of_uin _ (by
      rw [hCr_in q, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
      exact ((L_cr.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp q.1.2.2)).trans hLcr_norm)).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hrroom0))))
    (by dsimp only [R_15]; linarith) (by dsimp only [R_15]; linarith)
  obtain ⟨A_link_euc, hLk_in, hLk_out, hLk_sub, hLk_subO, hLk_bd⟩ := swP1Wire03_join_euc_vertical A_low A_ri Metric.isOpen_ball
    (fun q => by rw [hLow_out q, hCr_out q, hRi_in q]) hLow_bd (fun z hz => (hRi_bd z hz).2)
    (fun q => hInBallExit_of_ri _ (by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q))
    (by linarith) hR2_lt_R3
  have hLow_in_Bcross : ∀ w ∈ A_low.F '' cdx25B_annulus,
      (euc4ToEuc2Prod w).1 ∈ B_cross ∧ R_1 ≤ ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ R_2 := by
    rintro w ⟨z, hz, rfl⟩; refine ⟨?_, (hLow_bd z hz).1, (hLow_bd z hz).2.1⟩
    rcases hLow_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; rcases hLG_sub ⟨z₁, hz₁, rfl⟩ with (⟨w₁, hw₁, hEq1⟩ | hV1) | ⟨w₂, hw₂, hEq2⟩
      · rw [← hEq1]; exact Metric.ball_subset_closedBall (hInBcross_of_uin _ (by rw [← hψ₁_0]; exact (hLin_bd w₁ hw₁).1.trans_lt hClin_bd))
      · exact Metric.ball_subset_closedBall hV1.1
      · rw [← hEq2]; exact Metric.ball_subset_closedBall (hInBcross_of_uin _ ((hGL_bd w₂ hw₂).1.trans_lt hCgl_bd))
    · exact Metric.ball_subset_closedBall hV.1
    · rw [← hEq]; exact hInBcross_of_cr z₂ hz₂
  have hLk_in_Bcross : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_link_euc.F z)).1 ∈ B_cross ∧
      1 < ‖(euc4ToEuc2Prod (A_link_euc.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_link_euc.F z)).2‖ ≤ 1 + ε_cross := fun z hz => by
    refine ⟨?_, hR1_gt1.trans_le (hLk_bd z hz).1, (hLk_bd z hz).2.1.trans hR3_ec⟩
    rcases hLk_sub ⟨z, hz, rfl⟩ with (h1 | hV) | ⟨z₂, hz₂, hEq⟩
    · exact (hLow_in_Bcross _ h1).1
    · exact hBallExit_sub_Bcross hV.1
    · rw [← hEq]; exact hBallExit_sub_Bcross (hInBallExit_of_ri z₂ hz₂)
  have hLk_sub_VB : A_link_euc.F '' cdx25B_annulus ⊆ V_B_own := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨hu, hv1, hv2⟩ := hLk_in_Bcross z hz
    have h := (hCross_safe _ hu _ hv1 hv2).1; rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
  let A_link : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_link_euc hVB_open hVB_cd hVB_bij hVB_inj hLk_sub_VB
  obtain ⟨A_base_thin, hAbt_in, hAbt_out, hAbt_sub, _⟩ :=
    swP1Wire03_precomp_scale_refl A_base (div_pos hlam₂0 hδout0) ((div_le_one hδout0).mpr hlam₂_le_δ) b_pole
  let ρ_eff : ℝ := (lam₂ / δ_out) * ρ_pole
  let mkQs (q : attachingRegion) : attachingRegion := ⟨(q.1.1, ⟨(lam₂ / δ_out) • tgReflX2D b_pole q.1.2.1,
    mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlam₂0.le hδout0.le), tgReflX2D_norm]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.2.2) (div_nonneg hlam₂0.le hδout0.le)).trans
        (by rw [mul_one]; exact (div_le_one hδout0).mpr hlam₂_le_δ))⟩), q.2⟩
  have hInj_link : ∀ z₁, (euc4ToEuc2Prod (A_link_euc.F z₁)).1 ∈ Metric.ball a_exit δ_out →
      1 < ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ → ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ ≤ R_3 →
      ∀ w ∈ V_base, Φ_B (A_link_euc.F z₁) = Φ_eff w → A_link_euc.F z₁ = w := fun z₁ hu hv1 hv2 w hw hEq => by
    have h1V : A_link_euc.F z₁ ∈ V_base := by
      have h := (hExit_Vbase _ (Metric.ball_subset_closedBall hu) _ hv1 (by linarith)).1
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
    have hEq_eff : Φ_eff (A_link_euc.F z₁) = Φ_eff w := by
      change Φ_B (Φ_str.toEquiv (A_link_euc.F z₁)) = _
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (A_link_euc.F z₁), (hBcross_ok _ (hBallExit_sub_Bcross hu)).2.2,
        euc2ProdToEuc4_euc4ToEuc2Prod]; exact hEq
    exact hVbase_inj h1V hw hEq_eff
  refine ⟨b_pole, lam₁, ρ_eff, A_link, A_base_thin,
    hlam₁0, (min_le_left _ _).trans (min_le_left _ _), by positivity,
    (mul_le_of_le_one_left hρpole0.le ((div_le_one hδout0).mpr hlam₂_le_δ)).trans hρpole_le,
    hAbt_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; change Φ_B (A_link_euc.F (handleToEuc4 q.1)) = _
    rw [hLk_in q, hLow_in q, hLG_in q, hLin_in q]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hn_ball : lam₁ • q.1.2.1 ∈ Metric.ball (0 : Euc 2) r_p := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam₁0.le]
      exact (mul_le_of_le_one_right hlam₁0.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrp0))
    obtain ⟨ha0, ha1, hqlo, hqhi, hψ_in⟩ := hψ₁_good _ hn_ball
    rw [← swP1Wire03_angleToChord_eq ha0 ha1]
    have hcol := (hCross_safe _ (Metric.ball_subset_closedBall hψ_in) (R_1 • q.1.1.1)
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR1_gt1)
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith)).2.2.2.1
    have hqeq : sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) (ψ₁ (lam₁ • q.1.2.1)) =
        swP1Wire03AngleToChord (a_tgt + L_turn (lam₁ • q.1.2.1)) := by
      set qq := swP1Wire03AngleToChord (a_tgt + L_turn (lam₁ • q.1.2.1))
      dsimp only [ψ₁, sub24Prot_collarQInv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδj0.ne', one_smul]
      have hqp : 0 < ‖qq‖ := by linarith
      have hns : ‖swarmNeckU b_q qq‖ = 3 - 8 * ‖qq‖ := by
        unfold swarmNeckU; rw [tgReflX2D_norm, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqp.le)), mul_assoc, inv_mul_cancel₀ hqp.ne', mul_one]
      rw [hns]; unfold swarmNeckU; rw [tgReflX2D_invol, smul_smul]
      have hc : (3 - (3 - 8 * ‖qq‖)) / 8 * (3 - 8 * ‖qq‖)⁻¹ * ((3 - 8 * ‖qq‖) * ‖qq‖⁻¹) = 1 := by
        have h1 : 3 - 8 * ‖qq‖ ≠ 0 := by linarith
        field_simp [h1, hqp.ne']
        ring
      rw [hc, one_smul]
    rw [hqeq] at hcol; exact hcol
  · intro q; rw [hAbt_in q]
    have hqs_mem : handleToEuc4 (mkQs q).1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) (mkQs q)
    have hBe := (hBe_V _ hqs_mem).1; rw [hBe_in (mkQs q)] at hBe
    change Φ_B (A_link_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = A_base.F (handleToEuc4 (mkQs q).1)
    rw [hLk_out q, hRi_out q, hBe]
    have harg : a_exit + δ_out • tgReflY2D flipW (mkQs q).1.2.1 = a_exit + L_cr q.1.2.1 := by
      simp only [L_cr, mkQs, map_smul, smul_smul, mul_div_cancel₀ _ hδout0.ne', ContinuousLinearMap.comp_apply, smul_apply]
    rw [harg]
    have hinB : a_exit + L_cr q.1.2.1 ∈ B_cross := hBallExit_sub_Bcross (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((L_cr.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp q.1.2.2)).trans hLcr_norm)).trans_lt hlam₂_lt_δ)
    change Φ_B _ = Φ_B (Φ_str.toEquiv (euc2ProdToEuc4 (a_exit + L_cr q.1.2.1, R_3 • q.1.1.1)))
    rw [(hBcross_ok _ hinB).2.2]
  · intro q; rw [hAbt_out q]
    have hqs_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • (mkQs q).1.1.1, (mkQs q).1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl (mkQs q)
    change A_base.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • (mkQs q).1.1.1, (mkQs q).1.2.1)) = _
    rw [(hBe_V _ hqs_mem).1, hBe_out (mkQs q)]
    congr 2; dsimp only [mkQs, ρ_eff]; rw [map_smul, smul_smul, mul_comm ρ_pole]
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hbad
    obtain ⟨hu, hv1, hv2⟩ := hLk_in_Bcross z hz
    have hno := (hCross_safe _ hu _ hv1 hv2).2.2.2.2.2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hno; exact hno hbad
  · rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hy2
    rcases hAbt_sub hy2 with ⟨z₂, hz₂, hEq2⟩
    have hEq2' : Φ_B (A_link_euc.F z₁) = Φ_eff (A_base_euc.F z₂) := hEq2.symm.trans (hBe_V z₂ hz₂).1
    rcases hLk_subO ⟨z₁, hz₁, rfl⟩ with (hlow | hV) | ⟨z_r, hz_r, hEqr⟩
    · obtain ⟨hu, hv1, hv2⟩ := hLow_in_Bcross _ hlow
      have hno := hCross'_noBoth _ hu _ (hR1_gt1.trans_le hv1) (hv2.trans hR2_le_ec')
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hno; exact hno (Or.inl ⟨z₂, hz₂, hEq2⟩)
    · have hweq := hInj_link z₁ hV.1 (hR1_gt1.trans hV.2.1) hV.2.2.le _ (hBe_V z₂ hz₂).2.1 hEq2'
      rw [hweq] at hV; linarith [(hBe_V z₂ hz₂).2.2.1, hV.2.2]
    · have hzr : z_r ∈ cdx25B_annulus := ⟨hz_r.1, hz_r.2.1.le, hz_r.2.2⟩
      have hweq := hInj_link z₁ (by rw [← hEqr]; exact hInBallExit_of_ri z_r hzr)
        (by have h2 := (hRi_bd z_r hzr).2.1; rw [← hEqr]; linarith)
        (by rw [← hEqr]; exact (hRi_bd z_r hzr).2.2.1) _ (hBe_V z₂ hz₂).2.1 hEq2'
      have hvlt : ‖(euc4ToEuc2Prod (A_link_euc.F z₁)).2‖ < R_3 := by rw [← hEqr]; exact (hRi_bd z_r hzr).2.2.2 hz_r
      rw [hweq] at hvlt; linarith [(hBe_V z₂ hz₂).2.2.1]
  · rw [Set.disjoint_left]; rintro y (⟨_, ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩, rfl⟩ | hyKhi) ⟨z₁, hz₁, hEq1⟩
    · have huV : p2e (u, v) ∈ V_base := hPole_Vbase u hu v ((hR3_1.trans hR34).trans_le hv1) hv2
      rcases hLk_sub ⟨z₁, hz₁, rfl⟩ with (hlow | hV) | ⟨z_r, hz_r, hEqr⟩
      · obtain ⟨hu', hv1', hv2'⟩ := hLow_in_Bcross _ hlow
        have hno := hCross'_noBoth _ hu' _ (hR1_gt1.trans_le hv1') (hv2'.trans hR2_le_ec')
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hno
        exact hno (Or.inr (Or.inl ⟨p2e (u, v), ⟨(u, v), ⟨hu, hv1, hv2⟩, rfl⟩, hEq1.symm⟩))
      · have hweq := hInj_link z₁ hV.1 (hR1_gt1.trans hV.2.1) hV.2.2.le _ huV hEq1
        have h2 := hV.2.2; rw [hweq, euc4ToEuc2Prod_euc2ProdToEuc4] at h2; linarith
      · have hvle' : ‖(e2p (A_link_euc.F z₁)).2‖ ≤ R_3 := by rw [← hEqr]; exact (hRi_bd z_r hz_r).2.2.1
        have hweq := hInj_link z₁ (by rw [← hEqr]; exact hInBallExit_of_ri z_r hz_r)
          (by have h2 := (hRi_bd z_r hz_r).2.1; rw [← hEqr]; linarith) hvle' _ huV hEq1
        rw [hweq, euc4ToEuc2Prod_euc2ProdToEuc4] at hvle'; linarith
    · rcases hLk_sub ⟨z₁, hz₁, rfl⟩ with (hlow | hV) | ⟨z_r, hz_r, hEqr⟩
      · obtain ⟨hu', hv1', hv2'⟩ := hLow_in_Bcross _ hlow
        have hno := hCross'_noBoth _ hu' _ (hR1_gt1.trans_le hv1') (hv2'.trans hR2_le_ec')
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hno; change (S1.B.base k).F (S1.ρ k) (A_link_euc.F z₁) = y at hEq1
        exact hno (Or.inr (Or.inr (hEq1.symm ▸ hyKhi)))
      · have hno := (hExit_Vbase _ (Metric.ball_subset_closedBall hV.1) _ (hR1_gt1.trans hV.2.1) (by linarith [hV.2.2, hR34, hR4_eb])).2 hV.2.2.le
        have hfix := (hBcross_ok _ (hBallExit_sub_Bcross hV.1)).2.2 (e2p (A_link_euc.F z₁)).2
        change Φ_B (Φ_str.toEquiv _) ∉ _ at hno; rw [hfix, euc2ProdToEuc4_euc4ToEuc2Prod] at hno
        change Φ_B (A_link_euc.F z₁) = y at hEq1; exact hno (hEq1.symm ▸ hyKhi)
      · have hub : (e2p (A_link_euc.F z₁)).1 ∈ Metric.ball a_exit δ_out := by rw [← hEqr]; exact hInBallExit_of_ri z_r hz_r
        have hv1' : 1 < ‖(e2p (A_link_euc.F z₁)).2‖ := by have h2 := (hRi_bd z_r hz_r).2.1; rw [← hEqr]; linarith
        have hv3' : ‖(e2p (A_link_euc.F z₁)).2‖ ≤ R_3 := by rw [← hEqr]; exact (hRi_bd z_r hz_r).2.2.1
        have hno := (hExit_Vbase _ (Metric.ball_subset_closedBall hub) _ hv1' (by linarith [hR34, hR4_eb])).2 hv3'
        have hfix := (hBcross_ok _ (hBallExit_sub_Bcross hub)).2.2 (e2p (A_link_euc.F z₁)).2
        change Φ_B (Φ_str.toEquiv _) ∉ _ at hno; rw [hfix, euc2ProdToEuc4_euc4ToEuc2Prod] at hno
        change Φ_B (A_link_euc.F z₁) = y at hEq1; exact hno (hEq1.symm ▸ hyKhi)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hu, hv1, hv2⟩ := hLk_in_Bcross z hz
    have hcs := hCross_safe _ hu _ hv1 hv2; rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hcs
    set q₂ := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) (e2p (A_link_euc.F z)).1
    set v₂ := (e2p (A_link_euc.F z)).2
    have hq₂n : ‖q₂‖ < 2 := by
      have := sub24Prot_collarQInv_norm b_q hδj0 (by nlinarith [hcs.2.1]) (by nlinarith [hcs.2.2.1])
      have hdiv : (1 - 1 / 128 : ℝ) < ‖(e2p (A_link_euc.F z)).1 - (S1.C k).u j‖ / (S1.δ k).1 j :=
        (lt_div_iff₀ hδj0).mpr hcs.2.1
      change ‖q₂‖ = _ at this; linarith
    refine ⟨torusChordMap (p2e (q₂, v₂)), hcs.2.2.2.2.1, ?_,
      chordS1 (q₂ 0), chordS1 (q₂ 1), v₂,
      norm_chordS1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₂ 0).trans hq₂n.le),
      norm_chordS1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q₂ 1).trans hq₂n.le),
      (hLk_bd z hz).1, hv2.trans_lt (by linarith), by simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    change (S1.t k).torusMap j _ = Φ_B (A_link_euc.F z)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (A_link_euc.F z)]; exact hcs.2.2.2.1.symm

end UpperLinkAvoidDiscPoleCeil

#print axioms swP1Wire03C1_upperLink_and_base_avoidDisc_poleCeil

end Poincare4DModern.Core
