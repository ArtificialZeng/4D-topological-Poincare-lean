/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2B0_SingleTubeTorusShell4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Single-Index 3-Annulus Assembly Core (`SwP1Wire_03C2B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2B_SingleTubeCore4D`)

Compact (`≤ 26 KB`) core assembly over `03C1` + `03C2A` + `03C2B0` joining `B_shell`, `A_link`,
and `A_base_thin` into `A_full` while preserving `K_tor_shell`, `K_cyl_above`, and `Z_adapt` barriers.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
local notation "p2e" => euc2ProdToEuc4
local notation "e2p" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus

section SingleTubeCore03C2B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Single-tube 3-annulus core (`B_shell + A_link + A_base_thin → A_full`) with wide pole ceiling & `Z_adapt` barriers. -/
theorem swP1Wire03C2B_single_tube_core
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
      ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t k).torusMap j (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_ext)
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
    ∃ (A_full B_shell A_link A_base_thin : Cdx25B2RegularAnnulus M)
      (A_euc A_euc0 A_buf : Cdx25B2RegularAnnulus Euc4)
      (K_ang K_far : Set (Euc 2)) (b_pole : Bool)
      (r_tor r_Abase ε_sh ε_base R_v δ_r δ_eff q_eff R_1a R_1 ρ_eff R_4 : ℝ),
      let K_cyl_above := Φ_eff '' (p2e ''
        (Metric.closedBall z_pole.1 r_u_req ×ˢ {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base})) ∪ K_hi (ε_base / 2)
      let K_tor_shell := (S1.t k).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
        torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          {p | (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R_v + δ_r / 4})
      0 < r_tor ∧ 0 < r_Abase ∧ 0 < ε_sh ∧ ε_sh ≤ min r_tor r_Abase / 2 ∧
      0 < ε_base ∧ 1 < R_v - δ_eff ∧ R_v + 2 * δ_eff ≤ R_v + δ_r / 4 ∧
      R_v + δ_r / 4 < R_1a ∧ R_1a < R_1 ∧ R_1 ≤ 1 + ε_sh / 2 ∧ R_1 < min (9 / 8) R_v_cap ∧
      0 < δ_r ∧ 0 < δ_eff ∧ 0 < q_eff ∧ 0 < ρ_eff ∧ ρ_eff ≤ min r_u_req ρ_cap ∧
      1 < R_4 ∧ R_4 < 1 + ε_base ∧ R_4 < min (9 / 8) R_hi_cap ∧
      IsClosed Z_allObs ∧
      Set.InjOn ((S1.t k).torusMap j) (Metric.thickening r_tor modelPuncturedTorus4D) ∧
      (∀ a ∈ K_ang, |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8) ∧
      (∀ z ∈ cdx25B_annulus, B_shell.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F z)) ∧
        ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_1 ∧
        sub24Prot_torAngleChart (A_euc.F z) ∈ Metric.thickening r_tor modelPuncturedTorus4D) ∧
      (∀ z ∈ cdx25B_annulus,
        let a := (euc4ToEuc2Prod (A_euc0.F z)).1; let v := (euc4ToEuc2Prod (A_euc0.F z)).2
        a ∈ K_ang ∧ R_v - δ_eff ≤ ‖v‖ ∧ ‖v‖ ≤ R_1a ∧
        (R_v + δ_r / 4 < ‖v‖ ∨ 0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng)) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → R_v + δ_r / 4 < ‖v‖ ∨ 0 < s_dir * ((if isB then a 0 else a 1) - exitAng)) ∧
        (a ∈ K_far ∨ (‖a - a_start‖ < r_turn_cap ∧ 0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng))) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ →
          a ∈ K_far ∨ (‖a - a_start‖ < r_turn_cap ∧ 0 < s_dir * ((if isB then a 0 else a 1) - exitAng)))) ∧
      (∀ z ∈ cdx25B_annulus, R_1a ≤ ‖(euc4ToEuc2Prod (A_buf.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A_buf.F z)).2‖ ≤ R_1 ∧ (euc4ToEuc2Prod (A_buf.F z)).1 ∈ K_far) ∧
      (∀ a ∈ K_far, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ R_1 →
        (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_adapt) ∧
      (∀ q : attachingRegion, A_euc.F (handleToEuc4 q.1) = A_euc0.F (handleToEuc4 q.1)) ∧
      (∀ w ∈ A_euc.F '' cdx25B_annulus, w ∈ A_euc0.F '' cdx25B_annulus ∨
        (R_v + δ_r / 4 < ‖(euc4ToEuc2Prod w).2‖ ∧ (S1.t k).torusMap j (sub24Prot_torAngleChart w) ∉ Z_adapt) ∨
        w ∈ A_buf.F '' cdx25B_annulus) ∧
      (∀ q : attachingRegion, A_full.F (handleToEuc4 q.1) = B_shell.F (handleToEuc4 q.1)) ∧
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
          Φ_eff (euc2ProdToEuc4 (z_pole.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_4 • q.1.1.1))) ∧
      Disjoint (A_full.F '' Ann) Z_allObs ∧ Disjoint (B_shell.F '' Ann) K_cyl_above ∧
      Disjoint K_cyl_above (A_link.F '' Ann) ∧ Disjoint K_tor_shell (A_link.F '' Ann) ∧
      Disjoint K_tor_shell (A_base_thin.F '' Ann) ∧ Disjoint (A_link.F '' Ann) Z_adapt ∧
      Disjoint (A_base_thin.F '' Ann) Z_adapt ∧ Disjoint (A_base_thin.F '' Ann) (K_hi (ε_base / 2)) ∧
      (∀ u ∈ Metric.closedBall z_pole.1 r_u_req, ∀ v : Euc 2, R_4 < ‖v‖ → ‖v‖ ≤ 1 + ε_base →
        Φ_eff (p2e (u, v)) ∉ A_base_thin.F '' Ann) ∧
      (∀ y ∈ A_full.F '' Ann,
        y ∈ B_shell.F '' Ann ∨ (y ∉ Z_allObs ∧ y ∉ Z_adapt ∧ y ∉ K_tor_shell ∧ y ∉ K_cyl_above) ∨
        y ∈ A_link.F '' Ann ∨ y ∈ A_base_thin.F '' Ann) := by
  intro Φ_eff a_start s_dir exitAng Z_allObs
  obtain ⟨a_tgt, r_tor, r_Abase, ε_cross', ε_base, R_3, R_4, A_base,
    ht0, ht1, ht_out, hrtor0, hrAb0, hεc'0, _, hεb0, hR3_1, hR34, hR4_eb, hR4_lt,
    hrtor_inj, hrAb_sub, hAbase_cl, hKcyl_cl, hBoth_disj_tor, hAbase_clear_ZA, hAbase_khi, hPole_ceil_Abase, hMkUpper⟩ :=
    swP1Wire03C1_upperLink_and_base_avoidDisc_poleCeil (sep := sep) hCar hClear H k j hpar flipW
      Φ_str u_fix hufix_half hufix_punc hΦ_snd hΦ_out u_av r_av hrav0 huav_half huav_pw huav_punc
      z_pole hru0 hru_ret hρcap hRhicap (hZext_cl.union hZadapt_cl) (hZext_retAvoid.union_right hZadapt_retAvoid)
      K_hi hKhi_cl hKhi_ret hKhi_tor
  let K_cyl_above : Set M := Φ_eff '' (p2e ''
    (Metric.closedBall z_pole.1 r_u_req ×ˢ {v : Euc 2 | R_4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε_base})) ∪ K_hi (ε_base / 2)
  obtain ⟨O_extra, hOex_open, hOex_cor, hOex_clear⟩ :=
    swP1Wire03C2B0_corridor_openAvoid S1 k j isB sgn hZext_cl hZext_cor
  obtain ⟨K_ang, K_far, q_max, δ_max, hKang_cpt, hKfar_cpt, hKfar_sub, hqm0, hδm0,
    hKang_good, hKfar_sep, hBridge_euc⟩ :=
    swP1Wire03C2A_noBacktrack_angleBridge_euc4 isB sgn θ_exit φ_exit a_tgt hrturn0
      hθ_lo hθ_hi hφ_lt hNoBack ht0 ht1 ht_out O_extra hOex_open hOex_cor
  obtain ⟨V_tor, ε_tor, r_ad, hZallObs_cl, hVtor_open, hVtor_cd, hVtor_bij, hVtor_inj,
    hεt0, hrad0, hIn_Vtor, hK_clear_all, hKfar_clear_ad⟩ :=
    swP1Wire03C2B0_openTor_and_Vtor_adaptRoom (sep := sep) hFull hClear k j hpar isB sgn
      hKang_cpt hKfar_cpt hKfar_sub (fun a ha => let h := hKang_good a ha; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hKfar_sep hZext_cl (fun a ha => hOex_clear a (hKang_good a ha).2.2.2.2) hZadapt_cl
      hZadapt_torFar (hAbase_cl.union hKcyl_cl) hBoth_disj_tor
  let ε_sh : ℝ := min (min (min ε_tor ε_cross') (min (min (r_tor / 2) (r_Abase / 2)) (R_3 - 1)))
    (min (min (r_ad / 2) (R_v_cap - 1)) (1 / 8))
  have hεsh0 : 0 < ε_sh := lt_min (lt_min (lt_min hεt0 hεc'0) (lt_min (lt_min (by positivity) (by positivity)) (by linarith)))
    (lt_min (lt_min (half_pos hrad0) (by linarith)) (by norm_num))
  have hεsh_tor : ε_sh ≤ ε_tor := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεsh_ec' : ε_sh ≤ ε_cross' := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεsh_rtor : ε_sh ≤ r_tor / 2 := (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεsh_rAb : ε_sh ≤ r_Abase / 2 := (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεsh_R3 : ε_sh ≤ R_3 - 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεsh_rad : ε_sh ≤ r_ad / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεsh_Rvc : ε_sh ≤ R_v_cap - 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεsh_8 : ε_sh ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hεsh_minr : ε_sh ≤ min r_tor r_Abase / 2 := by
    rcases le_total r_tor r_Abase with hle | hle
    · rw [min_eq_left hle]; exact hεsh_rtor
    · rw [min_eq_right hle]; exact hεsh_rAb
  let R_v : ℝ := 1 + 3 * ε_sh / 16
  let δ_r : ℝ := min (min (ε_sh / 32) (1 / 16)) δ_max
  have hδr0 : 0 < δ_r := lt_min (lt_min (by positivity) (by norm_num)) hδm0
  have hδr_sh : δ_r ≤ ε_sh / 32 := (min_le_left _ _).trans (min_le_left _ _)
  let R_1a : ℝ := R_v + 2 * δ_r; let R_1 : ℝ := 1 + 5 * ε_sh / 16; let R_2 : ℝ := 1 + ε_sh / 2
  have hR1a_lt_R1 : R_1a < R_1 := by dsimp only [R_1a, R_1, R_v]; linarith
  obtain ⟨L_turn, hLt_bij, hLt_apply⟩ := swP1Wire03C2B0_Lturn_bijective isB sgn hqm0 (by positivity : 0 < δ_r / 8)
  obtain ⟨b_pole, lam₁, ρ_eff, A_link, A_base_thin,
    hlam₁0, hlam₁_le1, hρeff0, hρeff_le, hAbt_sub, hAlink_in, hSeam23, hAbt_out,
    hAlink_clear_ZA, hDisj23, hKcyl_disj_Alink, hAlink_rad⟩ :=
    hMkUpper L_turn hLt_bij (R_1 := R_1) (R_2 := R_2) (by dsimp only [R_1]; linarith) (by dsimp only [R_1, R_2]; linarith)
      (by dsimp only [R_2]; linarith) (by dsimp only [R_2]; linarith)
  let q_eff : ℝ := lam₁ * q_max; let δ_eff : ℝ := lam₁ * (δ_r / 8)
  have hqeff0 : 0 < q_eff := mul_pos hlam₁0 hqm0; have hδeff0 : 0 < δ_eff := mul_pos hlam₁0 (by positivity)
  have h2δeff_le : 2 * δ_eff ≤ δ_r / 4 := by dsimp only [δ_eff]; nlinarith
  obtain ⟨A_euc0, hAe0_in, hAe0_out, hAe0_far_out, hAe0_bd⟩ := hBridge_euc
    (R_v := R_v) (δ_r := δ_r) (q₁ := q_eff) (δ_qb := δ_eff) (R_hi := R_1a)
    (by dsimp only [R_v]; linarith) (by dsimp only [R_1a]; linarith) (by dsimp only [R_1a, R_v]; linarith)
    hδr0 (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _))
    hqeff0 (mul_le_of_le_one_left hqm0.le hlam₁_le1) hδeff0 (mul_le_of_le_one_left (by positivity) hlam₁_le1)
  obtain ⟨A_buf, hBuf_in, hBuf_out, hSeam0b, hBuf_bd, hBuf_open, hAe0_buf_disj⟩ :=
    swP1Wire03C2B0_buf_and_ae0_disj isB sgn L_turn hLt_bij hlam₁0 hLt_apply a_tgt
      (by dsimp only [R_1a, R_v]; linarith) hR1a_lt_R1 A_euc0 hAe0_out hAe0_far_out fun z hz => (hAe0_bd z hz).2.2.1
  let K_tor_shell : Set M := (S1.t k).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
    torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      {p | (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R_v + δ_r / 4})
  obtain ⟨hKshell_cl, hKshell_disj_Abase, hKshell_disj_Alink⟩ :=
    swP1Wire03C2B0_torShell_barrier_disj S1 k j hrtor0 hrAb0 hεsh_minr (R_v := R_v) (δ_r := δ_r) (R_1 := R_1)
      (by dsimp only [R_1, R_v]; linarith) (by dsimp only [R_1]; linarith) (by dsimp only [R_1]; linarith)
      hrtor_inj hrAb_sub hAlink_rad
  have hKfar_clear_R1 : ∀ a ∈ K_far, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ R_1 →
      (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_adapt := fun a ha v hv1 hv2 =>
    hKfar_clear_ad a ha v hv1 (hv2.trans (by dsimp only [R_1]; linarith))
  have hTorAngle_in_thick : ∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_sh →
      sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D := fun a ha v hv => by
    let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have h := Metric.thickening_mono (min_le_left r_tor r_Abase) _
      (swP1Wire03C2B0_torusThick_mem_thickening (lt_min hrtor0 hrAb0) hεsh_minr (θ := θ) (φ := φ) (hKang_good a ha).2.2.1.le hv)
    simpa [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ] using h
  let V_eb : Set Euc4 :=
    V_tor ∩ {w : Euc4 | R_v + δ_r / 4 < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_1} ∩
      sub24Prot_torAngleChart ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D ∩
      (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ⁻¹' (Z_allObs ∪ Z_adapt ∪ (A_base.F '' cdx25B_annulus ∪ K_cyl_above))ᶜ)
  have hVeb_open : IsOpen V_eb := by
    have h1 := hVtor_cd.continuousOn.isOpen_inter_preimage hVtor_open
      ((hZallObs_cl.union hZadapt_cl).union (hAbase_cl.union hKcyl_cl)).isOpen_compl
    have h2 : IsOpen (({w : Euc4 | R_v + δ_r / 4 < ‖euc4SndCLM w‖} ∩ {w : Euc4 | ‖euc4SndCLM w‖ < R_1}) ∩
        sub24Prot_torAngleChart ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D) :=
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
        (Metric.isOpen_thickening.preimage swP1Wire03C2B0_continuous_torAngleChart)
    convert h1.inter h2 using 1; ext w; simp only [V_eb, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
  have hR1_tor : R_1 ≤ 1 + ε_tor := by dsimp only [R_1]; linarith
  have hR1_sh : R_1 ≤ 1 + ε_sh := by dsimp only [R_1]; linarith
  have hRoom_eb : ∀ q : attachingRegion, A_buf.F (handleToEuc4 q.1) ∈ V_eb := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hnv : ‖(euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2‖ = R_1a := by
      rw [hBuf_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by dsimp only [R_1a, R_v]; linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hkf := (hBuf_bd _ hm).1
    refine ⟨⟨⟨?_, by rw [hnv]; dsimp only [R_1a]; linarith, by rw [hnv]; exact hR1a_lt_R1⟩, ?_⟩, ?_⟩
    · have h1 := hIn_Vtor _ (hKfar_sub hkf) _ (by rw [hnv]; linarith); rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · have h1 := hTorAngle_in_thick _ (hKfar_sub hkf) _ (by rw [hnv]; linarith); rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · rintro ((hZ | hAd) | hSp)
      · have h1 := hK_clear_all _ (hKfar_sub hkf) _ (by rw [hnv]; dsimp only [R_1a, R_v]; linarith) (by rw [hnv]; linarith)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1; exact h1 (Or.inl hZ)
      · have h1 := hKfar_clear_R1 _ hkf _ (by rw [hnv]; dsimp only [R_1a, R_v]; linarith) (by rw [hnv]; exact hR1a_lt_R1.le)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1; exact h1 hAd
      · have h1 := hK_clear_all _ (hKfar_sub hkf) _ (by rw [hnv]; dsimp only [R_1a, R_v]; linarith) (by rw [hnv]; linarith)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1; exact h1 (Or.inr hSp)
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_sub, hAe_subO⟩ := cdx25B2_join_annuli A_euc0 A_buf hVeb_open hSeam0b hAe0_buf_disj hRoom_eb
  have hAe_sub_Vtor : A_euc.F '' cdx25B_annulus ⊆ V_tor := by
    rintro _ hw; rcases hAe_sub hw with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₂, hz₂, rfl⟩
    · have h1 := hIn_Vtor _ (hAe0_bd z₁ hz₁).1 _ ((hAe0_bd z₁ hz₁).2.2.1.trans (hR1a_lt_R1.le.trans hR1_tor))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.1.1.1
    · have h1 := hIn_Vtor _ (hKfar_sub (hBuf_bd z₂ hz₂).1) _ ((hBuf_bd z₂ hz₂).2.2.trans hR1_tor)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  have hAe_rad_le : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_1 := fun z hz => by
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hAe0_bd z₁ hz₁).2.2.1.trans hR1a_lt_R1.le
    · exact hV.1.1.2.2.le
    · rw [← hEq]; exact (hBuf_bd z₂ hz₂).2.2
  have hAe_open_lt : ∀ z ∈ cdx25B_openAnnulus, ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ < R_1 := fun z hz => by
    rcases hAe_subO ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hAe0_bd z₁ hz₁).2.2.1.trans_lt hR1a_lt_R1
    · exact hV.1.1.2.2
    · rw [← hEq]; exact hBuf_open z₂ hz₂
  have hAe_sub_thick : ∀ z ∈ cdx25B_annulus, sub24Prot_torAngleChart (A_euc.F z) ∈ Metric.thickening r_tor modelPuncturedTorus4D := fun z hz => by
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; have h1 := hTorAngle_in_thick _ (hAe0_bd z₁ hz₁).1 _ ((hAe0_bd z₁ hz₁).2.2.1.trans (hR1a_lt_R1.le.trans hR1_sh))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.1.2
    · rw [← hEq]; have h1 := hTorAngle_in_thick _ (hKfar_sub (hBuf_bd z₂ hz₂).1) _ ((hBuf_bd z₂ hz₂).2.2.trans hR1_sh)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  let B_shell : Cdx25B2RegularAnnulus M := cdx25B2_postcomp_regular A_euc hVtor_open hVtor_cd hVtor_bij hVtor_inj hAe_sub_Vtor
  have hBshell_clear : Disjoint (B_shell.F '' cdx25B_annulus) (Z_allObs ∪ (A_base.F '' cdx25B_annulus ∪ K_cyl_above)) := by
    have hRv_lo : 1 < R_v - δ_eff := by dsimp only [R_v]; linarith [h2δeff_le]
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    change ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (A_euc.F z) ∉ _
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; have h1 := hK_clear_all _ (hAe0_bd z₁ hz₁).1 _ (hRv_lo.trans_le (hAe0_bd z₁ hz₁).2.1)
        ((hAe0_bd z₁ hz₁).2.2.1.trans (hR1a_lt_R1.le.trans hR1_tor)); rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · rintro (hZ | hSp); exact hV.2 (Or.inl (Or.inl hZ)); exact hV.2 (Or.inr hSp)
    · rw [← hEq]; have h1 := hK_clear_all _ (hKfar_sub (hBuf_bd z₂ hz₂).1) _
        ((by dsimp only [R_1a, R_v]; linarith : 1 < R_1a).trans_le (hBuf_bd z₂ hz₂).2.1)
        ((hBuf_bd z₂ hz₂).2.2.trans hR1_tor); rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  have hSeam12 : ∀ q : attachingRegion, B_shell.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_link.F (handleToEuc4 q.1) := fun q => by
    change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hAe_out q, hBuf_out q, hAlink_in q]; congr 2; rw [map_smul]
  have hDisj12 : Disjoint (B_shell.F '' cdx25B_openAnnulus) (A_link.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hyL
    have hlt1 := hAe_open_lt z₁ hz₁
    obtain ⟨w₂, hw₂_th, hEq2, θ₂, φ₂, v₂, hθ₂, hφ₂, hv₂_ge, hv₂_lt2, rfl⟩ := hAlink_rad _ hyL
    have hveq := swP1Wire03_torusThick_snd_eq
      (θ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z₁)).1 0) torusBaseE0)
      (φ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z₁)).1 1) torusBaseE0)
      (v₁ := (euc4ToEuc2Prod (A_euc.F z₁)).2) (v₂ := v₂)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
      hθ₂ hφ₂ (hlt1.trans (by dsimp only [R_1]; linarith)) hv₂_lt2
      (by simpa [sub24Prot_torAngleChart] using hrtor_inj (hAe_sub_thick z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩) hw₂_th hEq2.symm)
    rw [hveq] at hlt1; linarith
  have hSubZA : ∀ S : Set M, Disjoint S ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
      v6StepDKbB Qv ∪ (Z_ext ∪ Z_adapt)) → Disjoint S Z_allObs ∧ Disjoint S Z_adapt := fun _ h =>
    ⟨h.mono_right (fun _ hy => by rcases hy with ((((h1 | h2) | h3) | h4) | h5); exact Or.inl (Or.inl (Or.inl (Or.inl h1))); exact Or.inl (Or.inl (Or.inl (Or.inr h2))); exact Or.inl (Or.inl (Or.inr h3)); exact Or.inl (Or.inr h4); exact Or.inr (Or.inl h5)),
     h.mono_right (fun _ hy => Or.inr (Or.inr hy))⟩
  have hAbase_clear' := hSubZA _ hAbase_clear_ZA
  have hAlink_clear' := hSubZA _ hAlink_clear_ZA
  let V₁ : Set M := (Z_allObs ∪ Z_adapt ∪ A_base.F '' cdx25B_annulus ∪ K_tor_shell ∪ K_cyl_above)ᶜ
  let V₂ : Set M := (Z_allObs ∪ Z_adapt ∪ K_tor_shell ∪ K_cyl_above)ᶜ
  have hV₁_open : IsOpen V₁ := ((((hZallObs_cl.union hZadapt_cl).union hAbase_cl).union hKshell_cl).union hKcyl_cl).isOpen_compl
  have hV₂_open : IsOpen V₂ := (((hZallObs_cl.union hZadapt_cl).union hKshell_cl).union hKcyl_cl).isOpen_compl
  have hRoom₁ : ∀ q : attachingRegion, A_link.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    have hm1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hm2 := cdx25B2_param_mem (by norm_num) le_rfl q
    rintro ((((hZ | hAd) | hAb) | hKs) | hCy)
    · exact Set.disjoint_left.mp hAlink_clear'.1 ⟨_, hm1, rfl⟩ hZ
    · exact Set.disjoint_left.mp hAlink_clear'.2 ⟨_, hm1, rfl⟩ hAd
    · rw [← hSeam12 q] at hAb; exact Set.disjoint_left.mp hBshell_clear ⟨_, hm2, rfl⟩ (Or.inr (Or.inl hAb))
    · exact Set.disjoint_left.mp hKshell_disj_Alink hKs ⟨_, hm1, rfl⟩
    · exact Set.disjoint_left.mp hKcyl_disj_Alink hCy ⟨_, hm1, rfl⟩
  have hRoom₂ : ∀ q : attachingRegion, A_base_thin.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    have hm1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hm2 := cdx25B2_param_mem (by norm_num) le_rfl q
    rintro (((hZ | hAd) | hKs) | hCy)
    · exact Set.disjoint_left.mp (hAbase_clear'.1.mono_left hAbt_sub) ⟨_, hm1, rfl⟩ hZ
    · exact Set.disjoint_left.mp (hAbase_clear'.2.mono_left hAbt_sub) ⟨_, hm1, rfl⟩ hAd
    · exact Set.disjoint_left.mp (hKshell_disj_Abase.mono_right hAbt_sub) hKs ⟨_, hm1, rfl⟩
    · rw [← hSeam23 q] at hCy; exact Set.disjoint_left.mp hKcyl_disj_Alink hCy ⟨_, hm2, rfl⟩
  have hDisj13 : Disjoint (B_shell.F '' cdx25B_annulus ∪ V₁) (A_base_thin.F '' cdx25B_annulus) :=
    ((hBshell_clear.mono_right (subset_union_left.trans subset_union_right)).mono_right hAbt_sub).union_left
      (disjoint_compl_left.mono_right (hAbt_sub.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
  obtain ⟨A_full, hFull_in, hFull_out, hFull_sub, _, _⟩ :=
    sub24_08D_join_three_regular_annuli B_shell A_link A_base_thin hV₁_open hV₂_open
      hSeam12 hSeam23 hDisj12 hDisj13 hDisj23 hRoom₁ hRoom₂
  have hFull_clear : Disjoint (A_full.F '' cdx25B_annulus) Z_allObs := by
    refine Set.disjoint_left.mpr fun y hy hbad => ?_
    rcases hFull_sub hy with (((hB | hV1) | hL) | hV2) | hAb
    · exact Set.disjoint_left.mp hBshell_clear hB (Or.inl hbad)
    · exact hV1 (Or.inl (Or.inl (Or.inl (Or.inl hbad))))
    · exact Set.disjoint_left.mp hAlink_clear'.1 hL hbad
    · exact hV2 (Or.inl (Or.inl (Or.inl hbad)))
    · exact Set.disjoint_left.mp (hAbase_clear'.1.mono_left hAbt_sub) hAb hbad
  refine ⟨A_full, B_shell, A_link, A_base_thin, A_euc, A_euc0, A_buf, K_ang, K_far, b_pole,
    r_tor, r_Abase, ε_sh, ε_base, R_v, δ_r, δ_eff, q_eff, R_1a, R_1, ρ_eff, R_4,
    hrtor0, hrAb0, hεsh0, hεsh_minr, hεb0, by dsimp only [R_v]; linarith [h2δeff_le],
    by linarith [h2δeff_le], by dsimp only [R_1a]; linarith, hR1a_lt_R1, by dsimp only [R_1]; linarith,
    lt_min (by dsimp only [R_1]; linarith [hεsh_8]) (by dsimp only [R_1]; linarith [hεsh_Rvc]),
    hδr0, hδeff0, hqeff0, hρeff0, hρeff_le, hR3_1.trans hR34, hR4_eb, hR4_lt,
    hZallObs_cl, hrtor_inj, fun a ha => ⟨(hKang_good a ha).1, (hKang_good a ha).2.1⟩,
    fun z hz => ⟨rfl, hAe_rad_le z hz, hAe_sub_thick z hz⟩,
    hAe0_bd, fun z hz => ⟨(hBuf_bd z hz).2.1, (hBuf_bd z hz).2.2, (hBuf_bd z hz).1⟩,
    hKfar_clear_R1, hAe_in, fun w hw => by
      rcases hAe_sub hw with (h0 | hV) | hB
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨hV.1.1.2.1, fun hAd => hV.2 (Or.inl (Or.inr hAd))⟩)
      · exact Or.inr (Or.inr hB),
    hFull_in, fun q => by rw [hFull_in q]; change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (handleToEuc4 q.1))) = _; rw [hAe_in q, hAe0_in q],
    fun q => by rw [hFull_out q, hAbt_out q], hFull_clear,
    hBshell_clear.mono_right (subset_union_right.trans subset_union_right), hKcyl_disj_Alink,
    hKshell_disj_Alink, hKshell_disj_Abase.mono_right hAbt_sub, hAlink_clear'.2, hAbase_clear'.2.mono_left hAbt_sub,
    hAbase_khi.mono_left hAbt_sub,
    fun u hu v hv1 hv2 hmem => hPole_ceil_Abase u hu v hv1 hv2 (hAbt_sub hmem),
    fun y hy => by
      rcases hFull_sub hy with (((hB | hV1) | hL) | hV2) | hAb
      · exact Or.inl hB
      · exact Or.inr (Or.inl ⟨fun h => hV1 (Or.inl (Or.inl (Or.inl (Or.inl h)))),
          fun h => hV1 (Or.inl (Or.inl (Or.inl (Or.inr h)))),
          fun h => hV1 (Or.inl (Or.inr h)), fun h => hV1 (Or.inr h)⟩)
      · exact Or.inr (Or.inr (Or.inl hL))
      · exact Or.inr (Or.inl ⟨fun h => hV2 (Or.inl (Or.inl (Or.inl h))),
          fun h => hV2 (Or.inl (Or.inl (Or.inr h))),
          fun h => hV2 (Or.inl (Or.inr h)), fun h => hV2 (Or.inr h)⟩)
      · exact Or.inr (Or.inr (Or.inr hAb))⟩

end SingleTubeCore03C2B

#print axioms swP1Wire03C2B_single_tube_core

end Poincare4DModern.Core
