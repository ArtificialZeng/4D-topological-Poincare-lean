/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A3_BendAdaptDisjAndHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Master 3-Segment Splice (`SwFinal_InstB_03A`)
`SwFinal_99B`-independent master splice (`A_bend → A_adapt → A_ext`) discharging `SwFinalInstBPack`,
`0 < ρ_0 i ≤ ρ_eff i`, `hIn₀_poleRim`, `hIn₀_cylCeiling`, `hIn₀_disj_otherKslot`, and `hIn₀_disj_ownAbove`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "Ann" => cdx25B_annulus
local notation "Usub" => swFinalGroupA4Usub

section Step2MasterSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Step 2 master 3-segment splice (`A_bend → A_adapt → A_ext`). -/
theorem swFinalInstB03A_splice_to_step2_pack
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    -- Step 0 shared straightened pole/slot data
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ : Qv.Q.S.κ → ℝ) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (K_out_slot : Bool × S2BPuncIdx Sel → Set M) (Z_out_env : Set M)
    (hZout_cl : IsClosed Z_out_env)
    (hKslot_sub_Z : ∀ i, K_out_slot i ⊆ Z_out_env)
    -- Step 1 base/dock/bend supply
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    {ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ) (σ_n : S2BPuncIdx Sel → Bool)
    (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hParams : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4 ∧ 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧
      0 < scale p ∧ scale p ≤ 1 / 8192 ∧ 0 < dv_fac p ∧ dv_fac p ≤ 1)
    (hΦ_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub)
    (hΦ_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z))
    (hΦ_inj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub)
    (hΦ_pw : Pairwise (Disjoint on fun p => Φ_sub p '' swFinalGroupA4Usub))
    (hΦ_clear : ∀ p, Disjoint (Φ_sub p '' swFinalGroupA4Usub) (swFinalE1ThinDonorUnion R ∪ Z_out_env))
    (hStrip_Uslot : ∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ swFinalGroupA4Usub,
      (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) →
      1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 →
      Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hΦ_eval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (if swFinalGroupA4IsB Sel p then
            torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
              (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
              ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d)
          else
            torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
              (rotAngle2D s₂ torusAntiE0)
              ((1 + c_tot p * (r_v - 1)) • u_d)))
    (hRim_bend : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_bend (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hBend_outerRim : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub i.2 (euc2ProdToEuc4
        (WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, swFinalSeamAB_s2Bend i.1],
         (67 / 64 + (if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1) •
           tgReflX2D i.1 q.1.1.1)))
    (hBend_pw : Pairwise (Disjoint on fun i => (A_bend i).F '' cdx25B_annulus))
    (hBend_Uslot : ∀ i, (A_bend i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hBend_clear : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R ∪ Z_out_env))
    (hBend_inU : ∀ i, ∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_bend i).F z = Φ_sub i.2 w ∧
      (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) ∧
      1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
      (z ∈ cdx25B_openAnnulus → (if i.1 then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend i.1) < 0))
    (hBase_dockStripClear : ∀ p x (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
      1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∉ swFinalBasePunc C u δ x)
    -- `SwP1Wire_03C3` exterior raw wire supply (`A_ext_raw`)
    (flipW b_pole : Bool × S2BPuncIdx Sel → Bool)
    (z_p : Bool × S2BPuncIdx Sel → Euc 2)
    (R_v δ_eff q_eff ρ_eff R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ)
    (A_ext_raw : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hExt_params : ∀ i : Bool × S2BPuncIdx Sel,
      1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 1 + c_tot i.2 / 16 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧ 0 < ρ_eff i)
    (hExt_pw : Pairwise (Disjoint on fun i => (A_ext_raw i).F '' cdx25B_annulus))
    (hExt_Uslot : ∀ i, (A_ext_raw i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hExt_thinD : ∀ i, Disjoint ((A_ext_raw i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R))
    (hExt_allBase : ∀ i x, Disjoint ((A_ext_raw i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hExt_otherKslot : ∀ i j, j ≠ i → Disjoint ((A_ext_raw i).F '' cdx25B_annulus) (K_out_slot j))
    (hExt_ownAbove : ∀ i : Bool × S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel i.2;
      Disjoint ((A_ext_raw i).F '' cdx25B_annulus) (K_out_slot i \
        (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x₀ l).1‖ ≤ δ₀ l ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_0 i * (S1.ρ l).1})))
    (hExt_otherZadapt : ∀ i j, j ≠ i →
      Disjoint ((A_ext_raw i).F '' cdx25B_annulus) (swFinalInstB03AZadapt Φ_sub A_bend j))
    (hExt_inRim : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      let isB := swFinalGroupA4IsB Sel i.2;
      let θ_exit := swFinalSeamAB_thetaExit isB i.1 (t_p i.2);
      let φ_exit := swFinalSeamAB_phiExit isB i.1 (t_p i.2);
      (A_ext_raw i).F (handleToEuc4 q.1) =
        (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2
          (if isB then
            torusThickMap (rotAngle2D θ_exit torusBaseE0)
              (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
              ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
              (rotAngle2D φ_exit torusBaseE0)
              ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)))
    (hExt_poleRim : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2;
      (A_ext_raw i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4
          (z_p i + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
           (R_0 i * (S1.ρ l).1) • q.1.1.1)))
    (hExt_ceil : ∀ i : Bool × S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel i.2;
      ∀ u' ∈ Metric.closedBall (z_p i) (r_u_ceil i), ∀ v' : Euc 2,
        R_0 i < ‖v'‖ → ‖v'‖ ≤ R_0 i + δ_ceil i →
          ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4 (u', (S1.ρ l).1 • v')) ∉
            (A_ext_raw i).F '' cdx25B_annulus)
    (hCeil_sub_Zout : ∀ i : Bool × S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel i.2;
      ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
        {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.closedBall (z_p i) (r_u_ceil i) ∧
          R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (R_0 i + δ_ceil i) * (S1.ρ l).1} ⊆
        Z_out_env)
    (hExt_dich : ∀ i : Bool × S2BPuncIdx Sel, ∀ z ∈ cdx25B_annulus,
      (A_ext_raw i).F z ∉ swFinalInstB03AZadapt Φ_sub A_bend i ∨
        let isB := swFinalGroupA4IsB Sel i.2;
        ∃ a v : Euc 2,
          ‖a - WithLp.toLp 2 ![swFinalSeamAB_thetaExit isB i.1 (t_p i.2), swFinalSeamAB_phiExit isB i.1 (t_p i.2)]‖ <
            min (lam i.2 / 16) (1 / 64) ∧
          R_v i - δ_eff i ≤ ‖v‖ ∧ ‖v‖ < 1 + c_tot i.2 / 16 ∧
          0 ≤ (if i.1 then (1 : ℝ) else -1) *
            ((if isB then a 0 else a 1) -
              (if isB then swFinalSeamAB_thetaExit isB i.1 (t_p i.2) else swFinalSeamAB_phiExit isB i.1 (t_p i.2))) ∧
          (A_ext_raw i).F z = (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2
            (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))) :
    let J := Bool × S2BPuncIdx Sel;
    let flipW_eff (i : J) : Bool := flipW i == σ_n i.2;
    let b_u (i : J) : Bool := swFinalSeamAB_flankRefl (swFinalGroupA4IsB Sel i.2) i.1;
    ∃ (ρ_0 : J → ℝ) (A_in₀ : J → Cdx25B2RegularAnnulus M),
      SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀ ∧
      (∀ i, 0 < ρ_0 i ∧ ρ_0 i ≤ ρ_eff i) ∧
      (∀ (i : J) (q : attachingRegion), let l := cdxAstra25_partnerBase Sel i.2;
        (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4
            (z_p i + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
             (R_0 i * (S1.ρ l).1) • tgReflX2D (b_u i) q.1.1.1))) ∧
      (∀ i : J, let l := cdxAstra25_partnerBase Sel i.2;
        ∀ u' ∈ Metric.closedBall (z_p i) (r_u_ceil i), ∀ v' : Euc 2,
          R_0 i < ‖v'‖ → ‖v'‖ ≤ R_0 i + δ_ceil i →
            ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4 (u', (S1.ρ l).1 • v')) ∉
              (A_in₀ i).F '' cdx25B_annulus) ∧
      (∀ i j, j ≠ i → Disjoint ((A_in₀ i).F '' cdx25B_annulus) (K_out_slot j)) ∧
      (∀ i : J, let l := cdxAstra25_partnerBase Sel i.2;
        Disjoint ((A_in₀ i).F '' cdx25B_annulus) (K_out_slot i \
          (((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
            {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x₀ l).1‖ ≤ δ₀ l ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_0 i * (S1.ρ l).1}))) := by
  classical
  intro J flipW_eff b_u
  let τ (i : J) : ℝ := min 1 (lam i.2 / (16 * q_eff i))
  have hτ0 (i : J) : 0 < τ i := lt_min zero_lt_one (div_pos (hParams i.2).1 (by linarith [(hExt_params i).2.2.2.1]))
  have hτ1 (i : J) : τ i ≤ 1 := min_le_left _ _
  have hτq_lt (i : J) : (τ i * q_eff i) / lam i.2 < 1 / 8 := by
    have hq0 := (hExt_params i).2.2.2.1; have hlam0 := (hParams i.2).1
    have hm : τ i * q_eff i ≤ lam i.2 / 16 := by
      calc τ i * q_eff i ≤ (lam i.2 / (16 * q_eff i)) * q_eff i := mul_le_mul_of_nonneg_right (min_le_right _ _) hq0.le
        _ = lam i.2 / 16 := by field_simp
    rw [div_lt_iff₀ hlam0]; linarith
  choose A_ext hExt_sub _ hExt_in hExt_out using fun i : J =>
    swFinalSeamAB_precomp_wire_scaleAndFlank (A_ext_raw i)
      ((S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2)
      ((Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap ∘ (Φ_l (cdxAstra25_partnerBase Sel i.2)).toEquiv)
      (swFinalGroupA4IsB Sel i.2) i.1 (σ_n i.2) (flipW i) (b_pole i)
      (swFinalSeamAB_thetaExit (swFinalGroupA4IsB Sel i.2) i.1 (t_p i.2))
      (swFinalSeamAB_phiExit (swFinalGroupA4IsB Sel i.2) i.1 (t_p i.2))
      (R_v i) (δ_eff i) (q_eff i) (ρ_eff i) (R_0 i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1)
      (z_p i) (hExt_inRim i) (hExt_poleRim i) (hτ0 i) (hτ1 i)
  choose A_adapt hAd_in hAd_out hAd_box using fun i : J =>
    swFinalInstB03A_lift_adapter_generalDv (Φ_sub i.2)
      ((S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2)
      (swFinalGroupA4IsB Sel i.2) i.1 (σ_n i.2) (R_v := R_v i)
      (hParams i.2).1 (hParams i.2).2.2.1 (hParams i.2).2.2.2.2.1 (hParams i.2).2.2.2.2.2.1
      (hParams i.2).2.2.2.2.2.2.1 (hParams i.2).2.2.2.2.2.2.2
      (mul_pos (hτ0 i) (hExt_params i).2.2.2.1) (hτq_lt i)
      (mul_pos (hτ0 i) (hExt_params i).2.2.1)
      (by have := (hExt_params i).1; have := (hExt_params i).2.2.1; nlinarith [hτ1 i])
      (by have := (hExt_params i).2.1; have := (hExt_params i).2.2.1; nlinarith [hτ0 i, hτ1 i])
      (hΦ_cd i.2) (hΦ_bij i.2) (hΦ_inj i.2) (hΦ_eval i.2)
  let U_slot (i : J) : Set M := swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i
  have hUslot_open (i : J) : IsOpen (U_slot i) := (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).1
  have hUslot_sub_N (i : J) : U_slot i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) :=
    (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  have hOpen_sub : cdx25B_openAnnulus ⊆ Ann := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩
  have hAd_sub_Zadapt (i : J) : (A_adapt i).F '' Ann ⊆ swFinalInstB03AZadapt Φ_sub A_bend i := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, _, hEq, hw0, hw1, hgt1, hlt17, _, _⟩ := hAd_box i z hz
    exact Or.inr ⟨w, ⟨hw0, hw1, hgt1.le, hlt17.le⟩, hEq.symm⟩
  have hAd_Uslot (i : J) : (A_adapt i).F '' Ann ⊆ U_slot i := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hwU, hEq, _, hw1, hgt1, hlt17, _, _⟩ := hAd_box i z hz
    rw [hEq]; refine hStrip_Uslot i w hwU ?_ hgt1 hlt17
    cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1 ⊢ <;> constructor <;> linarith [hw1.1, hw1.2]
  have hAd_clear (i : J) : Disjoint ((A_adapt i).F '' Ann) (swFinalE1ThinDonorUnion R ∪ Z_out_env) :=
    (hΦ_clear i.2).mono_left fun _ ⟨z, hz, hEq⟩ => by
      obtain ⟨w, hwU, hAw, _⟩ := hAd_box i z hz; exact ⟨w, hwU, hAw.symm.trans hEq⟩
  have hAd_allBase (i : J) (x : SwFinalGroupFPosIdx Sel) :
      Disjoint ((A_adapt i).F '' Ann) (swFinalBasePunc C u δ x) :=
    Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hx => by
      obtain ⟨w, hwU, hAw, _, hw1, hgt1, hlt17, _, _⟩ := hAd_box i z hz
      have habs : 3 / 8 < |w 1| ∧ |w 1| < 5 / 8 := by
        cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1
        · rw [abs_of_neg (by linarith [hw1.2])]; constructor <;> linarith [hw1.1, hw1.2]
        · rw [abs_of_pos (by linarith [hw1.1])]; constructor <;> linarith [hw1.1, hw1.2]
      exact hBase_dockStripClear i.2 x w hwU habs.1 habs.2 hgt1 hlt17 (hAw ▸ hEq ▸ hx)
  obtain ⟨hAd_pw, hBend_otherAdapt, hBend_open_ownAdapt⟩ :=
    swFinalInstB03A_adapt_and_bend_disj Φ_sub A_bend A_adapt hΦ_inj hΦ_pw
      (fun i z hz => let ⟨w, hwU, hBw, hw1, _, _, hopen⟩ := hBend_inU i z hz; ⟨w, hwU, hBw, hw1, hopen⟩)
      (fun i z hz => let ⟨w, hwU, hAw, _, hw1, _⟩ := hAd_box i z hz; ⟨w, hwU, hAw, hw1⟩)
  have hBend_ownExt (i : J) : Disjoint ((A_bend i).F '' Ann) ((A_ext i).F '' Ann) :=
    (swFinalInstB03A_bend_ownExt_disj C u δ hCollar t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend A_ext_raw R_v δ_eff i
      (hParams i.2) (hExt_params i).1 (hΦ_inj i.2) (hΦ_eval i.2) hRim_bend (hBend_outerRim i) (hBend_inU i)
      (hExt_allBase i (swFinalGroupF_owner Sel i)) (hExt_dich i)).mono_right (hExt_sub i)
  have hAdapt_open_ownExt (i : J) : Disjoint ((A_adapt i).F '' cdx25B_openAnnulus) ((A_ext i).F '' Ann) :=
    (swFinalInstB03A_bend_adapt_disj_ext (Φ_sub i.2)
      ((S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2)
      (swFinalGroupA4IsB Sel i.2) i.1 (hParams i.2).1 (hParams i.2).2.2.1 (hΦ_inj i.2) (hΦ_eval i.2)
      (A_adapt i) (A_ext_raw i) (S_dom := cdx25B_openAnnulus)
      (fun z hz => by
        obtain ⟨w, hwU, hAw, _, _, _, _, _, hlt⟩ := hAd_box i z (hOpen_sub hz)
        exact ⟨w, hwU, hAw, hlt hz.2.1⟩)
      (fun z hz => by
        rcases hExt_dich i z hz with hnot | ⟨a, v, ha, hvlo, hvhi, hdir, hT⟩
        · exact Or.inl fun hm => hnot (hAd_sub_Zadapt i (Set.image_mono hOpen_sub hm))
        · exact Or.inr ⟨a, v, ha, lt_of_lt_of_le (hExt_params i).1 hvlo, hvhi, hdir, hT⟩)).mono_right (hExt_sub i)
  have hBend_otherExt (i j : J) (hji : j ≠ i) : Disjoint ((A_bend i).F '' Ann) ((A_ext j).F '' Ann) :=
    ((hExt_otherZadapt j i hji.symm).mono_left (hExt_sub j)).symm.mono_left subset_union_left
  have hAdapt_otherExt (i j : J) (hji : j ≠ i) : Disjoint ((A_adapt i).F '' Ann) ((A_ext j).F '' Ann) :=
    ((hExt_otherZadapt j i hji.symm).mono_left (hExt_sub j)).symm.mono_left (hAd_sub_Zadapt i)
  have hBend_lf : LocallyFinite (fun i : J => (A_bend i).F '' Ann) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hBend_Uslot i).trans (hUslot_sub_N i)
  have hAd_lf : LocallyFinite (fun i : J => (A_adapt i).F '' Ann) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => (hAd_Uslot i).trans (hUslot_sub_N i)
  have hExt_lf : LocallyFinite (fun i : J => (A_ext i).F '' Ann) :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i => ((hExt_sub i).trans (hExt_Uslot i)).trans (hUslot_sub_N i)
  have hExt_pw' : Pairwise (Disjoint on fun i : J => (A_ext i).F '' Ann) :=
    fun _ _ hij => (hExt_pw hij).mono (hExt_sub _) (hExt_sub _)
  have hThinD_cl : IsClosed (swFinalE1ThinDonorUnion R) := (swFinalE1_donorUnions_closed_and_clear hGood.h04A).2.1
  have hBases_cl : IsClosed (⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x) :=
    swFinalInstB03A_baseAll_isClosed C u δ hBase_lf
  let Z_all : Set M := swFinalE1ThinDonorUnion R ∪ ⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x
  have hZall_cl : IsClosed Z_all := hThinD_cl.union hBases_cl
  have hAllExt_cl : IsClosed (⋃ j : J, (A_ext j).F '' Ann) :=
    hExt_lf.isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_ext j)).isClosed
  let W_ba (i : J) : Set M := Z_out_envᶜ ∩ (⋃ j : J, (A_ext j).F '' Ann)ᶜ
  have hWba_open (i : J) : IsOpen (W_ba i) := hZout_cl.isOpen_compl.inter hAllExt_cl.isOpen_compl
  have hAd_disj_Zall (i : J) : Disjoint ((A_adapt i).F '' Ann) Z_all :=
    Disjoint.union_right ((hAd_clear i).mono_right subset_union_left)
      (disjoint_iUnion_right.mpr (hAd_allBase i))
  have hExt_disj_Zall (i : J) : Disjoint ((A_ext i).F '' Ann) Z_all :=
    Disjoint.mono_left (hExt_sub i)
      (Disjoint.union_right (hExt_thinD i) (disjoint_iUnion_right.mpr (hExt_allBase i)))
  -- Pass 1: `A_bend + A_adapt → A_ba`
  obtain ⟨A_ba, V_ba, hba_in, hba_out, hba_pw, hba_lf, hba_sub, hba_open, hba_strict, hVba_Z, hVba_W, -, -⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r (swFinalGroupF_slot Sel)
      (swFinalGroupF_hSlot_inj Sel) hZall_cl (fun _ => ∅) (fun _ => isClosed_empty)
      (fun _ => Set.univ) (fun _ => isOpen_univ)
      U_slot W_ba hUslot_open hWba_open A_bend A_adapt
      (fun i q => (hBend_outerRim i q).trans (hAd_in i q).symm)
      hBend_pw hBend_lf hAd_pw hAd_lf hBend_open_ownAdapt hBend_otherAdapt
      hAd_disj_Zall (fun _ _ => Set.disjoint_empty _) (fun _ _ => subset_univ _) hAd_Uslot
      (fun i q => by
        have hmA : (A_adapt i).F (handleToEuc4 q.1) ∈ (A_adapt i).F '' cdx25B_annulus :=
          ⟨_, by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q, rfl⟩
        have hmB : (A_adapt i).F (handleToEuc4 q.1) ∈ (A_bend i).F '' cdx25B_annulus :=
          ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, (hBend_outerRim i q).trans (hAd_in i q).symm⟩
        refine ⟨Set.disjoint_left.mp ((hAd_clear i).mono_right subset_union_right) hmA, fun hU => ?_⟩
        rcases mem_iUnion.mp hU with ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji; exact Set.disjoint_left.mp (hBend_ownExt j) hmB hj
        · exact Set.disjoint_left.mp (hBend_otherExt i j hji) hmB hj)
  -- Pass 2: `A_ba + A_ext → A_in₀`
  let W_ae (i : J) : Set M := Z_out_envᶜ
  have hWae_open (i : J) : IsOpen (W_ae i) := hZout_cl.isOpen_compl
  have hba_open_ownExt (i : J) : Disjoint ((A_ba i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hba_open i) (Disjoint.union_left (Disjoint.union_left (hBend_ownExt i)
      (Set.disjoint_left.mpr fun _ hV hE => (hVba_W i hV).2.2 (mem_iUnion.mpr ⟨i, hE⟩))) (hAdapt_open_ownExt i))
  have hba_otherExt (i j : J) (hji : j ≠ i) : Disjoint ((A_ba i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hba_sub i) (Disjoint.union_left (Disjoint.union_left (hBend_otherExt i j hji)
      (Set.disjoint_left.mpr fun _ hV hE => (hVba_W i hV).2.2 (mem_iUnion.mpr ⟨j, hE⟩))) (hAdapt_otherExt i j hji))
  obtain ⟨A_in₀, V_ae, hin_in, hin_out, hin_pw, _, hin_sub, _, hin_strict, hVae_Z, hVae_W, -, -⟩ :=
    swFinalGroupB_join_annulus_family P.continuous_r P.proper_r (swFinalGroupF_slot Sel)
      (swFinalGroupF_hSlot_inj Sel) hZall_cl (fun _ => ∅) (fun _ => isClosed_empty)
      (fun _ => Set.univ) (fun _ => isOpen_univ)
      U_slot W_ae hUslot_open hWae_open A_ba A_ext
      (fun i q => (hba_out i q).trans ((hAd_out i q).trans (hExt_in i q).symm))
      hba_pw hba_lf hExt_pw' hExt_lf hba_open_ownExt hba_otherExt
      hExt_disj_Zall (fun _ _ => Set.disjoint_empty _) (fun _ _ => subset_univ _)
      (fun i => (hExt_sub i).trans (hExt_Uslot i))
      (fun i q => by
        have hmA : (A_ext i).F (handleToEuc4 q.1) ∈ (A_adapt i).F '' cdx25B_annulus :=
          ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, (hAd_out i q).trans (hExt_in i q).symm⟩
        exact Set.disjoint_left.mp ((hAd_clear i).mono_right subset_union_right) hmA)
  have hIn_sub_parts (i : J) : (A_in₀ i).F '' cdx25B_annulus ⊆
      (A_bend i).F '' cdx25B_annulus ∪ (A_adapt i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
        (V_ba i ∪ V_ae i) := fun y hy => by
    rcases hin_sub i hy with (hba | hVae) | hE
    · rcases hba_sub i hba with (hB | hVba) | hA
      · exact Or.inl (Or.inl (Or.inl hB))
      · exact Or.inr (Or.inl hVba)
      · exact Or.inl (Or.inl (Or.inr hA))
    · exact Or.inr (Or.inr hVae)
    · exact Or.inl (Or.inr hE)
  have hIn_Uslot (i : J) : (A_in₀ i).F '' cdx25B_annulus ⊆ U_slot i :=
    (hIn_sub_parts i).trans (union_subset
      (union_subset (union_subset (hBend_Uslot i) (hAd_Uslot i)) ((hExt_sub i).trans (hExt_Uslot i)))
      (union_subset (fun _ h => (hVba_W i h).1) (fun _ h => (hVae_W i h).1)))
  have hIn_thinD (i : J) : Disjoint ((A_in₀ i).F '' cdx25B_annulus) (swFinalE1ThinDonorUnion R) :=
    Disjoint.mono_left (hIn_sub_parts i) (Disjoint.union_left
      (Disjoint.union_left (Disjoint.union_left
        ((hBend_clear i).mono_right subset_union_left) ((hAd_clear i).mono_right subset_union_left))
        ((hExt_thinD i).mono_left (hExt_sub i)))
      (Disjoint.union_left ((hVba_Z i).mono_right subset_union_left) ((hVae_Z i).mono_right subset_union_left)))
  have hBend_strict_base (i : J) (y : SwFinalGroupFPosIdx Sel) :
      Disjoint ((A_bend i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖}) (swFinalBasePunc C u δ y) :=
    Set.disjoint_left.mpr fun _ ⟨z, ⟨hz, hz1⟩, hEq⟩ hy => by
      obtain ⟨w, hwU, hBw, hw1, hgt1, hlt17, _⟩ := hBend_inU i z hz
      have habs : 3 / 8 < |w 1| ∧ |w 1| < 5 / 8 := by
        cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1
        · rw [abs_of_neg (by linarith [hw1.2])]; constructor <;> linarith [hw1.1, hw1.2]
        · rw [abs_of_pos (by linarith [hw1.1])]; constructor <;> linarith [hw1.1, hw1.2]
      exact hBase_dockStripClear i.2 y w hwU habs.1 habs.2 hgt1 (hlt17 hz1) (hBw ▸ hEq ▸ hy)
  have hIn_ownBase (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
      Disjoint ((A_in₀ (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x) := by
    let i := swFinalGroupF_slot Sel x j
    refine Set.disjoint_left.mpr fun p hp hx => ?_
    rcases hin_strict i hp with (hba | hVae) | hE
    · rcases hba_strict i hba with (hB | hVba) | hA
      · exact Set.disjoint_left.mp (hBend_strict_base i x) hB hx
      · exact Set.disjoint_left.mp (hVba_Z i) hVba (Or.inr (mem_iUnion.mpr ⟨x, hx⟩))
      · exact Set.disjoint_left.mp (hAd_allBase i x) hA hx
    · exact Set.disjoint_left.mp (hVae_Z i) hVae (Or.inr (mem_iUnion.mpr ⟨x, hx⟩))
    · exact Set.disjoint_left.mp (hExt_allBase i x) (hExt_sub i hE) hx
  have hIn_otherBase (x y : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) (hxy : x ≠ y) :
      Disjoint ((A_in₀ (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y) := by
    let i := swFinalGroupF_slot Sel x j
    refine Set.disjoint_left.mpr fun p hp hy => ?_
    rcases hIn_sub_parts i hp with ((hB | hA) | hE) | (hVba | hVae)
    · rcases hB with ⟨z, hz, rfl⟩
      by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ = 1
      · have hmx := swFinalInstB03A_bend_inRim_mem_base C u δ hCollar A_bend hRim_bend i z hz h1
        rw [swFinalGroupF_owner_slot] at hmx
        exact Set.disjoint_left.mp (hBase_pw hxy) hmx hy
      · exact Set.disjoint_left.mp (hBend_strict_base i y) ⟨z, ⟨hz, lt_of_le_of_ne hz.1 (Ne.symm h1)⟩, rfl⟩ hy
    · exact Set.disjoint_left.mp (hAd_allBase i y) hA hy
    · exact Set.disjoint_left.mp (hExt_allBase i y) (hExt_sub i hE) hy
    · exact Set.disjoint_left.mp (hVba_Z i) hVba (Or.inr (mem_iUnion.mpr ⟨y, hy⟩))
    · exact Set.disjoint_left.mp (hVae_Z i) hVae (Or.inr (mem_iUnion.mpr ⟨y, hy⟩))
  have hBPack : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀ :=
    swFinal98_instBPack_of_U_slot_req hFull hGood.h04A
      (fun x j q => (hin_in _ q).trans ((hba_in _ q).trans (hRim_bend x j q)))
      hin_pw (fun i j => (hIn_thinD i).mono_right (Set.subset_iUnion (swFinalE1ThinDonor R) j))
      hIn_ownBase hIn_otherBase hIn_Uslot
  have hV_clear_Zout (i : J) : Disjoint (V_ba i ∪ V_ae i) Z_out_env :=
    Disjoint.union_left (Set.disjoint_left.mpr fun _ hV hO => (hVba_W i hV).2.1 hO)
      (Set.disjoint_left.mpr fun _ hV hO => (hVae_W i hV).2 hO)
  have hIn_clear_Zout_of_ext (i : J) {S : Set M} (hS_sub : S ⊆ Z_out_env)
      (hExt_S : Disjoint ((A_ext_raw i).F '' cdx25B_annulus) S) :
      Disjoint ((A_in₀ i).F '' cdx25B_annulus) S :=
    Disjoint.mono_left (hIn_sub_parts i) (Disjoint.union_left
      (Disjoint.union_left (Disjoint.union_left
        (((hBend_clear i).mono_right subset_union_right).mono_right hS_sub)
        (((hAd_clear i).mono_right subset_union_right).mono_right hS_sub))
        (hExt_S.mono_left (hExt_sub i)))
      ((hV_clear_Zout i).mono_right hS_sub))
  refine ⟨fun i => τ i * ρ_eff i, A_in₀, hBPack,
    fun i => ⟨mul_pos (hτ0 i) (hExt_params i).2.2.2.2,
      mul_le_of_le_one_left (hExt_params i).2.2.2.2.le (hτ1 i)⟩,
    fun i q => (hin_out i q).trans (hExt_out i q),
    fun i u' hu' v' hv1 hv2 hmem => ?_,
    fun i j hji => hIn_clear_Zout_of_ext i (hKslot_sub_Z j) (hExt_otherKslot i j hji),
    fun i => hIn_clear_Zout_of_ext i (Set.sdiff_subset.trans (hKslot_sub_Z i)) (hExt_ownAbove i)⟩
  · let l := cdxAstra25_partnerBase Sel i.2
    have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
    have hmem_Z : ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) (euc2ProdToEuc4 (u', (S1.ρ l).1 • v')) ∈ Z_out_env :=
      hCeil_sub_Zout i ⟨euc2ProdToEuc4 (u', (S1.ρ l).1 • v'), by
        refine ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu', ?_, ?_⟩
        · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρl0.le]; nlinarith
        · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρl0.le]; nlinarith, rfl⟩
    exact Set.disjoint_left.mp (hIn_clear_Zout_of_ext i (Set.singleton_subset_iff.mpr hmem_Z)
      (Set.disjoint_singleton_right.mpr (hExt_ceil i u' hu' v' hv1 hv2))) hmem rfl

end Step2MasterSplice

#print axioms Poincare4DModern.Core.swFinalInstB03A_splice_to_step2_pack

end Poincare4DModern.Core
