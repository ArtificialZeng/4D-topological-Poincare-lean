/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01A_DelayedExpandDonor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01C_Flat0EucFiveSegSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01D_StraightenedPullback4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # `SwFinal_InstC_01E`: Per-Corner Straightened Delayed-Expansion Outgoing Tube -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk swP1MidJ_02D2_norm_split
  swP1MidJ_02D2_norm_prod from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D
open private swP1MidJ_02D_Fmod swP1MidJ_02D_torusChordMap_zero swP1MidJ_02D_modelParTorus_joint
  swP1MidJ_02D_isOpen_image_of_bij swP1MidJ_02D_donor_chord_props from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

section SwFinalInstC01E
local notation "mk4" => euc2ProdToEuc4
local notation "pr4" => euc4ToEuc2Prod
local notation "fst4" => euc4FstCLM
local notation "snd4" => euc4SndCLM
local notation "Ann" => cdx25B_annulus
local notation "OAnn" => cdx25B_openAnnulus
local notation "RegA" => Cdx25B2RegularAnnulus
local notation "σs" => swP1MidJ_02D1_shearBump
local notation "p2e_e2p" => euc2ProdToEuc4_euc4ToEuc2Prod

/-- Per-corner straightened delayed-`r_exp` 4-zone outgoing tube builder. -/
theorem swFinalInstC01_straightened_delayed_poleToDonor_corner
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {x₀ : ClosedD2} {δ₀ ρ_graph : ℝ} {a_k : Euc 2 → Euc 2}
    (_hx₀_eq : (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l)
    (_hδ₀0 : 0 < δ₀) (hx₀_band : ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart l)
    (hak_cd : ContDiff ℝ ∞ a_k) (hak_0 : a_k 0 = x₀.1)
    (hGraph : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph →
      ((Qv.Q.S.whitney l).extMap (mk4 (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k v))
    {δ_W δ_far α_H r_H α_cut0 R_col r_unell c_z L_φ L_αv : ℝ}
    {b_q b_w_base : Bool} {G H_loc_str : ℝ → Euc4 → Euc4} {φ_str : ℝ → Euc 2 → Euc 2}
    {Z_far : Set M}
    (hδW0 : 0 < δ_W) (hδW_leδ0 : δ_W ≤ δ₀) (hδfar0 : 0 < δ_far) (hδfar_le : δ_far ≤ δ_W) (hδfar_le1 : δ_far ≤ 1)
    (hrH0 : 0 < r_H) (hrunell0 : 0 < r_unell) (hrunell_lt : r_unell < min (r_H / 2) (1 / 8))
    (hcz0 : 0 < c_z) (hLφ0 : 0 < L_φ) (hLαv0 : 0 < L_αv)
    (hW_inj : InjOn (Qv.Q.S.whitney l).extMap (ball (mk4 (x₀.1, 0)) δ_W))
    (hW_bij : ∀ z ∈ ball (mk4 (x₀.1, 0)) δ_W,
      Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z))
    (hHs_eq : ∀ α z, H_loc_str α z =
      (swFinalInstC01_Φ_str x₀ a_k hak_cd).toEquiv.symm (G α z) -
      (swFinalInstC01_Φ_str x₀ a_k hak_cd).toEquiv.symm (G α 0))
    (hG_ball : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, G α z ∈ ball (mk4 (x₀.1, 0)) (δ_W / 2))
    (hG_lift : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H,
      (Qv.Q.S.whitney l).extMap (G α z) = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α z))
    (hφ0_zero : ∀ v ∈ closedBall (0 : Euc 2) R_col, φ_str 0 v = 0)
    (hLφ_bd : ∀ α ∈ ball (0 : ℝ) α_cut0, ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_str α v‖ ≤ L_φ * ‖v‖)
    (hLαv_bd : ∀ α₁ ∈ ball (0 : ℝ) α_cut0, ∀ α₂ ∈ ball (0 : ℝ) α_cut0,
      ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_str α₁ v - φ_str α₂ v‖ ≤ L_αv * |α₁ - α₂| * ‖v‖)
    (hδfar_disj : Disjoint ((Qv.Q.S.whitney l).extMap '' ball (mk4 (x₀.1, 0)) δ_far) Z_far)
    (hZfar_sub : (⋃ k : Qv.Q.S.κ, (Qv.Q.cornerChart k).chart.scaledEmbed '' cdxUltra25B_angularReserveShell) ⊆ Z_far)
    (hZfar_cont : ∀ {α w : ℝ}, 0 < α → α ≤ 1 / 200 →
      ∀ (hw0 : 0 < w), w ≤ α / 8 → ∀ (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
      (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα16 hw0 hw32) {z : Euc4},
      r_unell / 2 ≤ ‖(pr4 z).1‖ → ‖(pr4 z).1‖ ≤ 1 / 2 → ‖(pr4 z).2‖ ≤ 1 / 2 →
      T.torusMap (torusChordMap z) ∈ Z_far)
    (hEucBuild : ∀ α ∈ ball (0 : ℝ) α_cut0,
      ∀ (flipW b_pole : Bool) {R_in R_sync R_mid d_ref : ℝ},
        0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col → 0 < d_ref →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ d_ref ∧
          ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
            ∃ A_euc : RegA Euc4,
              (∀ q : attachingRegion, A_euc.F (handleToEuc4 q.1) =
                mk4 (ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1)) ∧
              (∀ q : attachingRegion, A_euc.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                H_loc_str α (mk4 (r_unell • tgReflX2D b_q q.1.1.1,
                  ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1))) ∧
              (∀ z ∈ Ann, R_in ≤ ‖(pr4 (A_euc.F z)).2‖ ∧
                ((‖(pr4 (A_euc.F z)).2‖ ≤ R_mid ∧
                  ‖(pr4 (A_euc.F z)).1 - σs R_sync R_mid ‖(pr4 (A_euc.F z)).2‖ • φ_str α (snd4 (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                 (R_mid < ‖(pr4 (A_euc.F z)).2‖ ∧
                  ∃ w ∈ ball (0 : Euc4) r_H, ‖(pr4 w).1‖ ≤ r_unell ∧ ‖(pr4 w).2‖ ≤ d_ref ∧ A_euc.F z = H_loc_str α w))) ∧
              (∀ z ∈ OAnn,
                (‖(pr4 (A_euc.F z)).2‖ ≤ R_mid ∧
                  ‖(pr4 (A_euc.F z)).1 - σs R_sync R_mid ‖(pr4 (A_euc.F z)).2‖ • φ_str α (snd4 (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                (R_mid < ‖(pr4 (A_euc.F z)).2‖ ∧
                 ∃ w ∈ ball (0 : Euc4) r_H, ‖(pr4 w).1‖ < r_unell ∧ ‖(pr4 w).2‖ < d_ref ∧ A_euc.F z = H_loc_str α w)))
    {α w_don : ℝ} (hα0 : 0 < α) (hα_200 : α ≤ 1 / 200)
    (hα_c0 : α ∈ ball (0 : ℝ) α_cut0) (hα_H : α ∈ ball (0 : ℝ) α_H)
    (hw0 : 0 < w_don) (hw_le : w_don ≤ α / 8) (hα16 : |α| ≤ 1 / 16) (hw32 : w_don ≤ 1 / 32)
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα16 hw0 hw32)
    (z_α : ClosedD2) (hz_near : ‖z_α.1 - x₀.1‖ < δ_far / 4) (hz_sep0 : c_z * α ≤ ‖z_α.1 - x₀.1‖)
    (hGα0 : G α 0 = mk4 (z_α.1, 0))
    (flipW b_pole : Bool) {R_in R_sync R_mid r_exp d_thin : ℝ}
    (hRin0 : 0 < R_in) (hRis : R_in < R_sync) (hRsm : R_sync < R_mid) (hRmc : R_mid < R_col)
    (hRmid_ρg : R_mid ≤ ρ_graph) (hRmid_far : (1 + L_φ) * R_mid < δ_far / 4) (hLR : L_αv * R_mid < c_z / 4)
    (hak_small : ∀ v : Euc 2, ‖v‖ ≤ R_mid → ‖a_k v - x₀.1‖ ≤ δ_far / 8)
    (hr_exp_lo : r_unell < r_exp) (hr_exp_hi : r_exp < 1 / 4) (hd0 : 0 < d_thin) (hd1 : d_thin ≤ 1) :
    let Φ_l := swFinalInstC01_Φ_str x₀ a_k hak_cd
    let W_str := (Qv.Q.S.whitney l).extMap ∘ Φ_l.toEquiv
    let F_don := T_don.torusMap ∘ torusNormalScale (1 / 2)
    let H_don := F_don ∘ torusChordMap
    ∃ ρ_max : ℝ, 0 < ρ_max ∧
      ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
        ∃ A_out : RegA M,
          (∀ q : attachingRegion,
            A_out.F (handleToEuc4 q.1) =
              W_str (mk4 (z_α.1 + ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A_out.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_don (mk4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1,
                tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1))) ∧
          (∀ y ∈ A_out.F '' Ann,
            (∃ u' v : Euc 2,
              Φ_l.toEquiv (mk4 (z_α.1 + u', v)) ∈ ball (mk4 (x₀.1, 0)) δ_far ∧
              R_in ≤ ‖v‖ ∧ ‖v‖ ≤ R_mid ∧
              ‖u' - σs R_sync R_mid ‖v‖ • φ_str α v‖ ≤ 2 * ρ_w ∧
              y = W_str (mk4 (z_α.1 + u', v)) ∧ y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∨
            ((∃ u' v : Euc 2,
              Φ_l.toEquiv (mk4 (u', v)) ∈ ball (mk4 (x₀.1, 0)) δ_W ∧
              R_mid < ‖v‖ ∧ y = W_str (mk4 (u', v))) ∧
              y ∈ H_don '' {w : Euc4 | ‖(pr4 w).1‖ < 1 / 4 ∧ ‖(pr4 w).2‖ < d_thin}) ∨
            y ∈ H_don '' {w : Euc4 | r_unell / 2 ≤ ‖(pr4 w).1‖ ∧ ‖(pr4 w).1‖ ≤ r_exp ∧ ‖(pr4 w).2‖ < d_thin} ∨
            y ∈ H_don '' {w : Euc4 | r_exp ≤ ‖(pr4 w).1‖ ∧ ‖(pr4 w).1‖ ≤ 1 / 4 ∧ ‖(pr4 w).2‖ ≤ 1}) ∧
          (∀ z ∈ ball (mk4 (x₀.1, 0)) δ_far,
            ‖(pr4 z).2‖ < R_in → (Qv.Q.S.whitney l).extMap z ∉ A_out.F '' Ann) ∧
          Disjoint (A_out.F '' OAnn) (F_don '' modelPuncturedTorus4D) := by
  intro Φ_l W_str F_don H_don
  have hpe := euc4ToEuc2Prod_euc2ProdToEuc4
  have hfm := swP1MidJ_02D2_fst_mk
  have hsm := swP1MidJ_02D2_snd_mk
  let T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα16 (by norm_num) le_rfl :=
    SwarmV5.swarmLiftParTorus Qv hLift l false hα16 (by norm_num) le_rfl
  let H_ref := (T_ref.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
  obtain ⟨U₁, _, hHdon_cd, hHdon_bij, hHdon_mem, hHdon_inj, hHdon_notD⟩ := swP1MidJ_02D_donor_chord_props T_don
  have hψ_cont0 : ContinuousAt (swP1MidJ_normReparam w_don) 0 :=
    (swP1MidJ_normReparam_contDiffOn hw0 hw32).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hψ0 : swP1MidJ_normReparam w_don 0 = 0 := swP1MidJ_normReparam_zero w_don
  obtain ⟨δ_ψ, hδψ0, hδψ⟩ := continuousAt_iff.mp hψ_cont0 d_thin hd0
  let d_ref : ℝ := min (min (δ_ψ / 2) (4 * w_don)) (r_H / 2)
  have hdref0 : 0 < d_ref := lt_min (lt_min (half_pos hδψ0) (by positivity)) (half_pos hrH0)
  have hdref_4w : d_ref ≤ 4 * w_don := (min_le_left _ _).trans (min_le_right _ _)
  have hdref_rH : d_ref ≤ r_H / 2 := min_le_right _ _
  have hψ_lt_thin : ∀ w : Euc 2, ‖w‖ ≤ d_ref → ‖swP1MidJ_normReparam w_don w‖ < d_thin := fun w hw => by
    have hw_lt : ‖w‖ < δ_ψ := (hw.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδψ0)
    have hlt := @hδψ w (by rwa [dist_zero_right]); rwa [hψ0, dist_zero_right] at hlt
  obtain ⟨ρ_euc, hρeuc0, _, hBuildEuc⟩ := hEucBuild α hα_c0 flipW b_pole hRin0 hRis hRsm hRmc hdref0
  obtain ⟨ρ_don, hρdon0, _, hBuildDon⟩ :=
    swFinalInstC01_donor_delayed_expand_annulus T_don T_ref hrunell0 (hrunell_lt.trans_le (min_le_right _ _))
      hr_exp_lo hr_exp_hi hd0 hd1 b_q (b_w_base == (flipW == b_pole))
  let ρ_max : ℝ := min (min ρ_euc ρ_don) (min (min (d_ref / 2) (δ_far / 16)) (c_z * α / 8))
  have hρmax0 : 0 < ρ_max := lt_min (lt_min hρeuc0 hρdon0) (lt_min (lt_min (half_pos hdref0) (div_pos hδfar0 (by norm_num))) (by positivity))
  refine ⟨ρ_max, hρmax0, fun {ρ_w} hρ0 hρle => ?_⟩
  have hρ_euc : ρ_w ≤ ρ_euc := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_don : ρ_w ≤ ρ_don := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_dref : ρ_w < d_ref := (hρle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))).trans_lt (half_lt_self hdref0)
  have hρ_far : ρ_w ≤ δ_far / 16 := hρle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hρ_cz : ρ_w ≤ c_z * α / 8 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_ann, hAe_open⟩ := hBuildEuc hρ0 hρ_euc
  obtain ⟨A_don, hAd_in, hAd_out, hAd_2zone, hAd_ann, _, hAd_disj_D⟩ := hBuildDon hρ0 hρ_don
  let W := Qv.Q.S.whitney l; let z₀ : Euc4 := mk4 (z_α.1, 0); let p_W : Euc4 := mk4 (x₀.1, 0)
  let sh : Euc4 → Euc4 := fun x => z₀ + x
  let ψ_str : Euc4 → Euc4 := fun x => Φ_l.toEquiv (sh x)
  have hRmid0 : 0 < R_mid := hRin0.trans (hRis.trans hRsm)
  have hRmid_le1 : R_mid ≤ 1 := by nlinarith only [hRmid_far, hRmid0, hLφ0, hδfar_le1]
  have hrunell_8 : r_unell < 1 / 8 := hrunell_lt.trans_le (min_le_right _ _)
  have hrunell_rH : r_unell < r_H / 2 := hrunell_lt.trans_le (min_le_left _ _)
  have hsh_mk : ∀ u v : Euc 2, sh (mk4 (u, v)) = mk4 (z_α.1 + u, v) := fun u v => by
    change euc2ProdToEuc4CLM (z_α.1, 0) + euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (z_α.1 + u, v)
    rw [← map_add]; congr 1; exact Prod.ext rfl (zero_add v)
  have hΦ_z0 : Φ_l.toEquiv.symm z₀ = z₀ := by
    change mk4 (fst4 z₀ - (a_k (snd4 z₀) - x₀.1), snd4 z₀) = z₀
    dsimp only [z₀]; rw [hfm, hsm, hak_0, sub_self, sub_zero]
  have hψ_Hloc : ∀ w : Euc4, ψ_str (H_loc_str α w) = G α w := fun w => by
    dsimp only [ψ_str, sh]; rw [hHs_eq α w, hGα0, hΦ_z0, add_sub_cancel, Φ_l.toEquiv.apply_symm_apply]
  have hψ_snd : ∀ x : Euc4, (pr4 (ψ_str x)).2 = (pr4 x).2 := fun x => by
    change (pr4 (mk4 _)).2 = _; rw [hpe]
    conv_lhs => rw [← p2e_e2p x, hsh_mk, hsm]
  have hLow_props : ∀ x : Euc4, ‖(pr4 x).2‖ ≤ R_mid →
      ‖(pr4 x).1 - σs R_sync R_mid ‖(pr4 x).2‖ • φ_str α (snd4 x)‖ ≤ 2 * ρ_w →
      ψ_str x ∈ ball p_W δ_far ∧ W.extMap (ψ_str x) ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := fun x hv hu => by
    set u' := (pr4 x).1; set v := (pr4 x).2
    change ‖u' - σs R_sync R_mid ‖v‖ • φ_str α v‖ ≤ 2 * ρ_w at hu
    have hb_mem := swP1MidJ_02D1_shearBump_mem_Icc R_sync R_mid ‖v‖
    have hv_cb : v ∈ closedBall (0 : Euc 2) 1 := mem_closedBall_zero_iff.mpr (hv.trans hRmid_le1)
    have hφ_le : ‖φ_str α v‖ ≤ L_φ * R_mid := (hLφ_bd α hα_c0 v hv_cb).trans (mul_le_mul_of_nonneg_left hv hLφ0.le)
    have hbφ_le : ‖σs R_sync R_mid ‖v‖ • φ_str α v‖ ≤ L_φ * R_mid := by
      rw [norm_smul, Real.norm_of_nonneg hb_mem.1]; nlinarith only [hb_mem.1, hb_mem.2, hφ_le, norm_nonneg (φ_str α v)]
    have hu'_le : ‖u'‖ ≤ 2 * ρ_w + L_φ * R_mid := by
      have htri := norm_sub_norm_le u' (σs R_sync R_mid ‖v‖ • φ_str α v); linarith [htri, hu, hbφ_le]
    have hψ_eq : ψ_str x = mk4 (z_α.1 + u' + (a_k v - x₀.1), v) := by
      dsimp only [ψ_str]; rw [← p2e_e2p x, hsh_mk]
      change mk4 (fst4 (mk4 (z_α.1 + u', v)) + (a_k (snd4 (mk4 (z_α.1 + u', v))) - x₀.1), snd4 (mk4 (z_α.1 + u', v))) = _
      rw [hfm, hsm]
    have hball : ψ_str x ∈ ball p_W δ_far := by
      rw [mem_ball, dist_eq_norm, hψ_eq]
      have hsub : mk4 (z_α.1 + u' + (a_k v - x₀.1), v) - p_W = mk4 ((z_α.1 - x₀.1) + u' + (a_k v - x₀.1), v) := by
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1
        refine Prod.ext ?_ (sub_zero v)
        change z_α.1 + u' + (a_k v - x₀.1) - x₀.1 = _; abel_nf
      rw [hsub]
      have hnp := swP1MidJ_02D2_norm_prod ((z_α.1 - x₀.1) + u' + (a_k v - x₀.1)) v
      have h1 := norm_add_le ((z_α.1 - x₀.1) + u') (a_k v - x₀.1)
      have h2 := norm_add_le (z_α.1 - x₀.1) u'
      nlinarith only [hnp, h1, h2, hu'_le, hv, hz_near, hρ_far, hRmid_far, hak_small v hv, hδfar0]
    refine ⟨hball, fun hmem => ?_⟩
    rw [hψ_eq] at hmem
    have hraw_le1 : ‖z_α.1 + u' + (a_k v - x₀.1)‖ ≤ 1 := by
      have h1 : ‖(z_α.1 + u' + (a_k v - x₀.1)) - x₀.1‖ < δ_far := by
        have hs : ‖(pr4 (ψ_str x - p_W)).1‖ ≤ ‖ψ_str x - p_W‖ := (swP1MidJ_02D2_norm_split (ψ_str x - p_W)).1
        have heq : (pr4 (ψ_str x - p_W)).1 = (z_α.1 + u' + (a_k v - x₀.1)) - x₀.1 := by
          change fst4 (ψ_str x - p_W) = _; rw [map_sub, hψ_eq, hfm, hfm]
        rw [heq] at hs; exact hs.trans_lt (by simpa [mem_ball, dist_eq_norm] using hball)
      have htri := norm_add_le ((z_α.1 + u' + (a_k v - x₀.1)) - x₀.1) x₀.1; rw [sub_add_cancel] at htri
      linarith [htri, h1, hx₀_band, Qv.Q.bandStart_lt_half l, hδW0, hδfar_le, hδW_leδ0]
    have hgraf := (hGraph _ _ hraw_le1 (hv.trans hRmid_ρg)).mp hmem
    have hzu : z_α.1 - x₀.1 = -u' := by
      have : z_α.1 + u' - x₀.1 = 0 := by
        have h2 := congrArg (fun w : Euc 2 => w - a_k v) hgraf; rw [sub_self] at h2
        rw [show z_α.1 + u' - x₀.1 = z_α.1 + u' + (a_k v - x₀.1) - a_k v by abel, h2]
      exact eq_neg_of_add_eq_zero_left (by rw [show z_α.1 - x₀.1 + u' = z_α.1 + u' - x₀.1 by abel]; exact this)
    have hφ_α : ‖φ_str α v‖ ≤ L_αv * α * R_mid := by
      have h0 := hφ0_zero v (mem_closedBall_zero_iff.mpr (hv.trans hRmc.le))
      have hlip := hLαv_bd α hα_c0 0 (mem_ball_self (by have := mem_ball_zero_iff.mp hα_c0; rw [Real.norm_eq_abs, abs_of_pos hα0] at this; linarith)) v hv_cb
      rw [h0, sub_zero, sub_zero, abs_of_pos hα0] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    have hbφ_α : ‖σs R_sync R_mid ‖v‖ • φ_str α v‖ ≤ L_αv * α * R_mid := by
      rw [norm_smul, Real.norm_of_nonneg hb_mem.1]; nlinarith only [hb_mem.1, hb_mem.2, hφ_α, norm_nonneg (φ_str α v)]
    have hu'_α : ‖u'‖ ≤ 2 * ρ_w + L_αv * α * R_mid := by
      have htri := norm_sub_norm_le u' (σs R_sync R_mid ‖v‖ • φ_str α v); linarith [htri, hu, hbφ_α]
    have hnorm_eq : ‖z_α.1 - x₀.1‖ = ‖u'‖ := by rw [hzu, norm_neg]
    nlinarith only [hnorm_eq, hu'_α, hz_sep0, hρ_cz, hLR, hα0, hcz0]
  have hHloc_lift_don : ∀ w ∈ ball (0 : Euc4) r_H, ‖(pr4 w).1‖ ≤ r_unell → ‖(pr4 w).2‖ ≤ d_ref →
      ψ_str (H_loc_str α w) ∈ ball p_W δ_W ∧
      W.extMap (ψ_str (H_loc_str α w)) = H_don (mk4 ((pr4 w).1, swP1MidJ_normReparam w_don (pr4 w).2)) := fun w hw hw1 hw2 => by
    rw [hψ_Hloc w]
    refine ⟨ball_subset_ball (half_le_self hδW0.le) (hG_ball α hα_H w hw), ?_⟩
    rw [hG_lift α hα_H w hw]
    have hHref_eq : (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α w) = H_ref w := (T_ref.torusMap_eq _).symm
    rw [hHref_eq]
    have hunit := swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref (hw1.trans_lt hrunell_8) (by linarith [hw2.trans hdref_4w, hw0])
    dsimp only [H_don, H_ref, F_don, Function.comp_apply]
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
    exact hunit.symm
  have hHdon_mem_Zfar : ∀ w : Euc4, r_unell / 2 ≤ ‖(pr4 w).1‖ → ‖(pr4 w).1‖ ≤ 1 / 4 → ‖(pr4 w).2‖ ≤ 1 → H_don w ∈ Z_far := fun w hlo hhi h2 => by
    set q := (pr4 w).1; set v := (pr4 w).2
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hhi).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hhi).trans (by norm_num)
    have hsc : torusNormalScale (1 / 2) (torusChordMap w) = torusChordMap (mk4 (q, (1 / 2 : ℝ) • v)) := by
      unfold torusChordMap; rw [torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) h2, hpe]
    dsimp only [H_don, F_don, Function.comp_apply]; rw [hsc]
    exact hZfar_cont hα0 hα_200 hw0 hw_le hα16 hw32 T_don
      (by rw [hpe]; exact hlo) (by rw [hpe]; linarith)
      (by rw [hpe, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
  have hFdon_sub_Zfar : F_don '' modelPuncturedTorus4D ⊆ Z_far := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : torusNormalScale (1 / 2) y ∈ modelPuncturedTorus4D := by
      rcases hy with ⟨⟨⟨θ, φ⟩, v⟩, hcond, rfl⟩
      rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      refine ⟨⟨⟨θ, φ⟩, ⟨(1 / 2 : ℝ) • v.1, mem_closedBall_zero_iff.mpr ?_⟩⟩, ⟨hcond.1, trivial⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [mem_closedBall_zero_iff.mp v.2]
    exact hZfar_sub (mem_iUnion.mpr ⟨l, _, cdxUltra25B_parTorus_punctured_sub_angularReserveShell false hα0 hα_200 hw0 hw_le ⟨_, hy', rfl⟩, (T_don.torusMap_eq _).symm⟩)
  have hψstr_cd : ContDiffOn ℝ ∞ ψ_str univ := (Φ_l.contDiff_toFun.comp (contDiff_const.add contDiff_id)).contDiffOn
  have hψstr_bij : ∀ x ∈ (univ : Set Euc4), Bijective (fderiv ℝ ψ_str x) := fun x _ => by
    change Bijective (fderiv ℝ (Φ_l.toEquiv ∘ sh) x)
    have hsh_hd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) x :=
      ((hasFDerivAt_const z₀ x).add (hasFDerivAt_id x)).congr_fderiv (zero_add _)
    rw [fderiv_comp x (Φ_l.contDiff_toFun.differentiable (by simp) (sh x)) hsh_hd.differentiableAt, hsh_hd.fderiv]
    have hΦ_bij : Bijective (fderiv ℝ Φ_l.toEquiv (sh x)) := by
      have hc := (Φ_l.contDiff_invFun.differentiable (by simp) (Φ_l.toEquiv (sh x))).hasFDerivAt.comp (sh x)
        (Φ_l.contDiff_toFun.differentiable (by simp) (sh x)).hasFDerivAt
      have hI : (fderiv ℝ Φ_l.toEquiv.symm (Φ_l.toEquiv (sh x))).comp (fderiv ℝ Φ_l.toEquiv (sh x)) = ContinuousLinearMap.id ℝ Euc4 :=
        hc.unique (by have : (Φ_l.toEquiv.symm ∘ Φ_l.toEquiv) = id := funext Φ_l.toEquiv.left_inv; rw [this]; exact hasFDerivAt_id (sh x))
      have hi : Injective (fderiv ℝ Φ_l.toEquiv (sh x)) := fun a b h => by
        have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hI; have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hI
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [← h1, ← h2, h]
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
    exact hΦ_bij.comp bijective_id
  obtain ⟨hVψ_open, hWψ_cd, hWψ_bij⟩ := cdx25B2_precomp_regular isOpen_univ isOpen_ball W.contMDiff_extMap.contMDiffOn hW_bij hψstr_cd hψstr_bij
  have hWψ_inj : InjOn (W.extMap ∘ ψ_str) (univ ∩ ψ_str ⁻¹' ball p_W δ_W) :=
    fun _ hx₁ _ hx₂ hEq => add_left_cancel (Φ_l.toEquiv.injective (hW_inj (mem_preimage.mp hx₁.2) (mem_preimage.mp hx₂.2) hEq))
  have hAe_sub_Vψ : A_euc.F '' Ann ⊆ univ ∩ ψ_str ⁻¹' ball p_W δ_W := by
    rintro _ ⟨z, hz, rfl⟩; refine ⟨trivial, mem_preimage.mpr ?_⟩
    rcases (hAe_ann z hz).2 with ⟨hv, hu⟩ | ⟨_, w, hw, hw1, hw2, hEq⟩
    · exact ball_subset_ball hδfar_le (hLow_props (A_euc.F z) hv hu).1
    · rw [hEq]; exact (hHloc_lift_don w hw hw1 hw2).1
  let A_poleM : RegA M := cdx25B2_postcomp_regular A_euc hVψ_open hWψ_cd hWψ_bij hWψ_inj hAe_sub_Vψ
  have hSeam : ∀ q : attachingRegion, A_poleM.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_don.F (handleToEuc4 q.1) := fun q => by
    change W.extMap (ψ_str (A_euc.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hAe_out q, hAd_in q]
    set w_q := mk4 (r_unell • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1)
    have hwq_rH : w_q ∈ ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have h1 := swP1MidJ_02D2_norm_prod (r_unell • tgReflX2D b_q q.1.1.1) (ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1)
      have hn1 : ‖r_unell • tgReflX2D b_q q.1.1.1‖ = r_unell := by
        rw [norm_smul, Real.norm_of_nonneg hrunell0.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      have hn2 : ‖ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1‖ ≤ ρ_w := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith [h1, hn1, hn2, hrunell_rH, hρ_dref, hdref_rH]
    rw [hψ_Hloc w_q, hG_lift α hα_H w_q hwq_rH]; exact (T_ref.torusMap_eq _).symm
  have hAd_all : ∀ {y : M}, y ∈ A_don.F '' Ann → ∃ w : Euc4, r_unell ≤ ‖(pr4 w).1‖ ∧ ‖(pr4 w).1‖ ≤ 1 / 4 ∧ ‖(pr4 w).2‖ ≤ 1 ∧ H_don w = y := fun hy => by
    rcases hAd_2zone hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨w, hw.1, hw.2.1.trans hr_exp_hi.le, hw.2.2.le.trans hd1, rfl⟩
    · exact ⟨w, hr_exp_lo.le.trans hw.1, hw.2.1, hw.2.2, rfl⟩
  have hDisj_PD : Disjoint (A_poleM.F '' OAnn) (A_don.F '' Ann) := by
    rw [disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hy₂
    rcases hAd_all hy₂ with ⟨w₂, hw2_lo, hw2_hi, hw2_2, hEq₂⟩
    rcases hAe_open z₁ hz₁ with ⟨hv, hu⟩ | ⟨_, w₁, hw1, hw1_1, hw1_2, hEq₁⟩
    · exact disjoint_left.mp hδfar_disj ⟨ψ_str (A_euc.F z₁), (hLow_props (A_euc.F z₁) hv hu).1, rfl⟩
        (by change A_poleM.F z₁ ∈ Z_far; rw [← hEq₂]; exact hHdon_mem_Zfar w₂ (by linarith [hrunell0]) hw2_hi hw2_2)
    · have hlift := (hHloc_lift_don w₁ hw1 hw1_1.le hw1_2.le).2
      have hEq_don : H_don (mk4 ((pr4 w₁).1, swP1MidJ_normReparam w_don (pr4 w₁).2)) = H_don w₂ := by
        rw [← hlift, ← hEq₁]; exact hEq₂.symm
      have hEq_arg := hHdon_inj
        (by rw [mem_ofPred_eq, hpe]; exact ⟨by linarith [hw1_1, hrunell_8], (hψ_lt_thin _ hw1_2.le).le.trans hd1⟩)
        ⟨hw2_hi, hw2_2⟩ hEq_don
      have hfst := congrArg (fun z => (pr4 z).1) hEq_arg; rw [hpe] at hfst; rw [hfst] at hw1_1; linarith
  let U_join : Set Euc4 := {w : Euc4 | r_unell / 2 < ‖(pr4 w).1‖ ∧ ‖(pr4 w).1‖ < r_exp ∧ ‖(pr4 w).2‖ < d_thin}
  let V_join : Set M := H_don '' U_join
  have hUjoin_open : IsOpen U_join :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUjoin_U₁ : U_join ⊆ U₁ := fun w hw => (hHdon_mem w (hw.2.1.le.trans hr_exp_hi.le) (hw.2.2.le.trans hd1)).1
  have hVjoin_open : IsOpen V_join := swP1MidJ_02D_isOpen_image_of_bij hUjoin_open hUjoin_U₁ hHdon_cd hHdon_bij
  have hVjoin_sub_Zfar : V_join ⊆ Z_far := fun _ ⟨w, hw, hEq⟩ => hEq ▸ hHdon_mem_Zfar w hw.1.le (hw.2.1.le.trans hr_exp_hi.le) (hw.2.2.le.trans hd1)
  have hRoom : ∀ q : attachingRegion, A_don.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    rw [hAd_in q]
    set q₁ := r_unell • tgReflX2D b_q q.1.1.1; set v₁ := ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1
    have hnq : ‖q₁‖ = r_unell := by rw [norm_smul, Real.norm_of_nonneg hrunell0.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hnv : ‖v₁‖ ≤ ρ_w := by rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
    have hunit := swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref (q := q₁) (u := v₁) (by linarith [hnq, hrunell_8]) (by linarith [hnv, hρ_dref, hdref_4w, hw0])
    refine ⟨mk4 (q₁, swP1MidJ_normReparam w_don v₁), ?_, hunit⟩
    rw [mem_ofPred_eq, hpe]
    exact ⟨by linarith [hnq, hrunell0], by linarith [hnq, hr_exp_lo], hψ_lt_thin v₁ (hnv.trans hρ_dref.le)⟩
  obtain ⟨A_out, hAo_in, hAo_out, hAo_ann, hAo_open⟩ := cdx25B2_join_annuli A_poleM A_don hVjoin_open hSeam hDisj_PD hRoom
  refine ⟨A_out, fun q => by rw [hAo_in q]; change W_str (sh (A_euc.F (handleToEuc4 q.1))) = _; rw [hAe_in q, hsh_mk],
    fun q => by rw [hAo_out q, hAd_out q], ?_, ?_, ?_⟩
  · intro y hy; rcases hAo_ann hy with (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩) | hy_don
    · rcases (hAe_ann z hz).2 with ⟨hv, hu⟩ | ⟨hv_gt, w, hw, hw1, hw2, hEq⟩
      · left; refine ⟨(pr4 (A_euc.F z)).1, (pr4 (A_euc.F z)).2, ?_, (hAe_ann z hz).1, hv, hu, ?_, ?_⟩
        · rw [← hsh_mk, p2e_e2p]; exact (hLow_props (A_euc.F z) hv hu).1
        · rw [← hsh_mk, p2e_e2p]; rfl
        · exact (hLow_props (A_euc.F z) hv hu).2
      · right; left
        have hlift := hHloc_lift_don w hw hw1 hw2
        refine ⟨⟨(pr4 (sh (A_euc.F z))).1, (pr4 (sh (A_euc.F z))).2, ?_, ?_, ?_⟩, ?_⟩
        · rw [p2e_e2p]; change ψ_str (A_euc.F z) ∈ ball p_W δ_W; rw [hEq]; exact hlift.1
        · have hsnd : (pr4 (sh (A_euc.F z))).2 = (pr4 (A_euc.F z)).2 := by
            conv_lhs => rw [← p2e_e2p (A_euc.F z), hsh_mk, hpe]
          rwa [hsnd]
        · rw [p2e_e2p]; rfl
        · refine ⟨mk4 ((pr4 w).1, swP1MidJ_normReparam w_don (pr4 w).2), ?_, ?_⟩
          · rw [mem_ofPred_eq, hpe]; exact ⟨by linarith [hw1, hrunell_8], hψ_lt_thin _ hw2⟩
          · change H_don _ = W.extMap (ψ_str (A_euc.F z)); rw [hEq]; exact hlift.2.symm
    · right; right; left; exact ⟨w, ⟨hw.1.le, hw.2.1.le, hw.2.2⟩, rfl⟩
    · rcases hAd_2zone hy_don with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · right; right; left; exact ⟨w, ⟨by linarith [hw.1, hrunell0], hw.2.1, hw.2.2⟩, rfl⟩
      · right; right; right; exact ⟨w, hw, rfl⟩
  · intro z hz_ball hz_lt hy_ann
    rcases hAo_ann hy_ann with (⟨ζ, hζ, hEq⟩ | hy_V) | hy_don
    · have hArg := hW_inj (mem_preimage.mp (hAe_sub_Vψ ⟨ζ, hζ, rfl⟩).2) (ball_subset_ball hδfar_le hz_ball) hEq
      have hsnd := (hψ_snd (A_euc.F ζ)).symm.trans (congrArg (fun x => (pr4 x).2) hArg)
      linarith [(hAe_ann ζ hζ).1, show ‖(pr4 (A_euc.F ζ)).2‖ = ‖(pr4 z).2‖ from congrArg norm hsnd]
    · exact disjoint_left.mp hδfar_disj ⟨z, hz_ball, rfl⟩ (hVjoin_sub_Zfar hy_V)
    · rcases hAd_all hy_don with ⟨w, _, hw2, hw3, hEq⟩
      exact disjoint_left.mp hδfar_disj ⟨z, hz_ball, rfl⟩ (hEq ▸ hHdon_mem_Zfar w (by linarith [hrunell0]) hw2 hw3)
  · rw [disjoint_left]; intro y hy_open hy_D
    rcases hAo_open hy_open with (⟨ζ, hζ, rfl⟩ | ⟨w, hw, rfl⟩) | hy_don
    · rcases (hAe_ann ζ hζ).2 with ⟨hv, hu⟩ | ⟨_, w, hw, hw1, hw2, hEq⟩
      · exact disjoint_left.mp hδfar_disj ⟨ψ_str (A_euc.F ζ), (hLow_props (A_euc.F ζ) hv hu).1, rfl⟩ (hFdon_sub_Zfar hy_D)
      · have hlift := (hHloc_lift_don w hw hw1 hw2).2
        have hmem : H_don (mk4 ((pr4 w).1, swP1MidJ_normReparam w_don (pr4 w).2)) ∈ F_don '' modelPuncturedTorus4D := by
          rw [← hlift, ← hEq]; exact hy_D
        exact hHdon_notD _ (by rw [hpe]; linarith [hw1, hrunell_8])
          (by rw [hpe]; exact (hψ_lt_thin _ hw2).le.trans hd1) hmem
    · exact hHdon_notD w (hw.2.1.trans hr_exp_hi) (hw.2.2.le.trans hd1) hy_D
    · exact disjoint_left.mp hAd_disj_D hy_don hy_D


end SwFinalInstC01E

#print axioms swFinalInstC01_straightened_delayed_poleToDonor_corner

end Poincare4DModern.Core
