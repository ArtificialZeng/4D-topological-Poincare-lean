/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwM1Donor_01`: Unconditional `M_A1`/Narrow-`1/512` Reserved-Donor Top-Cap Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D`)

Top-level zero-friction donor top-cap bridge assembling `SwM1Donor_01A` (`SwM1DonorSepExtra` +
unconditional `Sub24Prot_03A/03B` supply) and `SwM1Donor_01B` (`1/512`-matched half-offset
thresholds for arbitrary closed `Z_ext`) with `Sub25BInj_08B`, `CdxUltra25B_85`, and `SwRootWire_02`:

1. `swM1Donor_exists_reservedDonor_topCaps_bothSides_of_Zext`:
   Given `hExtra : SwM1DonorSepExtra sep` and ANY closed external obstacle `Z_ext` avoided by
   `sep.M_A1`/`sep.M_B1` cores, builds BOTH thinned donor top caps `CA_ext` (`side = false`) and
   `CB_ext` (`side = true`) satisfying `CdxUltra25TopCapGood` (all 6 frozen V3 top-cap clauses:
   `r1Cap` small, `v0AllCapBdy`-clear on `{‖u‖ < 1/2}`, `exactNeckAndSlab`-clear, inner & transverse
   `M_B1` hits, `SwarmFilledPairing`), open framing disjoint from `D_thin` and `Z_ext`, and
   `C_ext.disc.doublePoints.Finite`!
2. `swM1Donor_exists_reservedDonor_topCaps_bothSides_v3`:
   Drop-in `Z_ext = Z_S1` specialization requiring ONLY `hExtra : SwM1DonorSepExtra sep` (NO `1/256`!).
3. `swM1Donor_adaptive_actual_selected_hit_transfers_with_v3_topCaps`:
   Plugs `α_top l / 2` into `CdxUltra25B_85` equipping every thinned reserved donor `D p` with BOTH
   thinned donor top caps `CA_ext p, CB_ext p`!
4. `swM1Donor_uncond_supply_with_bothSides_donor_topCaps`:
   Unconditional (`k = 0`) one-stop bundle directly from `Sub24ProtStage3Extra` (`Sub24Prot_03B` +
   `SwRootWire_02`) delivering `(oc, probe, ε, S1, hClearV3_CL, hHalfway, sep, hExtra)` together with
   the per-label cutoff `α_top` and both-sides thinned donor top-cap builder!
5. `SwM1DonorSub25ClosedLocHalfwayAngularReserve` & `swM1Donor_hP1A_v3_of_halfwayAngularSub25_with_extra`:
   1-leaf root endpoint into untouched frozen `Poincare4DModern.Core.hP1A_v3` supplying
   `hExtra : SwM1DonorSepExtra sep` unconditionally alongside `hClear` and `hHalfway`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BothSidesDonorTopCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Both-Sides Thinned Donor Top Caps Avoiding ANY Closed `Z_ext` (From `SwM1DonorSepExtra`, `1/512` Shell!)**:
Directly consumes `hExtra : SwM1DonorSepExtra sep` (NO `1/256` shell needed — uses `1 / 5120 ≤ 1 / 512`!)
and ANY closed external obstacle `Z_ext` avoided by `sep.M_A1` and `sep.M_B1` cores, producing BOTH
literal thinned donor top caps `CA_ext` (`side = false`) and `CB_ext` (`side = true`) satisfying
`CdxUltra25TopCapGood` + open-framing disjointness from `D_thin` and `Z_ext` + `doublePoints.Finite`. -/
theorem swM1Donor_exists_reservedDonor_topCaps_bothSides_of_Zext
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hExtra : SwM1DonorSepExtra sep)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hM1_clear_Zext : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_ext ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_ext) :
    ∃ α_top : Qv.Q.S.κ → ℝ, (∀ l, 0 < α_top l ∧ α_top l ≤ 1 / 200) ∧
      ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
        (_hα0 : 0 < α) (_hα_lt : α < α_top l) (hρ0 : 0 < ρ) (_hρ8 : ρ ≤ α / 8)
        {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
        (_hT_disj_Zext : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_ext)
        {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1),
        let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
        ∀ side : Bool,
          ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side),
            CdxUltra25TopCapGood (sep := sep) C_ext ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext ∧
            C_ext.disc.doublePoints.Finite := by
  classical
  obtain ⟨ε_tr, hεtr, hTransfer⟩ :=
    extra05E_parSubCap_simultaneous_transfer sep.M_A1 sep.M_B1 P.orient P.continuous_r P.proper_r
      (v0Stage4Obs_isClosed Qv hLift) (extra05_r1CapRadius η_fill)
      (s2b_sep_MA1_lf sep) (s2b_sep_MB1_lf sep) sep.hM1_hit_inner sep.hM1_hit_transv
      (fun l k isB => ⟨(sep.hM1_pair l k isB).choose⟩)
  choose δ_M1 hδM10 _ hδM1_half hδM1_Bns hδM1_Z using
    swM1Donor_M1_half_offset_thresholds_narrowC (sep := sep) hFull
      (fun l => hExtra.hM1_inner_clear_narrow512 l) hZext_cl hM1_clear_Zext
  choose ε_dpA hεdpA0 _ hdpA using fun l => swM1Donor_parSubCap_dp_inner_and_fin P.orient (sep.M_A1 l)
    (hExtra.hMA1_dp_inner l) (hExtra.hMA1_self_transv l) (sep.hMA1_finDP l)
  choose ε_dpB hεdpB0 _ hdpB using fun l => swM1Donor_parSubCap_dp_inner_and_fin P.orient (sep.M_B1 l)
    (fun u v hne => sep.hM1_hit_inner l l true u v (by simp [hne]))
    (fun u v hne => sep.hM1_hit_transv l l true u v (by simp [hne]))
    ((sep.hM1_pair l l true).choose.finite.subset fun p hp => ⟨by simp [hp.1], hp.2⟩)
  let α_top (l : Qv.Q.S.κ) : ℝ :=
    min (1 / 200) (min (min (ε_tr l / 16) (δ_M1 l / 16))
      (min (outCaps.toF3S2.deltaInjA l / 16) (min (ε_dpA l / 16) (ε_dpB l / 16))))
  have hα_top_bounds (l : Qv.Q.S.κ) : 0 < α_top l ∧ α_top l ≤ 1 / 200 :=
    ⟨lt_min (by norm_num) (lt_min (lt_min (by linarith [(hεtr l).1]) (by linarith [hδM10 l]))
      (lt_min (by linarith [outCaps.toF3S2.deltaInjA_pos l]) (lt_min (by linarith [hεdpA0 l]) (by linarith [hεdpB0 l])))),
     min_le_left _ _⟩
  refine ⟨α_top, hα_top_bounds, fun l sgn α ρ hα0 hα_lt hρ0 hρ8 hα16 hρ32 T hT_disj_Zext d hd0 hd1 side => ?_⟩
  have hα200 : α ≤ 1 / 200 := hα_lt.le.trans (hα_top_bounds l).2
  have hA8 : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half hα16
  have hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα16
  have h8α_tr : |8 * α| < ε_tr l := by
    rw [abs_of_pos (by linarith)]
    have h1 : α_top l ≤ ε_tr l / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h9α_M1 : 8 * α + ρ < δ_M1 l := by
    have h1 : α_top l ≤ δ_M1 l / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have h9α_injA : |8 * α| + ρ ≤ outCaps.toF3S2.deltaInjA l := by
    rw [abs_of_pos (by linarith)]
    have h1 : α_top l ≤ outCaps.toF3S2.deltaInjA l / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h8α_dpA : |8 * α| < ε_dpA l := by
    rw [abs_of_pos (by linarith)]
    have h1 : α_top l ≤ ε_dpA l / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h8α_dpB : |-(8 * α)| < ε_dpB l := by
    rw [abs_neg, abs_of_pos (by linarith)]
    have h1 : α_top l ≤ ε_dpB l / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hT_sub_res : T.torusMap '' modelPuncturedTorus4D ⊆
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512) := by
    rintro _ ⟨z, hz, rfl⟩; rw [T.torusMap_eq]
    exact ⟨_, sub24_parTorus_subset_narrowClosedShellC (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512)
      sgn hα0 hα200 hρ0 hρ8 ⟨z, modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz, rfl⟩, rfl⟩
  cases side
  · -- A-side (`side = false`):
    let CA := (sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32
    have hTrA (m : Qv.Q.S.κ) := (hTransfer l m sgn hA8 hρ0 hρ32 (by rw [abs_of_pos (by linarith)]; linarith) h8α_tr).1
    obtain ⟨C_ext, hSm, hBdy, hNS, hIn, hTr, hPair, hDthin, hZ, hFin⟩ :=
      sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 false
        (fun p => by
          change ((preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).swarmParSubDisc
            sgn hA8 hρ0 hρ32).map p = T.torusMap (torusBasisAMap p)
          rw [T.basisA_eq p]
          exact (((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn hA8 hρ0 hρ32).disc.agrees_boundary p).symm)
        CA
        (swM1Donor_parSubCap_injOn_outer (sep.M_A1 l) (δ_inj := outCaps.toF3S2.deltaInjA l) (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.hMA1_collar l p₁ hp₁.1, sep.hMA1_collar l p₂ hp₂.1] at hEq
          exact outCaps.toF3S2.capA_outer_injOn l hp₁ hp₂ hEq) sgn hA8 hρ0 hρ32 h9α_injA)
        (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hT
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
          rw [hF] at hT
          by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
          · exact (hδM1_half l u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).2.2.1 (hT_sub_res hT)
          · push Not at h1
            rw [sep.hMA1_collar l (u', w') (hn ▸ h1.le)] at hT
            rcases T.subset_body_union_puncture (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hT) with hB | hP
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
                ⟨(u', w'), mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open), rfl⟩ hB
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l) ⟨(u', w'), rfl⟩ hP)
        (hdpA l sgn hA8 hρ0 hρ32 h8α_dpA).1 (hdpA l sgn hA8 hρ0 hρ32 h8α_dpA).2
        ((sep.hMA1_small l).mono ((sep.M_A1 l).swarmParSubCap_range_subset sgn hA8 hρ0 hρ32))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing _ ∈ _ at hbdy
          rw [hF] at hbdy
          exact (hδM1_half l u' (hn ▸ hu.le) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1
            (mem_iUnion.mpr ⟨m, hbdy⟩))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
          by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
          · obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32
              (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing _ ∈ _ at hm
            rw [hF] at hm
            exact (hδM1_half l u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).2.1
              (mem_iUnion.mpr ⟨m, hm⟩)
          · exact disjoint_left.mp (swM1Donor_MA_par_outer_clear_neckSlab (sep := sep)
              hFull.cornerChart_imgBall_pairwise_disjoint l m sgn hα0 hα200 hρ0 hρ8 T) ⟨u, le_of_not_ge h1, rfl⟩ hm)
        (fun m => (hTrA m).1) (fun m => (hTrA m).2.1) (fun m => (hTrA m).2.2)
        hZext_cl hT_disj_Zext (by
          rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hS
          obtain ⟨u', w', _, _, _, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
          rw [hF] at hS
          exact (hδM1_Z l u' w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1 hS)
    exact ⟨C_ext, ⟨hSm, hBdy, hNS, hIn, hTr, hPair⟩, hDthin, hZ, hFin⟩
  · -- B-side (`side = true`):
    let CB := (sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32
    have hTrB (m : Qv.Q.S.κ) := (hTransfer l m sgn hB8 hρ0 hρ32
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by rw [abs_neg]; exact h8α_tr)).2
    obtain ⟨C_ext, hSm, hBdy, hNS, hIn, hTr, hPair, hDthin, hZ, hFin⟩ :=
      sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 true
        (fun p => by
          change ((preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).swarmParSubDisc
            sgn hB8 hρ0 hρ32).map p = T.torusMap (torusBasisBMap p)
          rw [T.basisB_eq p]
          exact (((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hρ0 hρ32).disc.agrees_boundary p).symm)
        CB
        (swM1Donor_parSubCap_injOn_outer (sep.M_B1 l) (δ_inj := 1) (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
          exact swarmMeridianB_handle_injective <|
            (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq)
          sgn hB8 hρ0 hρ32 (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
        (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hT
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
          rw [hF] at hT
          by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
          · exact (hδM1_half l u' (hn ▸ h1) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2.2.2.2
              (hT_sub_res hT)
          · push Not at h1
            rw [sep.validMB1.hCollar l (u', w') (hn ▸ h1.le),
              ← outCaps.toF3S2.clean.capB_outer_eq l (u', w') (hn ▸ h1.le)] at hT
            rcases T.subset_body_union_puncture (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hT) with hB | hP
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l)
                ⟨(u', w'), mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open), rfl⟩ hB
            · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l l) ⟨(u', w'), rfl⟩ hP)
        (hdpB l sgn hB8 hρ0 hρ32 h8α_dpB).1 (hdpB l sgn hB8 hρ0 hρ32 h8α_dpB).2
        ((sep.validMB1.hSmall l).mono ((sep.M_B1 l).swarmParSubCap_range_subset sgn hB8 hρ0 hρ32))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.framing _ ∈ _ at hbdy
          rw [hF] at hbdy
          exact (hδM1_half l u' (hn ▸ hu.le) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2.2.2.1
            (mem_iUnion.mpr ⟨m, hbdy⟩))
        (fun m => by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
          by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
          · have hCeq : ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.core u =
                (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (-(8 * α)))) :=
              (sep.M_B1 l).swarmParSubCap_core_central sgn hB8 hρ0 hρ32 h1
            rw [hCeq] at hm
            exact hδM1_Bns l (-(8 * α)) (by linarith) (by linarith) u h1 (mem_iUnion.mpr ⟨m, hm⟩)
          · exact disjoint_left.mp (swM1Donor_MB_par_outer_clear_neckSlab (sep := sep)
              hFull.cornerChart_imgBall_pairwise_disjoint l m sgn hα0 hα200 hρ0 hρ8) ⟨u, le_of_not_ge h1, rfl⟩ hm)
        (fun m => (hTrB m).1) (fun m => (hTrB m).2.1) (fun m => (hTrB m).2.2)
        hZext_cl hT_disj_Zext (by
          rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hS
          obtain ⟨u', w', _, _, _, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
          rw [hF] at hS
          exact (hδM1_Z l u' w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2 hS)
    exact ⟨C_ext, ⟨hSm, hBdy, hNS, hIn, hTr, hPair⟩, hDthin, hZ, hFin⟩

/-- **Drop-In `Z_S1` Both-Sides Thinned Donor Top Caps (Direct From `SwM1DonorSepExtra`!)**:
Exact zero-friction replacement for `Sub25BInj_08D.sub25BInj_exists_reservedDonor_topCaps_bothSides_v3`
requiring ONLY `hExtra : SwM1DonorSepExtra sep` (discharged unconditionally from `Sub24Prot_03A/03B`!). -/
theorem swM1Donor_exists_reservedDonor_topCaps_bothSides_v3
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hExtra : SwM1DonorSepExtra sep) :
    let Z_S1 := ⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening
    ∃ α_top : Qv.Q.S.κ → ℝ, (∀ l, 0 < α_top l ∧ α_top l ≤ 1 / 200) ∧
      ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
        (_hα0 : 0 < α) (_hα_lt : α < α_top l) (hρ0 : 0 < ρ) (_hρ8 : ρ ≤ α / 8)
        {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
        (_hT_disj_S1 : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_S1)
        {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1),
        let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
        ∀ side : Bool,
          ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side),
            CdxUltra25TopCapGood (sep := sep) C_ext ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
            C_ext.disc.doublePoints.Finite := by
  intro Z_S1
  have hZS1_cl : IsClosed Z_S1 :=
    (s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed
  have hS1_disj (l k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening
      (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase l k).union_left
      (disjoint_iUnion_left.mpr fun j => (sep.hM1_clear_stage1Tor l k j).mono_right fun _ h => h.imp_right Or.inr)
  exact swM1Donor_exists_reservedDonor_topCaps_bothSides_of_Zext (sep := sep) hFull hExtra hZS1_cl
    (fun l => ⟨(disjoint_iUnion_left.mpr fun k => (hS1_disj l k).mono_right subset_union_left).symm,
      (disjoint_iUnion_left.mpr fun k => (hS1_disj l k).mono_right subset_union_right).symm⟩)

/-- **Full `CdxUltra25B_85` Adaptive Donor Transfers + Both-Sides Thinned Donor Top Caps**:
Plugs `α_top l / 2` into `cdxUltra25B_adaptive_actual_selected_hit_transfers` using ONLY
`hExtra : SwM1DonorSepExtra sep` — equipping EVERY thinned reserved Prop. 16.2 donor `D p`
(`v0AllCapBdy`-clear, `stage4PieceRadius_A3` small) with BOTH thinned donor top caps
`CA_ext p, CB_ext p` (`CdxUltra25TopCapGood`, `D p`/`Z_S1`-clear, `doublePoints.Finite`). -/
theorem swM1Donor_adaptive_actual_selected_hit_transfers_with_v3_topCaps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hExtra : SwM1DonorSepExtra sep) :
    ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (α ρ : S2BPuncIdx Sel → ℝ)
      (ha : ∀ p, |α p| ≤ 1 / 16) (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1 / 32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
        false (α p) (ρ p) (ha p) (hw p) (hw' p)),
      let F := fun p => (T p).torusMap ∘ torusNormalScale (1 / 2)
      let D := fun p => F p '' modelPuncturedTorus4D
      let Z_S1 := ⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening
      (∀ p, 0 < α p ∧ α p ≤ 1 / 200 ∧ ρ p ≤ α p / 8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p k, Disjoint ((T p).torusMap '' modelPuncturedTorus4D)
        (S1.T k).stage.toThickened.thickening) ∧
      (∀ p k, Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D p) ∧
        ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F p) U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
          InjOn (F p) modelPuncturedTorus4D) ∧
      (∀ p,
        let CA_bdry := sub25BInj_thinDonorBoundary (T p) (d := 1 / 2) (by norm_num) (by norm_num) false
        let CB_bdry := sub25BInj_thinDonorBoundary (T p) (d := 1 / 2) (by norm_num) (by norm_num) true
        ∃ (CA_ext : SmoothCap4D CA_bdry) (CB_ext : SmoothCap4D CB_bdry),
          CdxUltra25TopCapGood (sep := sep) CA_ext ∧
          CdxUltra25TopCapGood (sep := sep) CB_ext ∧
          Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) (D p) ∧
          Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) (D p) ∧
          Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
          Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
          CA_ext.disc.doublePoints.Finite ∧
          CB_ext.disc.doublePoints.Finite) := by
  obtain ⟨α_top, hα_top, hBuild⟩ :=
    swM1Donor_exists_reservedDonor_topCaps_bothSides_v3 (sep := sep) hFull hExtra
  obtain ⟨G, Sel, α, ρ, ha, hw, hw', T, hnum, hpw, hlf, hStage, hDual, hReg, _⟩ :=
    cdxUltra25B_adaptive_actual_selected_hit_transfers sep hFull hClear
      (fun l => α_top l / 2) (fun l => half_pos (hα_top l).1)
  refine ⟨G, Sel, α, ρ, ha, hw, hw', T,
    fun p => ⟨(hnum p).1, (hnum p).2.2.1, (hnum p).2.2.2⟩,
    hpw, hlf, hStage, hDual, hReg, fun p => ?_⟩
  have hlt : α p < α_top (cdxAstra25_partnerBase Sel p) := by
    have h1 := (hnum p).2.1
    have h2 := (hα_top (cdxAstra25_partnerBase Sel p)).1
    linarith
  obtain ⟨CA_ext, hGoodA, hDA, hS1A, hFinA⟩ :=
    hBuild (cdxAstra25_partnerBase Sel p) false (hnum p).1 hlt (hw p) (hnum p).2.2.2 (T p)
      (disjoint_iUnion_right.mpr (hStage p)) (d := 1 / 2) (by norm_num) (by norm_num) false
  obtain ⟨CB_ext, hGoodB, hDB, hS1B, hFinB⟩ :=
    hBuild (cdxAstra25_partnerBase Sel p) false (hnum p).1 hlt (hw p) (hnum p).2.2.2 (T p)
      (disjoint_iUnion_right.mpr (hStage p)) (d := 1 / 2) (by norm_num) (by norm_num) true
  exact ⟨CA_ext, CB_ext, hGoodA, hGoodB, hDA, hDB, hS1A, hS1B, hFinA, hFinB⟩

end BothSidesDonorTopCaps

section UncondSupplyAndRoot

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **ONE-STOP UNCONDITIONAL READY-TO-PLUG SUPPLY + BOTH-SIDES THINNED DONOR TOP CAPS (`k = 0`)**:
Directly from `Sub24ProtStage3Extra` (`Sub24Prot_03B` + `SwRootWire_02`), unconditionally delivers
`(oc, probe, ε, hε, hεA, S1, sep)` with `V0Stage1ClearV3_ClosedLoc` (reserving
`cdxUltra25B_angularReserveUnion Qv`), `Sub24ProtStage1HalfwayNeck`, `SwM1DonorSepExtra sep`, AND
the general per-donor cutoff `α_top` + both-sides thinned donor top-cap builder! -/
theorem swM1Donor_uncond_supply_with_bothSides_donor_topCaps
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
          cdxUltra25B_angularReserveUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (let Z_S1 := ⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening
       ∃ α_top : Qv.Q.S.κ → ℝ, (∀ l, 0 < α_top l ∧ α_top l ≤ 1 / 200) ∧
         ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
           (_hα0 : 0 < α) (_hα_lt : α < α_top l) (hρ0 : 0 < ρ) (_hρ8 : ρ ≤ α / 8)
           {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
           (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
           (_hT_disj_S1 : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_S1)
           {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1),
           let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
           ∀ side : Bool,
             ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side),
               CdxUltra25TopCapGood (sep := sep) C_ext ∧
               Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
               Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
               C_ext.disc.doublePoints.Finite) := by
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, hClear, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  exact ⟨oc, probe, ε, hε, hεA, S1, sep, hClear, hHalfway, hExtra,
    swM1Donor_exists_reservedDonor_topCaps_bothSides_v3 (sep := sep) hEx.toFull hExtra⟩

end UncondSupplyAndRoot

/-- **Enriched 1-Leaf Path Alpha `Sub2.5` Interface (With `SwM1DonorSepExtra` Supplied For Free!)**:
Upgrades `SwRootWireSub25ClosedLocHalfwayAngularReserve` by passing `SwM1DonorSepExtra sep`
directly alongside `S1`, `hClear`, `hHalfway`, and `sep`. -/
def SwM1DonorSub25ClosedLocHalfwayAngularReserve : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- **1-Leaf Endgame Root Endpoint With `SwM1DonorSepExtra` Supplied Unconditionally (`k = 0`)**:
Plugs directly into untouched frozen `Poincare4DModern.Core.hP1A_v3` → `poincare_4d_topological`! -/
theorem swM1Donor_hP1A_v3_of_halfwayAngularSub25_with_extra
    (h25 : SwM1DonorSub25ClosedLocHalfwayAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, hClearV3_CL, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, hInv2⟩ :=
    h25 η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 sep hClearV3_CL hHalfway hExtra
  have hClearCore := v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClearV3_CL
  obtain ⟨ownProbe, hS1_own⟩ := hClearCore.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hEx.toFull ownProbe S1 hS1_own
      hClearCore.1.1.2.1 hClearCore.1.1.2.2.1 hClearCore.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

#print axioms swM1Donor_exists_reservedDonor_topCaps_bothSides_of_Zext
#print axioms swM1Donor_exists_reservedDonor_topCaps_bothSides_v3
#print axioms swM1Donor_adaptive_actual_selected_hit_transfers_with_v3_topCaps
#print axioms swM1Donor_uncond_supply_with_bothSides_donor_topCaps
#print axioms swM1Donor_hP1A_v3_of_halfwayAngularSub25_with_extra

end Poincare4DModern.Core
