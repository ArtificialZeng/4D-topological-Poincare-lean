import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C2_M1HalfOffsetThresholds4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D

/-!
# `Sub25BInj_08D`: Both-Sides Frozen-V3 Stage-2 Top Caps on Reserved Thinned Prop. 16.2 Donors

Assembles `Sub25BInj_08A`..`08C2` into the two top-level Stage-2 top-cap theorems for normal-thinned
reserved BKKPR Ch. 16 Prop. 16.2 (Fig. 16.12) parallel donors `F := T.torusMap ∘ torusNormalScale d`:

1. **`sub25BInj_exists_reservedDonor_topCaps_bothSides_v3`**:
   Computes a single per-label cutoff `α_top : Qv.Q.S.κ → ℝ` (`0 < α_top l ≤ 1/200`) such that
   for EVERY `l`, `sgn`, `0 < α < α_top l`, `0 < ρ ≤ α / 8`, `d ∈ (0, 1)`, and ANY lifted parallel
   donor `T : SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32` avoiding `⋃ k, (S1.T k)`,
   constructs BOTH literal Stage-2 top caps `CA_ext` (`side = false`) and `CB_ext` (`side = true`)
   attached to `sub25BInj_thinDonorBoundary T hd0 hd1 side`, discharging ALL 9 frozen
   `V0Round1WitnessV3` top-cap clauses + full Stage-1 avoidance simultaneously!
2. **`sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps`**:
   Directly plugs `cutoff := fun l => α_top l / 2` into `CdxUltra25B_85`
   (`cdxUltra25B_adaptive_actual_selected_hit_transfers`), equipping EVERY thinned reserved
   Prop. 16.2 donor `F p := (T p).torusMap ∘ torusNormalScale (1/2)` (`d = 1/2`) of an actual
   generic selection `(G, Sel)` with BOTH frozen-V3 Stage-2 top caps `(CA_ext p, CB_ext p)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BothSidesReservedTopCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Theorem 2 (Both-Sides Frozen-V3 Stage-2 Top Caps on Thinned Reserved Prop. 16.2 Donors)**:
Produces a single per-label cutoff `α_top : Qv.Q.S.κ → ℝ` (`0 < α_top l ≤ 1/200`) such that for
EVERY `l`, `sgn`, `0 < α < α_top l`, `0 < ρ ≤ α / 8`, `d ∈ (0, 1)`, and ANY lifted parallel donor
`T : SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32` avoiding `⋃ k, (S1.T k)`, constructs
BOTH literal Stage-2 top caps `CA_ext` (`side = false`) and `CB_ext` (`side = true`) on the
thinned donor `F := T.torusMap ∘ torusNormalScale d`, discharging ALL 9 frozen
`V0Round1WitnessV3` top-cap clauses + full Stage-1 avoidance simultaneously! -/
theorem sub25BInj_exists_reservedDonor_topCaps_bothSides_v3
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hM1_inner_clear_resShell : ∀ l : Qv.Q.S.κ,
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell) ∧
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell))
    (hMA1_dp_inner : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
      (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hMA1_self_transv : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
      (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (sep.M_A1 l).disc) (discCoreMap4D (sep.M_A1 l).disc) u.1 v.1) :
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
            HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing) ∧
            (∀ m : Qv.Q.S.κ,
              Disjoint (C_ext.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
                (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
                 Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
            (∀ m : Qv.Q.S.κ,
              Disjoint (Set.range C_ext.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
            (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
              C_ext.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) ∧
            (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
              C_ext.disc.core u = (sep.M_B1 m).disc.core v →
                IsManifoldTransverseAt 4 (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
            (∀ m : Qv.Q.S.κ,
              Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
                C_ext.disc.core (sep.M_B1 m).disc.core
                {p : ClosedD2 × ClosedD2 | C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
                (fun p => manifoldTransverseSign4D P.orient
                  (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
            C_ext.disc.doublePoints.Finite := by
  classical
  intro Z_S1
  have hZS1_cl : IsClosed Z_S1 :=
    (s2b_stage1_thickening_lf S1).isClosed_iUnion fun k => (S1.T k).stage.toThickened.isCompact_thickening.isClosed
  obtain ⟨ε_tr, hεtr, hTransfer⟩ :=
    extra05E_parSubCap_simultaneous_transfer sep.M_A1 sep.M_B1 P.orient P.continuous_r P.proper_r
      (v0Stage4Obs_isClosed Qv hLift) (extra05_r1CapRadius η_fill)
      (s2b_sep_MA1_lf sep) (s2b_sep_MB1_lf sep) sep.hM1_hit_inner sep.hM1_hit_transv
      (fun l k isB => ⟨(sep.hM1_pair l k isB).choose⟩)
  choose δ_M1 hδM10 _ hδM1_half hδM1_Bns hδM1_S1 using
    sub25BInj_M1_half_offset_thresholds (sep := sep) hFull hM1_inner_clear_resShell
  choose ε_dpA hεdpA0 _ hdpA using fun l => sub25BInj_parSubCap_dp_inner_and_fin P.orient (sep.M_A1 l)
    (hMA1_dp_inner l) (hMA1_self_transv l) (sep.hMA1_finDP l)
  choose ε_dpB hεdpB0 _ hdpB using fun l => sub25BInj_parSubCap_dp_inner_and_fin P.orient (sep.M_B1 l)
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
  refine ⟨α_top, hα_top_bounds, fun l sgn α ρ hα0 hα_lt hρ0 hρ8 hα16 hρ32 T hT_disj_S1 d hd0 hd1 side => ?_⟩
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
      (Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell := by
    rintro _ ⟨z, hz, rfl⟩; rw [T.torusMap_eq]
    exact ⟨_, cdxUltra25B_parTorus_punctured_sub_angularReserveShell sgn hα0 hα200 hρ0 hρ8 ⟨z, hz, rfl⟩, rfl⟩
  cases side
  · -- A-side (`side = false`):
    let CA := (sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32
    have hTrA (m : Qv.Q.S.κ) := (hTransfer l m sgn hA8 hρ0 hρ32 (by rw [abs_of_pos (by linarith)]; linarith) h8α_tr).1
    refine sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 false
      (fun p => by
        change ((preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).swarmParSubDisc
          sgn hA8 hρ0 hρ32).map p = T.torusMap (torusBasisAMap p)
        rw [T.basisA_eq p]
        exact (((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn hA8 hρ0 hρ32).disc.agrees_boundary p).symm)
      CA
      (sub25BInj_parSubCap_injOn_outer (sep.M_A1 l) (δ_inj := outCaps.toF3S2.deltaInjA l)
        (fun p₁ hp₁ p₂ hp₂ hEq => by
          rw [sep.hMA1_collar l p₁ hp₁.1, sep.hMA1_collar l p₂ hp₂.1] at hEq
          exact outCaps.toF3S2.capA_outer_injOn l hp₁ hp₂ hEq) sgn hA8 hρ0 hρ32 h9α_injA)
      (by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hT
        obtain ⟨u', w', _, _, hn, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
        rw [hF] at hT
        by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
        · exact (hδM1_half l u' (by rw [hn]; exact h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).2.2.1 (hT_sub_res hT)
        · push Not at h1
          rw [sep.hMA1_collar l (u', w') (by rw [hn]; exact h1.le)] at hT
          rcases T.subset_body_union_puncture (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hT) with hB | hP
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l)
              ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact mem_ball_zero_iff.mp hp_open), rfl⟩ hB
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l) ⟨(u', w'), rfl⟩ hP)
      (hdpA l sgn hA8 hρ0 hρ32 h8α_dpA).1 (hdpA l sgn hA8 hρ0 hρ32 h8α_dpA).2
      ((sep.hMA1_small l).mono ((sep.M_A1 l).swarmParSubCap_range_subset sgn hA8 hρ0 hρ32))
      (fun m => by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
        obtain ⟨u', w', _, _, hn, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32
          (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing _ ∈ _ at hbdy
        rw [hF] at hbdy
        exact (hδM1_half l u' (by rw [hn]; exact hu.le) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1
          (mem_iUnion.mpr ⟨m, hbdy⟩))
      (fun m => by
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
        by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
        · obtain ⟨u', w', _, _, hn, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32
            (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change ((sep.M_A1 l).swarmParSubCap sgn hA8 hρ0 hρ32).disc.framing _ ∈ _ at hm
          rw [hF] at hm
          exact (hδM1_half l u' (by rw [hn]; exact h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).2.1
            (mem_iUnion.mpr ⟨m, hm⟩)
        · exact disjoint_left.mp (sub25BInj_MA_par_outer_clear_neckSlab (sep := sep)
            hFull.cornerChart_imgBall_pairwise_disjoint l m sgn hα0 hα200 hρ0 hρ8 T) ⟨u, le_of_not_ge h1, rfl⟩ hm)
      (fun m => (hTrA m).1) (fun m => (hTrA m).2.1) (fun m => (hTrA m).2.2)
      hZS1_cl hT_disj_S1 (by
        rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hS
        obtain ⟨u', w', _, _, _, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
        rw [hF] at hS
        exact (hδM1_S1 l u' w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1 hS)
  · -- B-side (`side = true`):
    let CB := (sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32
    have hTrB (m : Qv.Q.S.κ) := (hTransfer l m sgn hB8 hρ0 hρ32
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by rw [abs_neg]; exact h8α_tr)).2
    refine sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 true
      (fun p => by
        change ((preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).swarmParSubDisc
          sgn hB8 hρ0 hρ32).map p = T.torusMap (torusBasisBMap p)
        rw [T.basisB_eq p]
        exact (((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hρ0 hρ32).disc.agrees_boundary p).symm)
      CB
      (sub25BInj_parSubCap_injOn_outer (sep.M_B1 l) (δ_inj := 1) (fun p₁ hp₁ p₂ hp₂ hEq => by
        rw [sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
        exact swarmMeridianB_handle_injective <|
          (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq) sgn hB8 hρ0 hρ32
        (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
      (by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hT
        obtain ⟨u', w', _, _, hn, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
        rw [hF] at hT
        by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
        · exact (hδM1_half l u' (by rw [hn]; exact h1) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2.2.2.2
            (hT_sub_res hT)
        · push Not at h1
          rw [sep.validMB1.hCollar l (u', w') (by rw [hn]; exact h1.le),
            ← outCaps.toF3S2.clean.capB_outer_eq l (u', w') (by rw [hn]; exact h1.le)] at hT
          rcases T.subset_body_union_puncture (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hT) with hB | hP
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l)
              ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact mem_ball_zero_iff.mp hp_open), rfl⟩ hB
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l l) ⟨(u', w'), rfl⟩ hP)
      (hdpB l sgn hB8 hρ0 hρ32 h8α_dpB).1 (hdpB l sgn hB8 hρ0 hρ32 h8α_dpB).2
      ((sep.validMB1.hSmall l).mono ((sep.M_B1 l).swarmParSubCap_range_subset sgn hB8 hρ0 hρ32))
      (fun m => by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbdy
        obtain ⟨u', w', _, _, hn, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32
          (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        change ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.framing _ ∈ _ at hbdy
        rw [hF] at hbdy
        exact (hδM1_half l u' (by rw [hn]; exact hu.le) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2.2.2.1
          (mem_iUnion.mpr ⟨m, hbdy⟩))
      (fun m => by
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
        by_cases h1 : ‖(u : Euc2)‖ ≤ 1 / 2
        · have hCeq : ((sep.M_B1 l).swarmParSubCap sgn hB8 hρ0 hρ32).disc.core u =
              (sep.M_B1 l).disc.extMap (euc2ProdToEuc4 (u.1, SwarmV5.swarmCapOffset (-(8 * α)))) :=
            (sep.M_B1 l).swarmParSubCap_core_central sgn hB8 hρ0 hρ32 h1
          rw [hCeq] at hm
          exact hδM1_Bns l (-(8 * α)) (by linarith) (by linarith) u h1 (mem_iUnion.mpr ⟨m, hm⟩)
        · exact disjoint_left.mp (sub25BInj_MB_par_outer_clear_neckSlab (sep := sep)
            hFull.cornerChart_imgBall_pairwise_disjoint l m sgn hα0 hα200 hρ0 hρ8) ⟨u, le_of_not_ge h1, rfl⟩ hm)
      (fun m => (hTrB m).1) (fun m => (hTrB m).2.1) (fun m => (hTrB m).2.2)
      hZS1_cl hT_disj_S1 (by
        rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ hS
        obtain ⟨u', w', _, _, _, hwn, hF⟩ := sub25BInj_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
        rw [hF] at hS
        exact (hδM1_S1 l u' w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2 hS)

/-- **Theorem 3 (Direct Integration with `CdxUltra25B_85`)**:
Plugs `cutoff := fun l => α_top l / 2` into `cdxUltra25B_adaptive_actual_selected_hit_transfers`,
equipping EVERY thinned reserved Prop. 16.2 donor `F p := (T p).torusMap ∘ torusNormalScale (1/2)`
(`d = 1/2`) of an actual generic selection `(G, Sel)` with BOTH frozen-V3 Stage-2 top caps
`CA_ext p, CB_ext p` (all 9 frozen `V0Round1WitnessV3` top-cap clauses + Stage-1 avoidance)
alongside its regular half-normal receiving annulus `A p` and transverse pole hit `e p`! -/
theorem sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hM1_inner_clear_resShell : ∀ l : Qv.Q.S.κ,
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell) ∧
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdxUltra25B_angularReserveShell))
    (hMA1_dp_inner : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
      (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hMA1_self_transv : ∀ (l : Qv.Q.S.κ) (u v : ClosedD2), u ≠ v →
      (sep.M_A1 l).disc.core u = (sep.M_A1 l).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (sep.M_A1 l).disc) (discCoreMap4D (sep.M_A1 l).disc) u.1 v.1) :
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
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D p)) ∧
      (∀ (p : S2BPuncIdx Sel) (side : Bool),
        ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary (T p) (d := 1 / 2) (by norm_num) (by norm_num) side),
          HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing) ∧
          (∀ m : Qv.Q.S.κ,
            Disjoint (C_ext.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
              (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
               Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
          (∀ m : Qv.Q.S.κ,
            Disjoint (Set.range C_ext.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
          (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
            C_ext.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) ∧
          (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
            C_ext.disc.core u = (sep.M_B1 m).disc.core v →
              IsManifoldTransverseAt 4 (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
          (∀ m : Qv.Q.S.κ,
            Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
              C_ext.disc.core (sep.M_B1 m).disc.core
              {q : ClosedD2 × ClosedD2 | C_ext.disc.core q.1 = (sep.M_B1 m).disc.core q.2}
              (fun q => manifoldTransverseSign4D P.orient
                (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) q.1.1 q.2.1))) ∧
          Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) (D p) ∧
          Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) Z_S1 ∧
          C_ext.disc.doublePoints.Finite) := by
  obtain ⟨α_top, hα_top, hBuild⟩ :=
    sub25BInj_exists_reservedDonor_topCaps_bothSides_v3 (sep := sep) hFull
      hM1_inner_clear_resShell hMA1_dp_inner hMA1_self_transv
  obtain ⟨G, Sel, α, ρ, ha, hw, hw', T, hnum, hpw, hlf, hStage, _, hReg, _⟩ :=
    cdxUltra25B_adaptive_actual_selected_hit_transfers sep hFull hClear
      (fun l => α_top l / 2) (fun l => half_pos (hα_top l).1)
  refine ⟨G, Sel, α, ρ, ha, hw, hw', T, hpw, hlf, fun p => ⟨(hReg p).1, (hReg p).2.1⟩, fun p side => ?_⟩
  have hlt : α p < α_top (cdxAstra25_partnerBase Sel p) := by
    have h1 := (hnum p).2.1
    have h2 := (hα_top (cdxAstra25_partnerBase Sel p)).1
    linarith
  exact hBuild (cdxAstra25_partnerBase Sel p) false (hnum p).1 hlt (hw p) (hnum p).2.2.2 (T p)
    (disjoint_iUnion_right.mpr (hStage p)) (d := 1 / 2) (by norm_num) (by norm_num) side

end BothSidesReservedTopCaps

#print axioms sub25BInj_exists_reservedDonor_topCaps_bothSides_v3
#print axioms sub25BInj_adaptive_actual_selected_hit_transfers_with_v3_topCaps

end Poincare4DModern.Core
