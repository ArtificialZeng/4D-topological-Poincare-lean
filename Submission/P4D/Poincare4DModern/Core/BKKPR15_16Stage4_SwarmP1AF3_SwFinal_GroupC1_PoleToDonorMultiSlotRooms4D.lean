/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE1_DonorDisjBaseAndRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupF_BranchRoomsAndSlot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Endgame — Group C1 (`SwFinal_GroupC1`): Pole-to-Donor Multi-Slot Open Rooms & 7-Field Closer (`#28/#29/#31/#33/#34/#35/#41`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC1_PoleToDonorMultiSlotRooms4D`)

Compact (`≤ 22 KB`), zero-overlap Group C support module (per `#478` #3) built on compiled
`SwFinal_01` + `SwFinal_GroupE1` + `SwFinal_GroupF` + `Sub24_08F2` + `SwP1MidJ_02D2`:

1. **`swFinalC1_puncBox_sub_cornerOpenBall_and_clears`**:
   Certifies that the compact per-slot donor puncture-box skeleton
   `K_box i := sub24_08F2_donorPuncBox ((R i.1).torus i.2)` is pairwise disjoint, locally finite,
   contains the exact donor pole `((R i.1).torus i.2).torusMap (torusChordMap 0)`, lies strictly
   inside `(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall`, and clears ALL
   of `swFinalTopAll CA_ext CB_ext` (own via `Sub24_08F2` Gap 3 + foreign via `h04A`), ALL original
   cap 2D cores `⋃ y, Set.range (G.C y).disc.core`, ALL foreign full donors `D_full j (j ≠ i)`,
   `stage3WhitneyObstacle P Qv.Q.S.F'`, `swarmRound2ExactDualCore`, and `extra05E_crescentUnion Qv`.
2. **`swFinalC1_exists_poleToDonor_multiSlot_openRooms`**:
   Constructs BOTH the pole-covering pairwise-disjoint locally-finite open corridors `U_box i`
   (`K_box i ⊆ U_box i ⊆ cornerChart (partnerBase i.2).imgBall ∩ N_br (owner i)`) AND the exact
   Group-C obstacle-free open corridors `W_out i := U_box i ∩ (swFinalSlotObs sep (owner i).1)ᶜ`
   clearing `swFinalSlotObs`, `swFinalZeroCores`, `AllCores`, `swFinalTopAll`, and all foreign
   full donors `D_full j (j ≠ i)`.
3. **`swFinalC1_midJ02D_zone2_sub_puncBox`** & **`swFinalC1_midJ02D_zone1_radius_in_Ubox`**:
   Connects `SwP1MidJ_02D`'s two-zone output directly into `U_box i`: Zone 2 (both `‖q‖ < 1/4, ‖v‖ < d_thin`
   and `r_unell/2 ≤ ‖q‖ ≤ 1/4, ‖v‖ ≤ 1`) lies inside `K_box i ⊆ U_box i` unconditionally, while
   Zone 1 lands inside `U_box i` whenever `2 * ρ_w + (1 + L_φ) * R_mid < r_zone1 i`!
4. **`swFinalC1_close_groupC_7fields_of_in_Wout`**:
   From `∀ i, (A_out i).F '' cdx25B_annulus ⊆ W_out i` (equivalently `⊆ U_box i` + local
   `swFinalSlotObs` clearance!), discharges ALL **7** verbatim `Sub24_08F3` Group-C/E2 ledger fields
   in one call: **`#28` (`hOut_pw`), `#29` (`hOut_lf`), `#31` (`hOut_disj_otherD`), `#33` (`hOut_obs`),
   `#34` (`hOut_zero`), `#35` (`hOut_N`), and `#41` (`hTop_core_out`)**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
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

section GroupC1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "I_pos" => {x : I_par // Sel.P x ≠ ∅}
local notation "J_don" => Bool × S2BPuncIdx Sel

private lemma swFinalC1_fullDonor_sub_cornerOpenBall (i : J_don) :
    swFinalE1FullDonor R i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall := by
  let l := cdxAstra25_partnerBase Sel i.2
  let ch := (Qv.Q.cornerChart l).chart
  rintro _ ⟨z, hz, rfl⟩
  rw [((R i.1).torus i.2).torusMap_eq]
  have hlt4 : ‖swarmParTorusMap false ((R i.1).num.offset i.2) ((R i.1).num.width i.2) z‖ < 4 :=
    mem_ball_zero_iff.mp (swarmParTorusMap_mem_ball4 false ((R i.1).num.offset_bd i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2) hz)
  refine ⟨ch.scaledAffine (swarmParTorusMap false ((R i.1).num.offset i.2) ((R i.1).num.width i.2) z), ?_, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
  have h4 := (Qv.Q.cornerChart l).scale_four
  nlinarith [ch.scale_pos]

private lemma swFinalC1_pole_mem_puncBox (i : J_don) :
    ((R i.1).torus i.2).torusMap (torusChordMap 0) ∈ sub24_08F2_donorPuncBox ((R i.1).torus i.2) := by
  refine ⟨0, ?_, rfl⟩
  have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
    change euc4ToEuc2Prod (euc2ProdToEuc4 (0, 0)) = (0, 0)
    exact euc4ToEuc2Prod_euc2ProdToEuc4 (0, 0)
  change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod (0 : Euc4)).2‖ ≤ 1
  rw [h0]; norm_num

private lemma swFinalC1_slotObs_isClosed
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) (x : I_par) :
    IsClosed (swFinalSlotObs sep x) :=
  (((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x).union
    (S1.T x.1).stage.toThickened.isCompact_thickening.isClosed).union
    Qv.Q.S.isClosed_obstacleW).union (bdyV2_v6StepDKbB_isClosed Qv)

private lemma swFinalC1_norm_euc2Prod (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [hsq, norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

/-! ## Section 1: Compact Puncture-Box Skeleton & Multi-Slot Open Rooms (`W_out`) -/

/-- **Compact Puncture-Box Skeleton Package (`swFinalC1_puncBox_sub_cornerOpenBall_and_clears`)**:
Directly from `SwV3BSub32Canonical04AGood` + `Sub24_08F2` Gap 3 (`hTop_punc`), proves that
`K_box i := sub24_08F2_donorPuncBox ((R i.1).torus i.2)` is compact, closed, pairwise disjoint,
locally finite, contains the donor pole, sits inside `(Qv.Q.cornerChart l_i).chart.imgOpenBall`,
and clears ALL of `swFinalTopAll`, ALL original cap 2D cores, ALL foreign full donors,
`stage3WhitneyObstacle`, `swarmRound2ExactDualCore`, and `extra05E_crescentUnion Qv`. -/
theorem swFinalC1_puncBox_sub_cornerOpenBall_and_clears
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hTop_punc : ∀ i : J_don,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2))) :
    let K_box : J_don → Set M := fun i => sub24_08F2_donorPuncBox ((R i.1).torus i.2)
    (∀ i, IsCompact (K_box i)) ∧
    (∀ i, IsClosed (K_box i)) ∧
    Pairwise (Disjoint on K_box) ∧
    LocallyFinite K_box ∧
    (∀ i, ((R i.1).torus i.2).torusMap (torusChordMap 0) ∈ K_box i) ∧
    (∀ i, K_box i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall) ∧
    (∀ i, Disjoint (K_box i) (swFinalTopAll CA_ext CB_ext)) ∧
    (∀ i, Disjoint (K_box i) (⋃ y : I_par, Set.range (G.C y).disc.core)) ∧
    (∀ i j : J_don, j ≠ i → Disjoint (K_box i) (swFinalE1FullDonor R j)) ∧
    (∀ i, Disjoint (K_box i) (stage3WhitneyObstacle P Qv.Q.S.F')) ∧
    (∀ i, (∀ m : Qv.Q.S.κ, Disjoint (K_box i) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (K_box i) (extra05E_crescentUnion Qv)) := by
  intro K_box
  have hSubFull (i : J_don) : K_box i ⊆ swFinalE1FullDonor R i :=
    sub24_08F2_donorPuncBox_subset_full ((R i.1).torus i.2)
  have hCpt (i : J_don) : IsCompact (K_box i) :=
    sub24_08F2_donorPuncBox_isCompact ((R i.1).torus i.2)
  refine ⟨hCpt, fun i => (hCpt i).isClosed,
    fun i j hij => (h04A.hR_pw hij).mono (hSubFull i) (hSubFull j),
    h04A.hR_lf.subset hSubFull,
    swFinalC1_pole_mem_puncBox,
    fun i => (hSubFull i).trans (swFinalC1_fullDonor_sub_cornerOpenBall i),
    fun i => Set.disjoint_iUnion_right.mpr fun j => ?_,
    fun i => (h04A.hDon i).2.2.2.2.2.2.1.mono_left (hSubFull i),
    fun i j hji => (h04A.hR_pw hji.symm).mono_left (hSubFull i),
    fun i => ((R i.1).torus i.2).disjoint_obstacle.mono_left (hSubFull i),
    fun i => ?_⟩
  · by_cases hji : j = i
    · subst hji; exact (hTop_punc j).symm
    · exact ((h04A.hDon j).2.2.2.2.2.2.2.2.2.2 i (Ne.symm hji)).symm.mono_left (hSubFull i)
  · obtain ⟨hEx, hCr⟩ := sub24_08F3_fullDonor_clear_exactDual_and_crescent hFull sep
      ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).torus i.2)
    exact ⟨fun m => (hEx m).mono_left (hSubFull i), hCr.mono_left (hSubFull i)⟩

/-- **Multi-Slot Open Pole-to-Donor Corridors (`swFinalC1_exists_poleToDonor_multiSlot_openRooms`)**:
Constructs BOTH:
- `U_box : J_don → Set M` (pole-covering pairwise-disjoint locally-finite open puncture-box rooms
  `K_box i ⊆ U_box i ⊆ cornerChart (partnerBase i.2).imgBall ∩ N_br (owner i)` clearing
  `swFinalTopAll`, `AllCores`, and all foreign `D_full j`), AND
- `W_out : J_don → Set M := fun i => U_box i ∩ (swFinalSlotObs sep (owner i).1)ᶜ` (exact Group C
  open rooms clearing `swFinalSlotObs`, `swFinalZeroCores`, `AllCores`, `swFinalTopAll`, and all
  foreign full donors `D_full j (j ≠ i)`!). -/
theorem swFinalC1_exists_poleToDonor_multiSlot_openRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hTop_punc : ∀ i : J_don,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2)))
    (N_br : I_pos → Set M)
    (hN_open : ∀ x : I_pos, IsOpen (N_br x))
    (hK_in_N : ∀ i : J_don, sub24_08F2_donorPuncBox ((R i.1).torus i.2) ⊆ N_br (swFinalGroupF_owner Sel i)) :
    ∃ (U_box W_out : J_don → Set M),
      -- Pole-covering open puncture-box corridors `U_box` (direct containment target for `SwP1MidJ_02D`!)
      (∀ i, IsOpen (U_box i)) ∧
      (∀ i, sub24_08F2_donorPuncBox ((R i.1).torus i.2) ⊆ U_box i) ∧
      (∀ i, U_box i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall ∩
        N_br (swFinalGroupF_owner Sel i)) ∧
      Pairwise (Disjoint on U_box) ∧
      LocallyFinite U_box ∧
      (∀ i, Disjoint (U_box i) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ i, Disjoint (U_box i) (⋃ y : I_par, Set.range (G.C y).disc.core)) ∧
      (∀ i j : J_don, j ≠ i → Disjoint (U_box i) (swFinalE1FullDonor R j)) ∧
      -- Exact Group-C obstacle-free open corridors `W_out i := U_box i ∩ (swFinalSlotObs sep (owner i).1)ᶜ`
      (∀ i, W_out i = U_box i ∩ (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)ᶜ) ∧
      (∀ i, IsOpen (W_out i)) ∧
      (∀ i, W_out i ⊆ U_box i) ∧
      (∀ i, W_out i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall ∩
        N_br (swFinalGroupF_owner Sel i)) ∧
      Pairwise (Disjoint on W_out) ∧
      LocallyFinite W_out ∧
      (∀ i, Disjoint (W_out i) (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)) ∧
      (∀ i, Disjoint (W_out i) (swFinalZeroCores G Sel)) ∧
      (∀ i, Disjoint (W_out i) (⋃ y : I_par, Set.range (G.C y).disc.core)) ∧
      (∀ i, Disjoint (W_out i) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ i j : J_don, j ≠ i → Disjoint (W_out i) (swFinalE1FullDonor R j)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let K_box : J_don → Set M := fun i => sub24_08F2_donorPuncBox ((R i.1).torus i.2)
  obtain ⟨_, hK_cl, hK_pw, hK_lf, _, hK_openBall, hK_top, hK_cores, hK_forD, _, _⟩ :=
    swFinalC1_puncBox_sub_cornerOpenBall_and_clears hFull h04A hTop_punc
  let AllCores : Set M := ⋃ y : I_par, Set.range (G.C y).disc.core
  have hAllCores_cl : IsClosed AllCores :=
    (G.lf.subset fun y => (G.C y).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y).disc.core.continuous).isClosed
  have hTopAll_cl : IsClosed (swFinalTopAll CA_ext CB_ext) :=
    (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1
  let ForD (i : J_don) : Set M := ⋃ j : {j : J_don // j ≠ i}, swFinalE1FullDonor R j.1
  have hForD_cl (i : J_don) : IsClosed (ForD i) :=
    (h04A.hR_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
        (((R j.1.1).torus j.1.2).htor_cd.continuousOn.mono ((R j.1.1).torus j.1.2).htor_dom_full)).isClosed
  let U_req (i : J_don) : Set M :=
    (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall ∩
      N_br (swFinalGroupF_owner Sel i) ∩
      (swFinalTopAll CA_ext CB_ext)ᶜ ∩
      AllCoresᶜ ∩
      (ForD i)ᶜ
  have hUreq_open (i : J_don) : IsOpen (U_req i) :=
    ((((Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.isOpen_imgOpenBall.inter
      (hN_open (swFinalGroupF_owner Sel i))).inter hTopAll_cl.isOpen_compl).inter
      hAllCores_cl.isOpen_compl).inter (hForD_cl i).isOpen_compl
  have hK_sub_Ureq (i : J_don) : K_box i ⊆ U_req i := fun m hm =>
    ⟨⟨⟨⟨hK_openBall i hm, hK_in_N i hm⟩, Set.disjoint_left.mp (hK_top i) hm⟩,
      Set.disjoint_left.mp (hK_cores i) hm⟩,
      fun hF => by
        rcases Set.mem_iUnion.mp hF with ⟨⟨j, hji⟩, hmj⟩
        exact Set.disjoint_left.mp (hK_forD i j hji) hm hmj⟩
  obtain ⟨U_box, hUb_open, hK_Ub, hUb_sub, hUb_pw, hUb_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_box U_req hK_cl hK_pw hK_lf hUreq_open hK_sub_Ureq
  let W_out (i : J_don) : Set M := U_box i ∩ (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)ᶜ
  have hUb_ballN (i : J_don) :
      U_box i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall ∩
        N_br (swFinalGroupF_owner Sel i) := fun m hm =>
    ⟨(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall_subset_imgBall
      (hUb_sub i hm).1.1.1.1, (hUb_sub i hm).1.1.1.2⟩
  have hUb_top (i : J_don) : Disjoint (U_box i) (swFinalTopAll CA_ext CB_ext) :=
    Set.disjoint_left.mpr fun _ hm => (hUb_sub i hm).1.1.2
  have hUb_cores (i : J_don) : Disjoint (U_box i) AllCores :=
    Set.disjoint_left.mpr fun _ hm => (hUb_sub i hm).1.2
  have hUb_forD (i j : J_don) (hji : j ≠ i) : Disjoint (U_box i) (swFinalE1FullDonor R j) :=
    Set.disjoint_left.mpr fun _ hm hmj => (hUb_sub i hm).2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hmj⟩)
  have hZero_sub : swFinalZeroCores G Sel ⊆ AllCores :=
    Set.iUnion_subset fun y => Set.subset_iUnion (fun w : I_par => Set.range (G.C w).disc.core) y.1
  refine ⟨U_box, W_out, hUb_open, hK_Ub, hUb_ballN, hUb_pw, hUb_lf, hUb_top, hUb_cores, hUb_forD,
    fun _ => rfl,
    fun i => (hUb_open i).inter (swFinalC1_slotObs_isClosed hFull (swFinalGroupF_owner Sel i).1).isOpen_compl,
    fun _ => inter_subset_left,
    fun i => inter_subset_left.trans (hUb_ballN i),
    fun i j hij => (hUb_pw hij).mono inter_subset_left inter_subset_left,
    hUb_lf.subset fun _ => inter_subset_left,
    fun i => Set.disjoint_left.mpr fun _ hm => hm.2,
    fun i => ((hUb_cores i).mono_left inter_subset_left).mono_right hZero_sub,
    fun i => (hUb_cores i).mono_left inter_subset_left,
    fun i => (hUb_top i).mono_left inter_subset_left,
    fun i j hji => (hUb_forD i j hji).mono_left inter_subset_left⟩

/-! ## Section 2: Direct `SwP1MidJ_02D` Two-Zone Plug-In & 7-Field Group C Closer -/

/-- **Direct `SwP1MidJ_02D` Zone-2 Containment (`swFinalC1_midJ02D_zone2_sub_puncBox`)**:
BOTH Zone-2 sets in `SwP1MidJ_02D.swP1MidJ_02D_safe_splitRamp_and_poleToDonor_package` L1058–1060
lie unconditionally inside `sub24_08F2_donorPuncBox ((R i.1).torus i.2)`! -/
theorem swFinalC1_midJ02D_zone2_sub_puncBox (i : J_don) {r_unell d_thin : ℝ} (hd1 : d_thin ≤ 1) :
    let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∪
    H_don '' {w : Euc4 | r_unell / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
      ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆
      sub24_08F2_donorPuncBox ((R i.1).torus i.2) := by
  intro H_don
  have hSub := sub24_08F2_thinChordBox_subset_donorPuncBox ((R i.1).torus i.2)
    (d := 1 / 2) (by norm_num) (by norm_num)
  refine union_subset ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩; exact hSub ⟨w, ⟨hw.1.le, hw.2.le.trans hd1⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩; exact hSub ⟨w, ⟨hw.2.1, hw.2.2⟩, rfl⟩

/-- **Direct `SwP1MidJ_02D` Zone-1 Open-Radius Extraction (`swFinalC1_midJ02D_zone1_radius_in_Ubox`)**:
For any open `U` containing the donor pole `(Qv.Q.S.whitney l).core z_α`, extracts `r_zone1 > 0`
such that EVERY `SwP1MidJ_02D` Zone-1 point `(Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1 + u, v))`
satisfying `2 * ρ_w + (1 + L_φ) * R_mid < r_zone1` lies inside `U`! -/
theorem swFinalC1_midJ02D_zone1_radius_in_Ubox
    (l : Qv.Q.S.κ) (z_α : ClosedD2) {U : Set M} (hU_open : IsOpen U)
    (hPole_in : (Qv.Q.S.whitney l).core z_α ∈ U) :
    ∃ r_zone1 : ℝ, 0 < r_zone1 ∧
      ∀ {L_φ R_sync R_mid ρ_w : ℝ} {φ : Euc 2 → Euc 2},
        0 ≤ L_φ →
        (∀ v : Euc 2, ‖v‖ ≤ R_mid → ‖φ v‖ ≤ L_φ * ‖v‖) →
        2 * ρ_w + (1 + L_φ) * R_mid < r_zone1 →
        ∀ (u v : Euc 2), ‖v‖ ≤ R_mid →
          ‖u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ v‖ ≤ 2 * ρ_w →
          (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_α.1 + u, v)) ∈ U := by
  let W := Qv.Q.S.whitney l
  let z0 : Euc4 := euc2ProdToEuc4 (z_α.1, 0)
  have hz0_in : W.extMap z0 ∈ U := by
    have hEq : W.extMap z0 = W.core z_α := W.extMap_eq (z_α, ⟨0, mem_closedBall_self zero_le_one⟩)
    rwa [hEq]
  obtain ⟨r_z, hr_z0, hr_z⟩ := Metric.isOpen_iff.mp (hU_open.preimage W.contMDiff_extMap.continuous) z0 hz0_in
  refine ⟨r_z, hr_z0, fun {L_φ R_sync R_mid ρ_w φ} hLφ0 hφ_lip hsmall u v hv hu => ?_⟩
  apply hr_z
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (z_α.1 + u, v) - z0 = euc2ProdToEuc4 (u, v) := by
    ext k; fin_cases k <;> simp [z0, euc2ProdToEuc4]
  rw [hsub]
  have hb := swP1MidJ_02D1_shearBump_mem_Icc R_sync R_mid ‖v‖
  have hu_norm : ‖u‖ ≤ 2 * ρ_w + L_φ * R_mid := by
    have htri := norm_add_le (u - swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ v)
      (swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ • φ v)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hb.1] at htri
    have h1 : swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ * ‖φ v‖ ≤ 1 * (L_φ * ‖v‖) :=
      mul_le_mul hb.2 (hφ_lip v hv) (norm_nonneg _) zero_le_one
    nlinarith
  have hprod := swFinalC1_norm_euc2Prod u v
  linarith

/-- **7-Field Group C/E2 Closer (`swFinalC1_close_groupC_7fields_of_in_Wout`)**:
Given `W_out` from `swFinalC1_exists_poleToDonor_multiSlot_openRooms`, ANY outgoing tube family
`A_out : J_don → Cdx25B2RegularAnnulus M` with `(A_out i).F '' cdx25B_annulus ⊆ W_out i`
immediately discharges ALL **7** verbatim `Sub24_08F3` ledger fields:
**`#28` (`hOut_pw`), `#29` (`hOut_lf`), `#31` (`hOut_disj_otherD`), `#33` (`hOut_obs`),
`#34` (`hOut_zero`), `#35` (`hOut_N`), and `#41` (`hTop_core_out`)**! -/
theorem swFinalC1_close_groupC_7fields_of_in_Wout
    (g : I_pos → ℕ) (slot : ∀ x : I_pos, Fin (g x) → J_don)
    (hSlot_branch : ∀ x (j : Fin (g x)), (slot x j).2.1 = x.1)
    (N_br : I_pos → Set M) (W_out : J_don → Set M)
    (hWout_pw : Pairwise (Disjoint on W_out))
    (hWout_lf : LocallyFinite W_out)
    (hWout_N : ∀ i : J_don, W_out i ⊆ N_br (swFinalGroupF_owner Sel i))
    (hWout_obs : ∀ i : J_don, Disjoint (W_out i) (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1))
    (hWout_zero : ∀ i : J_don, Disjoint (W_out i) (swFinalZeroCores G Sel))
    (hWout_top : ∀ i : J_don, Disjoint (W_out i) (swFinalTopAll CA_ext CB_ext))
    (hWout_forD : ∀ i j : J_don, j ≠ i → Disjoint (W_out i) (swFinalE1FullDonor R j))
    (A_out : J_don → Cdx25B2RegularAnnulus M)
    (hAout_in_W : ∀ i : J_don, (A_out i).F '' cdx25B_annulus ⊆ W_out i) :
    -- `#28` (`hOut_pw`)
    Pairwise (Disjoint on fun i : J_don => (A_out i).F '' cdx25B_annulus) ∧
    -- `#29` (`hOut_lf`)
    LocallyFinite (fun i : J_don => (A_out i).F '' cdx25B_annulus) ∧
    -- `#31` (`hOut_disj_otherD`)
    (∀ i j : J_don, j ≠ i →
      Disjoint ((A_out i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) ∧
    -- `#33` (`hOut_obs`)
    (∀ x (j : Fin (g x)),
      Disjoint ((A_out (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv)) ∧
    -- `#34` (`hOut_zero`)
    (∀ (i : J_don) (y : {y : I_par // Sel.P y = ∅}),
      Disjoint ((A_out i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)) ∧
    -- `#35` (`hOut_N`)
    (∀ x (j : Fin (g x)), (A_out (slot x j)).F '' cdx25B_annulus ⊆ N_br x) ∧
    -- `#41` (`hTop_core_out`)
    (∀ i j : J_don,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((A_out j).F '' cdx25B_annulus)) := by
  have hOwner_eq (x : I_pos) (j : Fin (g x)) : swFinalGroupF_owner Sel (slot x j) = x :=
    Subtype.ext (hSlot_branch x j)
  refine ⟨fun i j hij => (hWout_pw hij).mono (hAout_in_W i) (hAout_in_W j),
    hWout_lf.subset hAout_in_W,
    fun i j hji => (hWout_forD i j hji).mono (hAout_in_W i) (fun _ h => by
      rcases h with ⟨z, hz, rfl⟩
      exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩),
    fun x j => by
      have h := (hWout_obs (slot x j)).mono_left (hAout_in_W (slot x j))
      rwa [hOwner_eq x j] at h,
    fun i y => ((hWout_zero i).mono_left (hAout_in_W i)).mono_right
      (Set.subset_iUnion (fun w : {w : I_par // Sel.P w = ∅} => Set.range (G.C w.1).disc.core) y),
    fun x j => by
      have h := (hAout_in_W (slot x j)).trans (hWout_N (slot x j))
      rwa [hOwner_eq x j] at h,
    fun i j => swFinal_topOpenCore_disj_of_topAll ((hWout_top j).mono_left (hAout_in_W j)) i⟩

end GroupC1

#print axioms swFinalC1_puncBox_sub_cornerOpenBall_and_clears
#print axioms swFinalC1_exists_poleToDonor_multiSlot_openRooms
#print axioms swFinalC1_midJ02D_zone2_sub_puncBox
#print axioms swFinalC1_midJ02D_zone1_radius_in_Ubox
#print axioms swFinalC1_close_groupC_7fields_of_in_Wout

end Poincare4DModern.Core
