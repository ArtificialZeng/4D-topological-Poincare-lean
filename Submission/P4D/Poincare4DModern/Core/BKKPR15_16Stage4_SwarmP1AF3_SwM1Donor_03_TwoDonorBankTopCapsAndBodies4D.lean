/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_03_GeneralizedMixedABDonorPlanAndTopCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwM1Donor_03`: Two-Donor Bank Top Caps, Full `openCapsAvoidAllBodies` & `hTor_clear`
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D`)

Closes `#273` item 4 cleanly atop `SwM1Donor_01` (`01A` + `01B`), `CdxAstraV3B_02C`, and `SwCaseAAlt_03`:

1. **`swM1Donor_staticObs Qv S1`**: canonical closed static obstacle combining ALL Stage-1 thickenings,
   ALL closed `.localFill` puncture balls (`s24cLocalFillUnion S1 ⊇ s2bLocalFillGropeUnion S1`), and
   ALL full outer collars (`⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap`), unconditionally cleared
   by `sep.M_A1`, `sep.M_B1`, and every reserved donor under `hClear`.
2. **`swM1Donor_exists_reservedDonor_topCaps_clear_bodies_and_otherDonors`**:
   Given `hExtra : SwM1DonorSepExtra sep` and ANY closed `Z_bodies` cleared by `M_A1`/`M_B1` cores
   (e.g. `swM1Donor_staticObs Qv S1 ∪ Z_stage2_baseAndTubes`), computes a SINGLE per-label cutoff
   `α_top : Qv.Q.S.κ → ℝ` (`0 < α_top l ≤ 1 / 200`, independent of donor choices!) such that for EVERY
   donor `T` below `α_top` and **ANY closed obstacle `Z_obs ⊆ Z_bodies ∪ sub24NarrowClosedShellUnionC Qv (1 / 512)`**
   avoided by `T.torusMap '' modelPuncturedTorus4D` (including ALL other donors `(T j).torusMap '' swarmFullThickTorus4D`,
   both same-branch and foreign-branch!), builds BOTH thinned donor top caps `CA_ext` and `CB_ext` with:
   - `CdxUltra25TopCapGood (sep := sep)` (`extra05_r1CapRadius` small, `v0AllCapBdy`-clear on `{‖u‖ < 1/2}`,
     `exactNeckAndSlab`-clear, inner & transverse `M_B1` hits, `SwarmFilledPairing`),
   - open framing disjoint from `D_thin` AND ALL of `Z_obs` (`openCapsAvoidAllBodies`!),
   - `C_ext.disc.doublePoints.Finite`!
3. **`swM1Donor_twoDonorBank_full_with_exteriorTubes_topCaps_and_hTorClear`**:
   Unconditional (`k = 0`) one-call deliverable directly from `Sub24ProtStage3Extra` delivering
   `(oc, probe, ε, S1, sep, hClear, hHalfway, hExtra, G, Sel, D, E : CdxAstraV3BDonorFamily Sel)`
   equipped with:
   - pairwise-disjoint donor banks `D` and `E` + `CdxAstraV3BAssignedExteriorTube` for both banks,
   - **`hTor_clear` against full-width `v6StepDKbB Qv`** for EVERY thinned donor in `D` and `E`,
   - **BOTH thinned donor top caps `(CA_D p, CB_D p)` and `(CA_E p, CB_E p)`** with `CdxUltra25TopCapGood`,
     `doublePoints.Finite`, and open-framing avoidance of own `D_thin`, ALL `swM1Donor_staticObs Qv S1`,
     AND **EVERY OTHER DONOR** across BOTH banks `D` and `E`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private donorFamily_assignedExteriorTube from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

section StaticObstacleAndGlobalNarrow

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical static closed obstacle: all Stage-1 thickenings, all closed `.localFill` puncture balls,
and all full outer collars. -/
def swM1Donor_staticObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) ∪
    s24cLocalFillUnion S1 ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap)

lemma swM1Donor_staticObs_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (swM1Donor_staticObs Qv S1) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hS1_cl : IsClosed (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) :=
    (s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  exact (hS1_cl.union (s24cLocalFillUnion_isClosed S1)).union hCol_cl

lemma swM1Donor_s2bLocalFillGropeUnion_sub_staticObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s2bLocalFillGropeUnion S1 ⊆ swM1Donor_staticObs Qv S1 := by
  intro y hy
  refine Or.inl (Or.inr ?_)
  rcases Set.mem_iUnion.mp hy with ⟨⟨k, j⟩, hkj⟩
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
  cases hk : S1.kind k j with
  | parallelTorus =>
    simp only [hk] at hkj; exact hkj.elim
  | localFill _ fill _ _ _ _ _ _ =>
    simp only [hk] at hkj ⊢
    have hmem : y ∈ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
      (union_subset fill.hGA_sub fill.hGB_sub) hkj
    rcases hmem with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨handleToEuc4 p, ⟨p, hp.1.le, rfl⟩, rfl⟩

lemma swM1Donor_M1_clear_staticObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sep.M_A1 l).disc.core) (swM1Donor_staticObs Qv S1) ∧
    Disjoint (Set.range (sep.M_B1 l).disc.core) (swM1Donor_staticObs Qv S1) := by
  have hS1_disj (k : Qv.Q.S.κ) :
      Disjoint (S1.T k).stage.toThickened.thickening
        (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase l k).union_left
      (disjoint_iUnion_left.mpr fun j =>
        (sep.hM1_clear_stage1Tor l k j).mono_right fun _ h => h.imp_right Or.inr)
  have hLoc_disj : Disjoint (s24cLocalFillUnion S1)
      (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) := by
    refine disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun j => ?_
    cases hk : S1.kind k j with
    | parallelTorus => exact empty_disjoint _
    | localFill =>
      have hnot : ¬ S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      exact (sep.hM1_clear_localFill_closed l k j hnot).mono_right fun _ h => h.imp_right Or.inr
  refine ⟨((disjoint_iUnion_left.mpr fun k => (hS1_disj k).mono_right subset_union_left).symm.union_right
      (hLoc_disj.mono_right subset_union_left).symm).union_right
      (disjoint_iUnion_right.mpr fun m => sep.hMA1_outerCollar l m),
    ((disjoint_iUnion_left.mpr fun k => (hS1_disj k).mono_right subset_union_right).symm.union_right
      (hLoc_disj.mono_right subset_union_right).symm).union_right
      (disjoint_iUnion_right.mpr fun m => sep.validMB1.hOuterCollarCore l m)⟩

lemma swM1Donor_donor_disj_staticObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
    (hS1 : ∀ k : Qv.Q.S.κ, Disjoint (T.torusMap '' modelPuncturedTorus4D)
      (S1.T k).stage.toThickened.thickening) :
    Disjoint (T.torusMap '' modelPuncturedTorus4D) (swM1Donor_staticObs Qv S1) := by
  have hSub_ang : T.torusMap '' modelPuncturedTorus4D ⊆ cdxUltra25B_angularReserveUnion Qv := by
    rintro _ ⟨z, hz, rfl⟩; rw [T.torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨l, _, cdxUltra25B_parTorus_punctured_sub_angularReserveShell sgn hα0 hα200 hρ0 hρ8 ⟨z, hz, rfl⟩, rfl⟩
  have hLoc : Disjoint (T.torusMap '' modelPuncturedTorus4D) (s24cLocalFillUnion S1) := by
    refine disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun j => ?_
    have hEx := hClear.1.1.2.2.2.1 k j
    cases hk : S1.kind k j with
    | parallelTorus => exact disjoint_empty _
    | localFill =>
      rw [hk] at hEx
      exact (hEx.1.mono_right (hSub_ang.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
  have hCol : Disjoint (T.torusMap '' modelPuncturedTorus4D)
      (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) := by
    obtain ⟨_, _, hAng_col⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull
    exact disjoint_iUnion_right.mpr fun m => (hAng_col m).symm.mono_left hSub_ang
  exact ((disjoint_iUnion_right.mpr hS1).union_right hLoc).union_right hCol

/-- **Both-Sides Thinned Donor Top Caps Clearing ANY `Z_bodies` AND ALL Other Donors (`openCapsAvoidAllBodies`!)**:
Computes a SINGLE per-label cutoff `α_top : Qv.Q.S.κ → ℝ` (`0 < α_top l ≤ 1 / 200`, depending ONLY on
`Z_bodies`, NOT on donor offsets!) such that for EVERY donor `T` below `α_top` and ANY closed obstacle
`Z_obs ⊆ Z_bodies ∪ sub24NarrowClosedShellUnionC Qv (1 / 512)` avoided by `T.torusMap '' modelPuncturedTorus4D`
(including ALL other donors `(T j).torusMap '' swarmFullThickTorus4D` for `j ≠ i`!), builds BOTH thinned
donor top caps `CA_ext` and `CB_ext` satisfying `CdxUltra25TopCapGood`, open framing disjoint from
`D_thin` and `Z_obs`, and `doublePoints.Finite`! -/
theorem swM1Donor_exists_reservedDonor_topCaps_clear_bodies_and_otherDonors
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hExtra : SwM1DonorSepExtra sep)
    {Z_bodies : Set M} (hZb_cl : IsClosed Z_bodies)
    (hM1_clear_Zb : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_bodies ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_bodies) :
    ∃ α_top : Qv.Q.S.κ → ℝ, (∀ l, 0 < α_top l ∧ α_top l ≤ 1 / 200) ∧
      ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
        (_hα0 : 0 < α) (_hα_lt : α < α_top l) (hρ0 : 0 < ρ) (_hρ8 : ρ ≤ α / 8)
        {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32)
        {Z_obs : Set M} (_hZobs_cl : IsClosed Z_obs)
        (_hZobs_sub : Z_obs ⊆ Z_bodies ∪ sub24NarrowClosedShellUnionC Qv (1 / 512))
        (_hT_disj_Zobs : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_obs)
        {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1),
        let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
        ∀ side : Bool,
          ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side),
            CdxUltra25TopCapGood (sep := sep) C_ext ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
            Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_obs ∧
            C_ext.disc.doublePoints.Finite := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2} :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hSglob_cl : IsClosed (sub24NarrowClosedShellUnionC Qv (1 / 512)) :=
    sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  -- Global `1/512` shell offset clearance on `{‖u‖ ≤ 1/2}` for both `M_A1 l` and `M_B1 l`:
  have hGlob_half (l : Qv.Q.S.κ) :
      Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
        (sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 / 2})
        (sub24NarrowClosedShellUnionC Qv (1 / 512)) := by
    constructor
    · rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hsh
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global l).1 ⟨u, hlt, rfl⟩ hsh
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.core u :=
          sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        rw [hEq] at hsh
        rcases Set.mem_iUnion.mp hsh with ⟨m, z, hz, hzEq⟩
        exact disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (l, false) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩
          (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hzEq⟩)
    · rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hsh
      by_cases hlt : ‖(u : Euc2)‖ < 1 / 2
      · exact disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global l).2 ⟨u, hlt, rfl⟩ hsh
      · have hge : 1 / 2 ≤ ‖(u : Euc2)‖ := not_lt.mp hlt
        have hEq : (sep.M_B1 l).disc.core u = (outCaps.toF3S2.clean.capB l).disc.core u :=
          (sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).trans
            (outCaps.toF3S2.clean.capB_outer_eq l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hge).symm
        rw [hEq] at hsh
        rcases Set.mem_iUnion.mp hsh with ⟨m, z, hz, hzEq⟩
        exact disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (l, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num)), rfl⟩
          (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hzEq⟩)
  choose δA_g hδAg0 hδAg using fun l =>
    sub25BInj_compact_offset_clear_closed (sep.M_A1 l) hHalf_cpt hSglob_cl (hGlob_half l).1
  choose δB_g hδBg0 hδBg using fun l =>
    sub25BInj_compact_offset_clear_closed (sep.M_B1 l) hHalf_cpt hSglob_cl (hGlob_half l).2
  obtain ⟨ε_tr, hεtr, hTransfer⟩ :=
    extra05E_parSubCap_simultaneous_transfer sep.M_A1 sep.M_B1 P.orient P.continuous_r P.proper_r
      (v0Stage4Obs_isClosed Qv hLift) (extra05_r1CapRadius η_fill)
      (s2b_sep_MA1_lf sep) (s2b_sep_MB1_lf sep) sep.hM1_hit_inner sep.hM1_hit_transv
      (fun l k isB => ⟨(sep.hM1_pair l k isB).choose⟩)
  choose δ_M1 hδM10 _ hδM1_half hδM1_Bns hδM1_Z using
    swM1Donor_M1_half_offset_thresholds_narrowC (sep := sep) hFull
      (fun l => hExtra.hM1_inner_clear_narrow512 l) hZb_cl hM1_clear_Zb
  choose ε_dpA hεdpA0 _ hdpA using fun l => swM1Donor_parSubCap_dp_inner_and_fin P.orient (sep.M_A1 l)
    (hExtra.hMA1_dp_inner l) (hExtra.hMA1_self_transv l) (sep.hMA1_finDP l)
  choose ε_dpB hεdpB0 _ hdpB using fun l => swM1Donor_parSubCap_dp_inner_and_fin P.orient (sep.M_B1 l)
    (fun u v hne => sep.hM1_hit_inner l l true u v (by simp [hne]))
    (fun u v hne => sep.hM1_hit_transv l l true u v (by simp [hne]))
    ((sep.hM1_pair l l true).choose.finite.subset fun p hp => ⟨by simp [hp.1], hp.2⟩)
  let α_top (l : Qv.Q.S.κ) : ℝ :=
    min (min (1 / 200) (min (δA_g l / 16) (δB_g l / 16)))
      (min (min (ε_tr l / 16) (δ_M1 l / 16))
        (min (outCaps.toF3S2.deltaInjA l / 16) (min (ε_dpA l / 16) (ε_dpB l / 16))))
  have hα_top_bounds (l : Qv.Q.S.κ) : 0 < α_top l ∧ α_top l ≤ 1 / 200 :=
    ⟨lt_min (lt_min (by norm_num) (lt_min (by linarith [hδAg0 l]) (by linarith [hδBg0 l])))
      (lt_min (lt_min (by linarith [(hεtr l).1]) (by linarith [hδM10 l]))
        (lt_min (by linarith [outCaps.toF3S2.deltaInjA_pos l]) (lt_min (by linarith [hεdpA0 l]) (by linarith [hεdpB0 l])))),
     (min_le_left _ _).trans (min_le_left _ _)⟩
  refine ⟨α_top, hα_top_bounds,
    fun l sgn α ρ hα0 hα_lt hρ0 hρ8 hα16 hρ32 T Z_obs hZobs_cl hZobs_sub hT_disj_Zobs d hd0 hd1 side => ?_⟩
  have hα200 : α ≤ 1 / 200 := hα_lt.le.trans (hα_top_bounds l).2
  have hA8 : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half hα16
  have hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα16
  have h9α_Ag : 8 * α + ρ < δA_g l := by
    have h1 : α_top l ≤ δA_g l / 16 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h9α_Bg : 8 * α + ρ < δB_g l := by
    have h1 : α_top l ≤ δB_g l / 16 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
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
        hZobs_cl hT_disj_Zobs (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hS
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_A1 l) sgn hA8 hρ0 hρ32 p
          rw [hF] at hS
          rcases hZobs_sub hS with hZb | hSh
          · exact (hδM1_Z l u' w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_M1))).1 hZb
          · by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
            · exact hδAg l u' (show ‖(u' : Euc2)‖ ≤ 1 / 2 by rw [hn]; exact h1) w' (hwn.trans_lt (by rw [abs_of_pos (by linarith)]; exact h9α_Ag)) hSh
            · push Not at h1
              rw [sep.hMA1_collar l (u', w') (hn ▸ h1.le)] at hSh
              rcases Set.mem_iUnion.mp hSh with ⟨m, z, hz, hzEq⟩
              exact disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (l, false) m)
                ⟨(u', w'), mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open), rfl⟩
                (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hzEq⟩))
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
        hZobs_cl hT_disj_Zobs (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hS
          obtain ⟨u', w', _, _, hn, hwn, hF⟩ := swM1Donor_parSubCap_framing_mem (sep.M_B1 l) sgn hB8 hρ0 hρ32 p
          rw [hF] at hS
          rcases hZobs_sub hS with hZb | hSh
          · exact (hδM1_Z l u' w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_M1))).2 hZb
          · by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
            · exact hδBg l u' (show ‖(u' : Euc2)‖ ≤ 1 / 2 by rw [hn]; exact h1) w' (hwn.trans_lt (by rw [abs_neg, abs_of_pos (by linarith)]; exact h9α_Bg)) hSh
            · push Not at h1
              rw [sep.validMB1.hCollar l (u', w') (hn ▸ h1.le),
                ← outCaps.toF3S2.clean.capB_outer_eq l (u', w') (hn ▸ h1.le)] at hSh
              rcases Set.mem_iUnion.mp hSh with ⟨m, z, hz, hzEq⟩
              exact disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (l, true) m)
                ⟨(u', w'), mem_ball_zero_iff.mpr (hn.symm ▸ mem_ball_zero_iff.mp hp_open), rfl⟩
                (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hzEq⟩))
    exact ⟨C_ext, ⟨hSm, hBdy, hNS, hIn, hTr, hPair⟩, hDthin, hZ, hFin⟩

/-- **UNCONDITIONAL (`k = 0`) Two-Donor Bank + Exterior Tubes + `hTor_clear` + Both-Sides Top Caps Clearing ALL Bodies & Other Donors**:
Directly from `Sub24ProtStage3Extra` (`SwM1Donor_01A` + `CdxAstraV3B_02/02C` + `SwCaseAAlt_03`),
delivers `(oc, probe, ε, S1, sep, hClear, hHalfway, hExtra, G, Sel, D, E)` where EVERY donor in BOTH
banks `D` and `E` has:
1. assigned exterior tube (`CdxAstraV3BAssignedExteriorTube`),
2. full-width `v6StepDKbB Qv` clearance (`hTor_clear`),
3. BOTH thinned donor top caps (`CA_ext, CB_ext`) with `CdxUltra25TopCapGood` (`extra05_r1CapRadius` small),
   `doublePoints.Finite`, and open framing disjoint from own `D_thin`, ALL `swM1Donor_staticObs Qv S1`
   (Stage-1 + local-fill + outer collars), AND **EVERY OTHER DONOR across BOTH banks `D` and `E`**! -/
theorem swM1Donor_twoDonorBank_full_with_exteriorTubes_topCaps_and_hTorClear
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
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (D E : CdxAstraV3BDonorFamily Sel),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
          cdxUltra25B_angularReserveUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
        ((E.torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube D p) ∧
      (∀ p, CdxAstraV3BAssignedExteriorTube E p) ∧
      (∀ p, Disjoint (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (v6StepDKbB Qv)) ∧
      (∀ p, Disjoint (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (v6StepDKbB Qv)) ∧
      (∀ (p : S2BPuncIdx Sel) (side : Bool),
        let D_thin := ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
        let Z_other : Set M :=
          (⋃ q : {q : S2BPuncIdx Sel // q ≠ p},
            (D.torus q.1).torusMap '' swarmFullThickTorus4D) ∪
          (⋃ q : S2BPuncIdx Sel,
            (E.torus q).torusMap '' swarmFullThickTorus4D)
        ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary (D.torus p) (d := 1 / 2) (by norm_num) (by norm_num) side),
          CdxUltra25TopCapGood (sep := sep) C_ext ∧
          Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) D_thin ∧
          Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2})
            (swM1Donor_staticObs Qv S1 ∪ Z_other) ∧
          C_ext.disc.doublePoints.Finite) ∧
      (∀ (p : S2BPuncIdx Sel) (side : Bool),
        let E_thin := ((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
        let Z_other : Set M :=
          (⋃ q : S2BPuncIdx Sel,
            (D.torus q).torusMap '' swarmFullThickTorus4D) ∪
          (⋃ q : {q : S2BPuncIdx Sel // q ≠ p},
            (E.torus q.1).torusMap '' swarmFullThickTorus4D)
        ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary (E.torus p) (d := 1 / 2) (by norm_num) (by norm_num) side),
          CdxUltra25TopCapGood (sep := sep) C_ext ∧
          Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) E_thin ∧
          Disjoint (C_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2})
            (swM1Donor_staticObs Qv S1 ∪ Z_other) ∧
          C_ext.disc.doublePoints.Finite) := by
  classical
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, hClear, hHalfway, hExtra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η_fill Qv hLift hEx
  obtain ⟨α_top, hα_top, hBuild⟩ :=
    swM1Donor_exists_reservedDonor_topCaps_clear_bodies_and_otherDonors (sep := sep)
      hEx.toFull hExtra (swM1Donor_staticObs_isClosed Qv S1) (swM1Donor_M1_clear_staticObs sep)
  obtain ⟨G, ⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hEx.toFull oc S1 sep
  obtain ⟨D, E, hD_cut, hE_cut, hDE⟩ :=
    cdxAstraV3B_two_donor_families Sel hEx.toFull hClear (fun l => α_top l / 2) (fun l => half_pos (hα_top l).1)
  have hw (k : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hTor_cl (R : CdxAstraV3BDonorFamily Sel) (q : S2BPuncIdx Sel) :
      IsClosed ((R.torus q).torusMap '' swarmFullThickTorus4D) :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      ((R.torus q).htor_cd.continuousOn.mono (R.torus q).htor_dom_full)).isClosed
  have hTor_sub512 (R : CdxAstraV3BDonorFamily Sel) (q : S2BPuncIdx Sel) :
      (R.torus q).torusMap '' swarmFullThickTorus4D ⊆ sub24NarrowClosedShellUnionC Qv (1 / 512) := by
    rintro _ ⟨z, hz, rfl⟩; rw [(R.torus q).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨cdxAstra25_partnerBase Sel q, _,
      sub24_parTorus_subset_narrowClosedShellC (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512)
        false (R.num.offset_pos q) (R.num.offset_le q) (R.num.width_pos q) (R.num.width_le q) ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨oc, probe, ε, hε, hεA, S1, sep, G, Sel, D, E, hClear, hHalfway, hExtra, hDE,
    donorFamily_assignedExteriorTube hHalfway hw D,
    donorFamily_assignedExteriorTube hHalfway hw E,
    fun p => (D.properties.2.2.2.2.1 p).mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy,
    fun p => (E.properties.2.2.2.2.1 p).mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy,
    fun p side => ?_, fun p side => ?_⟩
  · -- Bank `D`:
    intro _ Z_other
    have hZother_cl : IsClosed Z_other :=
      ((D.properties.2.1.comp_injective Subtype.val_injective).isClosed_iUnion fun q => hTor_cl D q.1).union
        (E.properties.2.1.isClosed_iUnion fun q => hTor_cl E q)
    have hZobs_cl : IsClosed (swM1Donor_staticObs Qv S1 ∪ Z_other) :=
      (swM1Donor_staticObs_isClosed Qv S1).union hZother_cl
    have hZobs_sub : swM1Donor_staticObs Qv S1 ∪ Z_other ⊆
        swM1Donor_staticObs Qv S1 ∪ sub24NarrowClosedShellUnionC Qv (1 / 512) :=
      union_subset_union_right _ (union_subset (iUnion_subset fun q => hTor_sub512 D q.1)
        (iUnion_subset fun q => hTor_sub512 E q))
    have hlt : D.num.offset p < α_top (cdxAstra25_partnerBase Sel p) := by
      have h1 := hD_cut p; have h2 := (hα_top (cdxAstra25_partnerBase Sel p)).1; linarith
    have hT_stat : Disjoint ((D.torus p).torusMap '' modelPuncturedTorus4D) (swM1Donor_staticObs Qv S1) :=
      swM1Donor_donor_disj_staticObs hEx.toFull hClear (D.num.offset_pos p) (D.num.offset_le p)
        (D.num.width_pos p) (D.num.width_le p) (D.torus p) (D.properties.2.2.1 p)
    have hT_other : Disjoint ((D.torus p).torusMap '' modelPuncturedTorus4D) Z_other :=
      (disjoint_iUnion_right.mpr fun ⟨q, hq⟩ =>
        (D.properties.1 hq.symm).mono_left
          (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)).union_right
        (disjoint_iUnion_right.mpr fun q =>
          (hDE p q).mono_left (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
    exact hBuild (cdxAstra25_partnerBase Sel p) false (D.num.offset_pos p) hlt
      (D.num.width_pos p) (D.num.width_le p) (D.torus p) hZobs_cl hZobs_sub
      (hT_stat.union_right hT_other) (d := 1 / 2) (by norm_num) (by norm_num) side
  · -- Bank `E`:
    intro _ Z_other
    have hZother_cl : IsClosed Z_other :=
      (D.properties.2.1.isClosed_iUnion fun q => hTor_cl D q).union
        ((E.properties.2.1.comp_injective Subtype.val_injective).isClosed_iUnion fun q => hTor_cl E q.1)
    have hZobs_cl : IsClosed (swM1Donor_staticObs Qv S1 ∪ Z_other) :=
      (swM1Donor_staticObs_isClosed Qv S1).union hZother_cl
    have hZobs_sub : swM1Donor_staticObs Qv S1 ∪ Z_other ⊆
        swM1Donor_staticObs Qv S1 ∪ sub24NarrowClosedShellUnionC Qv (1 / 512) :=
      union_subset_union_right _ (union_subset (iUnion_subset fun q => hTor_sub512 D q)
        (iUnion_subset fun q => hTor_sub512 E q.1))
    have hlt : E.num.offset p < α_top (cdxAstra25_partnerBase Sel p) := by
      have h1 := hE_cut p; have h2 := (hα_top (cdxAstra25_partnerBase Sel p)).1; linarith
    have hT_stat : Disjoint ((E.torus p).torusMap '' modelPuncturedTorus4D) (swM1Donor_staticObs Qv S1) :=
      swM1Donor_donor_disj_staticObs hEx.toFull hClear (E.num.offset_pos p) (E.num.offset_le p)
        (E.num.width_pos p) (E.num.width_le p) (E.torus p) (E.properties.2.2.1 p)
    have hT_other : Disjoint ((E.torus p).torusMap '' modelPuncturedTorus4D) Z_other :=
      (disjoint_iUnion_right.mpr fun q =>
        (hDE q p).symm.mono_left (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)).union_right
        (disjoint_iUnion_right.mpr fun ⟨q, hq⟩ =>
          (E.properties.1 hq.symm).mono_left
            (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
    exact hBuild (cdxAstra25_partnerBase Sel p) false (E.num.offset_pos p) hlt
      (E.num.width_pos p) (E.num.width_le p) (E.torus p) hZobs_cl hZobs_sub
      (hT_stat.union_right hT_other) (d := 1 / 2) (by norm_num) (by norm_num) side

end StaticObstacleAndGlobalNarrow

#print axioms swM1Donor_staticObs_isClosed
#print axioms swM1Donor_s2bLocalFillGropeUnion_sub_staticObs
#print axioms swM1Donor_M1_clear_staticObs
#print axioms swM1Donor_donor_disj_staticObs
#print axioms swM1Donor_exists_reservedDonor_topCaps_clear_bodies_and_otherDonors
#print axioms swM1Donor_twoDonorBank_full_with_exteriorTubes_topCaps_and_hTorClear

end Poincare4DModern.Core
