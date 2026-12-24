/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02B_ArbitraryReflHandleSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01B_RhoCapAndExtAngularSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_07_EmptyBandRealWallDocks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PoleCollarThreshold4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z3_ProtectedDonorDiskExpansion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Extended-Reserve Donor Collars & Arbitrary-Thin-Scale Splice (`SwRSplice_03A`)
Compact (`≤20 KB`) Link-B collar & threshold primitives built strictly on compiled `.olean`s:
1. `swRSplice03_halfChordBox_avoids_obstacle_and_walls`: full half-normal `chordBox`
   (`‖q‖ ≤ 1/4, ‖v‖ ≤ 1` for any `0 < d ≤ 1/2`) avoids `stage3WhitneyObstacle ∪ v0AllCapBdy Qv`.
2. `swRSplice03_extReserve_donorCollar_allClear`: upgrades `SwP1MidJ_01B` (`r_res l ∈ (0, 1/4)`) +
   `Sub24Prot_04B0` collar to full Stage-1 (`∀ k, Disjoint ... (S1.T k)`), `stage3WhitneyObstacle`,
   `v0AllCapBdy Qv`, and `v6StepDKbB Qv` clearance (plus `∀ u, R_thr u < r_res l`).
3. `swRSplice03_anyThinScale_chordCollar_and_splice_bw`: arbitrary thin normal scale `0 < d_don ≤ 1/2`
   receiving collar + `SwRSplice_02B` arbitrary `(b_q, b_w)` handle splice (for `SwP1LinkB_02`
   `d_don → 0` zero-core avoidance!).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma swRSplice03_scale_torusChordMap {d : ℝ} {z : Euc4}
    (hq : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusNormalScale d (torusChordMap z) =
      torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2)) := by
  have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0).trans hq).trans (by norm_num)
  have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1).trans hq).trans (by norm_num)
  unfold torusChordMap
  rw [torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hv,
    euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swRSplice03_scale_mem_full {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {x : Euc4} (hx : x ∈ swarmFullThickTorus4D) :
    torusNormalScale d x ∈ swarmFullThickTorus4D := by
  rcases hx with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  exact ⟨θ, φ, d • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg hd0]; nlinarith [norm_nonneg v], rfl⟩

/-- **Theorem 1**: Full half-normal `chordBox` (`‖q‖ ≤ 1/4, ‖v‖ ≤ 1` under
`T.torusMap ∘ torusNormalScale d ∘ torusChordMap`, `0 < d ≤ 1/2`) avoids
`stage3WhitneyObstacle ∪ v0AllCapBdy Qv` (hence full-width `v6StepDKbB Qv`)! -/
theorem swRSplice03_halfChordBox_avoids_obstacle_and_walls
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    {l : Qv.Q.S.κ} {α w : ℝ} (hα0 : 0 < α) (hα200 : α ≤ 1 / 200)
    (hw0 : 0 < w) (hw_le : w ≤ α / 8)
    {hα16 : |α| ≤ 1 / 16} {hw32 : w ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα16 hw0 hw32)
    {d : ℝ} (hd0 : 0 < d) (hd2 : d ≤ 1 / 2) :
    let H := T.torusMap ∘ torusNormalScale d ∘ torusChordMap
    Disjoint (H '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) := by
  intro H
  have hSubFull : H '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
      T.torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩
    refine ⟨torusNormalScale d (torusChordMap z), swRSplice03_scale_mem_full hd0.le (by linarith) ?_, rfl⟩
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv
  refine (T.disjoint_obstacle.mono_left hSubFull).union_right (Set.disjoint_left.mpr ?_)
  rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩ hwall
  change T.torusMap (torusNormalScale d (torusChordMap z)) ∈ v0AllCapBdy Qv at hwall
  rw [swRSplice03_scale_torusChordMap (hq.trans (by norm_num)) hv] at hwall
  let q := (euc4ToEuc2Prod z).1; let v := d • (euc4ToEuc2Prod z).2
  have hv_le : ‖v‖ ≤ 1 / 2 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg hd0.le]; nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
  have coord (y : Euc 2) (i : Fin 2) : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  let θ (i : Fin 2) : BoundaryS1 := ⟨chordS1 (q i), mem_sphere_zero_iff_norm.mpr
    (norm_chordS1 ((coord q i).trans (hq.trans (by norm_num))))⟩
  have hv' (i : Fin 2) : |v i| < 5 / 4 := (coord v i).trans_lt (hv_le.trans_lt (by norm_num))
  have hv0 := abs_le.mp ((coord v 0).trans hv_le)
  have hneg := r2bVWall_lt_neg_705 (v 1)
  change T.torusMap (torusThickMap (θ 0).1 (θ 1).1 v) ∈ v0AllCapBdy Qv at hwall
  rw [T.torusMap_eq] at hwall
  rcases (s24c_v0AllCapBdy_eq_union Qv).le hwall with h | h
  · obtain ⟨_, _, _, he⟩ := (s24c_parTorus_mem_s24cKbA_iff Qv hLift hCorner l false
      hα0 hα200 hw0 hw_le (θ 0) (θ 1) (hv' 0) (hv' 1)).mp h
    linarith
  · obtain ⟨_, _, _, he⟩ := (s24c_parTorus_mem_v6KbB_iff Qv hLift hCorner l false
      hα0 hα200 hw0 hw_le (θ 0) (θ 1) (hv' 0) (hv' 1)).mp h
    linarith

/-- **Theorem 2 (`swRSplice03_extReserve_donorCollar_allClear`)**:
Upgrades `SwP1MidJ_01B`'s arbitrary `r_res l ∈ (0, 1/4)` reserve + `Sub24Prot_04B0` collar to full
Stage-1 (`∀ k, Disjoint ... (S1.T k)`), `stage3WhitneyObstacle`, `v0AllCapBdy Qv`, and `v6StepDKbB Qv`
clearance for all `(b_q, b_w : Bool)` and `d ∈ (0, 1]`, plus `∀ u, R_thr u < r_res l` for
`CdxAstra25_PoleCollarThreshold4D`! -/
theorem swRSplice03_extReserve_donorCollar_allClear
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_core Z_res : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ Z_res) S1)
    {r_res : Qv.Q.S.κ → ℝ} (hr_pos : ∀ l, 0 < r_res l) (hr_lt : ∀ l, r_res l < 1 / 4)
    (hZcont : ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα200 : α ≤ 1 / 200)
      (hw0 : 0 < w) (_hw_le : w ≤ α / 8) (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
      (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
      {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_res) :
    ∃ cut_S1 : Qv.Q.S.κ → ℝ, (∀ l, 0 < cut_S1 l ∧ cut_S1 l ≤ 1 / 200) ∧
      ∀ (l : Qv.Q.S.κ) {α w : ℝ}, 0 < α → α ≤ cut_S1 l →
        ∀ (hw0 : 0 < w), w ≤ α / 8 → ∀ {hα16 : |α| ≤ 1 / 16} {hw32 : w ≤ 1 / 32}
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α w hα16 hw0 hw32),
        let F := T.torusMap ∘ torusNormalScale (1 / 2)
        let H := F ∘ torusChordMap
        (∀ {c : ℝ}, r_res l ≤ c → c < 1 / 4 →
          (∀ k : Qv.Q.S.κ, Disjoint (H '' cdxAstra25_closedChordCollar c 1)
            (S1.T k).stage.toThickened.thickening) ∧
          Disjoint (H '' cdxAstra25_closedChordCollar c 1)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) ∧
          ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ b_q b_w : Bool,
            ∃ A_col : Cdx25B2RegularAnnulus M,
              (∀ q : attachingRegion, A_col.F (handleToEuc4 q.1) =
                H (euc2ProdToEuc4 (c • tgReflX2D b_q q.1.1.1, d • tgReflX2D b_w q.1.2.1))) ∧
              (∀ q : attachingRegion, A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                H (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, tgReflX2D b_w q.1.2.1))) ∧
              A_col.F '' cdx25B_annulus ⊆ H '' cdxAstra25_closedChordCollar c 1 ∧
              A_col.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D ∧
              Disjoint (A_col.F '' cdx25B_openAnnulus) (F '' modelPuncturedTorus4D) ∧
              (∀ k, Disjoint (A_col.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
              Disjoint (A_col.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) ∧
              Disjoint (A_col.F '' cdx25B_annulus) (v6StepDKbB Qv)) ∧
        (∀ R_thr : unitInterval → ℝ,
          (∀ (u : unitInterval) b,
            Disjoint (H '' cdxAstra25_closedChordCollar b u) (S1.B.swarmRetainedBase S1.ρ l) ↔
              R_thr u < b) →
          ∀ u : unitInterval, R_thr u < r_res l) := by
  classical
  choose α_min hαmin0 hαmin200 hαmin_le using fun l => sub24Seal07_exists_corner_minStage1Alpha hClear l
  refine ⟨fun l => α_min l / 4, fun l => ⟨by linarith [hαmin0 l], by linarith [hαmin200 l]⟩, ?_⟩
  intro l α w hα0 hα_cut hw0 hw_le hα16 hw32 T F H
  have hα200 : α ≤ 1 / 200 := hα_cut.trans (by linarith [hαmin200 l])
  have hCol_clear : ∀ {c : ℝ}, r_res l ≤ c → c < 1 / 4 →
      (∀ k : Qv.Q.S.κ, Disjoint (H '' cdxAstra25_closedChordCollar c 1)
        (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (H '' cdxAstra25_closedChordCollar c 1)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv) := fun {c} hrc hc4 => by
    have hSubZ : H '' cdxAstra25_closedChordCollar c 1 ⊆ Z_res := by
      rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
      change T.torusMap (torusNormalScale (1 / 2) (torusChordMap z)) ∈ Z_res
      rw [swRSplice03_scale_torusChordMap (hz2.trans (by norm_num)) hz3]
      refine hZcont l false hα0 hα200 hw0 hw_le hα16 hw32 T ?_ ?_ ?_
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hSubFull : H '' cdxAstra25_closedChordCollar c 1 ⊆ T.torusMap '' swarmFullThickTorus4D := by
      rintro _ ⟨z, ⟨_, hz2, hz3⟩, rfl⟩
      refine ⟨torusNormalScale (1 / 2) (torusChordMap z), swRSplice03_scale_mem_full (by norm_num) (by norm_num) ?_, rfl⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hz2.trans (by norm_num)) hz3
    refine ⟨fun k => ?_, ?_⟩
    · rw [S1.stage1_thickening_eq]
      refine ((hClear.1.1.2.2.2.2.1 k).mono_right (hSubZ.trans subset_union_right)).symm.union_right
        (disjoint_iUnion_right.mpr fun j => ?_)
      have hk := hClear.1.1.2.2.2.1 k j
      have hkKind := hClear.1.1.2.2.1 k j
      cases hkind : S1.kind k j with
      | localFill V fill ht hlr hlot hloc hfor hsm =>
        rw [hkind] at hk
        exact (hk.2.mono_right (hSubZ.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
      | parallelTorus m s a v hab hv hv' hA hB =>
        rw [hkind] at hk hkKind
        obtain ⟨N, _, hSubN, hN⟩ := hk
        have hN' := (hN.mono_right (hSubZ.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
        have hPar : Disjoint (T.torusMap '' swarmFullThickTorus4D)
            ((SwarmV5.swarmLiftParTorus Qv hLift m s hab hv hv').torusMap '' swarmFullThickTorus4D) := by
          have heq : T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l false hα16 hw0 hw32).torusMap :=
            funext T.torusMap_eq
          rw [heq]
          by_cases hlm : l = m
          · subst hlm
            have hiss : S1.isParTorus k j := by unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus; rw [hkind]; trivial
            obtain ⟨hlab, _, hαeq, _⟩ := S1.parTorus_eq_of_kind k j hkind hiss
            have hmin : α_min l ≤ a := by rw [← hαeq]; exact hαmin_le l k j hiss hlab
            exact SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift l false s
              hα0 hα200 hw0 hw_le hkKind.1 hkKind.2.1 hv hkKind.2.2.1 (by linarith [hαmin0 l, hkKind.2.2.1])
          · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift hlm false s hα16 hw0 hw32 hab hv hv'
        exact (hN'.union_right (hPar.mono_left hSubFull)).mono_right hSubN
    · exact (swRSplice03_halfChordBox_avoids_obstacle_and_walls hLift hCorner hα0 hα200 hw0 hw_le T
        (by norm_num) le_rfl).mono_left
        (image_mono (show cdxAstra25_closedChordCollar c 1 ⊆
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} from
          fun _ hz => ⟨hz.2.1, hz.2.2⟩))
  refine ⟨fun {c} hrc hc4 => ?_, fun R_thr hR u => ?_⟩
  · obtain ⟨hSt, hWall⟩ := hCol_clear hrc hc4
    refine ⟨hSt, hWall, fun {d} hd0 hd1 b_q b_w => ?_⟩
    obtain ⟨A_col, hIn, hOut, hSubC, hSubF, hOpen⟩ :=
      sub24Prot_04B0_donor_collar_expand T ((hr_pos l).trans_le hrc) hc4 hd0 hd1 b_q b_w
    exact ⟨A_col, hIn, hOut, hSubC, hSubF, hOpen,
      fun k => (hSt k).mono_left hSubC, hWall.mono_left hSubC,
      (hWall.mono_left hSubC).mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans subset_union_right)⟩
  · refine (hR u (r_res l)).mp ?_
    have hZret : Disjoint (H '' cdxAstra25_closedChordCollar (r_res l) 1) (S1.B.swarmRetainedBase S1.ρ l) :=
      ((hCol_clear le_rfl (hr_lt l)).1 l).mono_right (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
    exact hZret.mono_left
      (image_mono (show cdxAstra25_closedChordCollar (r_res l) u ⊆ cdxAstra25_closedChordCollar (r_res l) 1 from
        fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans u.2.2⟩))

/-- **Theorem 3 (`swRSplice03_anyThinScale_chordCollar_and_splice_bw`)**:
Arbitrary thin normal scale `0 < d_don ≤ 1/2` receiving collar + `SwRSplice_02B` arbitrary
`(b_q, b_w : Bool)` handle splice (unlocking `d_don → 0` zero-core avoidance!). -/
theorem swRSplice03_anyThinScale_chordCollar_and_splice_bw
    {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ}
    {ha : |α| ≤ 1 / 16} {hw : 0 < w} {hw' : w ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    {d_don r_1 d_in : ℝ} (hd_don0 : 0 < d_don) (hd_don1 : d_don ≤ 1 / 2)
    (hr1 : 0 < r_1) (hr1_lt : r_1 < 1 / 4) (hd0 : 0 < d_in) (hd1 : d_in ≤ 1)
    (b_q b_w : Bool) {V_seam : Set M} (hV_open : IsOpen V_seam)
    (hV_rim : ∀ q : attachingRegion,
      ((T.torusMap ∘ torusNormalScale d_don) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam) :
    let F_don := T.torusMap ∘ torusNormalScale d_don
    let H := F_don ∘ torusChordMap
    ∃ (torMap : Euc4 → M) (torDom : Set Euc4),
      IsOpen torDom ∧ modelPuncturedTorus4D ⊆ torDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torMap torDom ∧
      (∀ z ∈ torDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap z) ∘ torMap) z)) ∧
      Set.InjOn torMap modelPuncturedTorus4D ∧
      (∀ p : attachingRegion,
        H (euc2ProdToEuc4 (r_1 • tgReflX2D b_q p.1.1.1, d_in • tgReflX2D b_w p.1.2.1)) =
          torMap (torusThickMap
            (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
            (SwarmV5.swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)) ∧
      (∀ p : attachingRegion, torMap (torusBasisAMap p) = F_don (torusBasisAMap (swRSpliceReflAttach b_w p))) ∧
      (∀ p : attachingRegion, torMap (torusBasisBMap p) = F_don (torusBasisBMap (swRSpliceReflAttach b_w p))) ∧
      torMap '' modelPuncturedTorus4D ⊆
        H '' cdxAstra25_closedChordCollar r_1 1 ∪ V_seam ∪ F_don '' modelPuncturedTorus4D := by
  intro F_don H
  obtain ⟨A_euc, hIn, hOut, hRange⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc hr1 hr1_lt hd0 zero_lt_one b_q b_w
  let U₀ := torusThickOpenDom ∩ torusNormalScale d_don ⁻¹' T.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open
    T.htor_cd T.htor_bij (contDiffOn_torusNormalScale d_don)
    (fun _ hz => torusNormalScale_bijective_fderiv hd_don0 (by linarith) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hmem_U₁ : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      z ∈ U₁ ∧ torusChordMap z ∈ swarmFullThickTorus4D := fun z hq hv => by
    have hfull : torusChordMap z ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod z).1‖ < 1; linarith, by change ‖(euc4ToEuc2Prod z).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hfull).1,
        T.htor_dom_full (swRSplice03_scale_mem_full hd_don0.le (by linarith) hfull)⟩⟩, hfull⟩
  have hH_inj : Set.InjOn H {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hf1 := (hmem_U₁ z₁ hz₁.1 hz₁.2).2; have hf2 := (hmem_U₁ z₂ hz₂.1 hz₂.2).2
    have hts := T.htor_inj_full (swRSplice03_scale_mem_full hd_don0.le (by linarith) hf1)
      (swRSplice03_scale_mem_full hd_don0.le (by linarith) hf2) hEq
    have hcm := torusNormalScale_injOn hd_don0 (by linarith)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1 hts
    rw [← (SwarmV5.torusChordInv_torusChordMap (w := z₁) (by linarith [hz₁.1]) (by linarith [hz₁.2])).2,
      ← (SwarmV5.torusChordInv_torusChordMap (w := z₂) (by linarith [hz₂.1]) (by linarith [hz₂.2])).2, hcm]
  obtain ⟨hW_o, hW_cd, hW_bij⟩ := cdx25B2_precomp_regular A_euc.hU hU₁ hHcd hHbij
    (contMDiffOn_iff_contDiffOn.mp A_euc.hcd)
    (fun z hz => by simpa [chartAt, Function.comp_def] using A_euc.hbij z hz)
  have hSubC : ∀ {z}, z ∈ cdx25B_annulus → A_euc.F z ∈ cdxAstra25_closedChordCollar r_1 1 := fun hz => by
    obtain ⟨h1, h2, _, h3⟩ := hRange _ hz; exact ⟨h1, h2, by rwa [max_eq_right hd1] at h3⟩
  let A_col : Cdx25B2RegularAnnulus M :=
    { U := A_euc.U ∩ A_euc.F ⁻¹' U₁, F := H ∘ A_euc.F, hU := hW_o,
      hSub := fun _ hz => ⟨A_euc.hSub hz, (hmem_U₁ _ (hSubC hz).2.1 (hSubC hz).2.2).1⟩,
      hcd := hW_cd, hbij := hW_bij,
      hinj := fun z₁ hz₁ z₂ hz₂ hEq => A_euc.hinj hz₁ hz₂
        (hH_inj ⟨(hSubC hz₁).2.1, (hSubC hz₁).2.2⟩ ⟨(hSubC hz₂).2.1, (hSubC hz₂).2.2⟩ hEq) }
  have hDisj : Disjoint (A_col.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hzO, rfl⟩ ⟨x, hxM, hEq⟩
    have hzA : z ∈ cdx25B_annulus := ⟨hzO.1, hzO.2.1.le, hzO.2.2⟩
    have hlt : ‖(euc4ToEuc2Prod (A_euc.F z)).1‖ < 1 / 4 := (hRange z hzA).2.2.1 hzO
    have hf1 := (hmem_U₁ _ (hSubC hzA).2.1 (hSubC hzA).2.2).2
    have hts := T.htor_inj_full (swRSplice03_scale_mem_full hd_don0.le (by linarith) hf1)
      (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd_don0 (by linarith) hxM)) hEq.symm
    have hcm := torusNormalScale_injOn hd_don0 (by linarith) (swarmFullThickTorus4D_subset_openDom hf1).1
      (modelPuncturedTorus4D_subset_openDom hxM) hts
    have hinv := SwarmV5.torusChordInv_torusChordMap (w := A_euc.F z)
      (by linarith [(hSubC hzA).2.1]) (by linarith [(hSubC hzA).2.2])
    have hsq := SwarmV5.torusChordInv_fst_norm_sq hinv.1
    rw [hinv.2] at hsq
    rcases hxM with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hge, _⟩, hxEq⟩
    have hbd : (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := hge
    have hth := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    rw [hcm, ← hxEq, hth.1, hth.2.1] at hsq; nlinarith [norm_nonneg (euc4ToEuc2Prod (A_euc.F z)).1]
  obtain ⟨torMap, torDom, hO, hM, hCD, hBij, hInj, hSm, _, hBA, hBB, hImg, _⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap_bw T hd_don0 (by linarith) b_q b_w A_col
      (fun q => by change H (A_euc.F _) = H _; simpa only [one_smul] using congrArg H (hOut q)) hDisj hV_open hV_rim
  exact ⟨torMap, torDom, hO, hM, hCD, hBij, hInj, fun p => (congrArg H (hIn p)).symm.trans (hSm p),
    hBA, hBB, hImg.trans (union_subset_union_left _ (union_subset_union_left _ (by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨A_euc.F z, hSubC hz, rfl⟩)))⟩

#print axioms swRSplice03_halfChordBox_avoids_obstacle_and_walls
#print axioms swRSplice03_extReserve_donorCollar_allClear
#print axioms swRSplice03_anyThinScale_chordCollar_and_splice_bw

end Poincare4DModern.Core
