/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_16_ExpandedSourceLocalFullFrames4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05B_UnifiedTorusDockPushAndBends4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_03_MultiPSpacingAndFlankRimsToP1Wire4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0 Self-Hit-Safe Source Replacement & Exact Punctured-Base Upgrade (`SwFinal_GroupA0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0_SelfHitSafeMultiReplace4D`)

Compact (`≤22 KB`) surgical fix for BOTH `#468` catches on `SwMultiGlue_05`, unblocking Group A
(`SwFinal_GroupA` / `GroupA1` / `GroupA2`) on ledger fields `#8–#15`:
1. `swFinalGroupA0_source_local_fullFrame_push_selfHitSafe` (fixes `#468` Catch #1): drop-in
   replacement of `CdxSolV3B_16.cdxSolV3B_source_local_fullFrame_push` requiring ONLY `Disjoint (S i) K`
   + 2D-core boundary avoidance `Φ i (C.disc.core u) ∉ Set.range b.map` on `‖u - c i‖ < a i`
   (NO `Disjoint (S i) (Set.range b.map)` — 100% valid on self-hits `y p = x.1`!), and ALSO
   exporting `scaleF` + exact exterior framing `D.disc.framing p = C.disc.extMap (p.1, scaleF p.1 • p.2)`;
2. `swFinalGroupA0_selfHit_core_avoids_bdy_of_torusDock`: discharges `hPush_bdy` on ALL A-partner
   (`basisA` at `w 1 = 0`) and B-partner (`basisB` at `w 1 = 57/200`) self-hits via `SwMultiGlue_05B`;
3. `swFinalGroupA0_keptCore_snd_ge_17_16_avoids_torus`: exposes `17/16 ≤ ‖euc4SndCLM w‖` (and
   `17/16 < ‖euc4SndCLM w‖` strictly off rims) on the kept punctured 2D core in `Φ_sub '' U_sub`,
   clearing `T_y = {‖snd‖ ≤ 1}` (hence `S1.T` & `basisA/B`);
4. `swFinalGroupA0_piecewise_injOn_puncturedBase`: proves `Sub24_08F3.hC_inj` (#8) directly from
   Theorem 1's `D`, `scaleF`, `ρ`, and pairwise-disjoint pushed pieces;
5. `swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade` (fixes `#468` Catch #2): upgrades
   punctured 2D-core avoidance of ANY closed `Z_cl` (e.g. `swBBPush06ParBranchP1Obs ∪ Z_zeroCores ∪
   TopAll ∪ D_thin_all`) AND any closed `Z_open` (`v6StepDKbB Qv ∪ S1.T x.1.1`) to FULL 4D framing
   avoidance on the closed / open punctured base while preserving `hRim_in` (`σ = 1` on `P_keep`),
   native outer collar `r_c ≤ ‖p.1‖`, `C'.disc.core = D.disc.core`, and `hC_inj`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SelfHitSafeReplace

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Self-Hit-Safe Source-Local Full-Frame Push (`swFinalGroupA0_source_local_fullFrame_push_selfHitSafe`)**:
Fixes `#468` Catch #1: replaces `CdxSolV3B_16`'s impossible self-hit hypothesis
`Disjoint (S i) (K ∪ range b.map)` with `Disjoint (S i) K` + 2D-core boundary avoidance
`∀ u, ‖u.1 - c i‖ < a i → Φ i (C.disc.core u) ∉ range b.map`, using compactness of `attachingRegion`
to shrink `ρ i` automatically so `D.open_disj_bdy` holds even on self-crossings, AND exports the
exact untouched-exterior framing rescaling `scaleF`! -/
theorem swFinalGroupA0_source_local_fullFrame_push_selfHitSafe
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (c : Fin n → Euc 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, Metric.ball (c i) (2 * a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (Metric.ball (c i) (2 * a i)) (Metric.ball (c j) (2 * a j)))
    (S : Fin n → Set M) (Φ : Fin n → SmoothDiffeo4D M) (hClosed : ∀ i, IsClosed (S i))
    (hCleanK : ∀ i, Disjoint (S i) K)
    (hFix : ∀ i x, x ∉ S i → Φ i x = x)
    (hAnn : ∀ i (x : ClosedD2), a i / 2 ≤ ‖x.1 - c i‖ → ‖x.1 - c i‖ ≤ a i → C.disc.core x ∉ S i)
    (hPush_bdy : ∀ i (x : ClosedD2), ‖x.1 - c i‖ < a i → Φ i (C.disc.core x) ∉ Set.range b.map)
    (limit : Fin n → ℝ) (hlim : ∀ i, 0 < limit i) :
    ∃ (D : SmoothCap4D b) (ρ : Fin n → ℝ) (scaleF : Euc 2 → ℝ),
      (∀ i, 0 < ρ i ∧ ρ i ≤ 1 ∧ ρ i ≤ limit i) ∧
      (∀ u, 0 < scaleF u ∧ scaleF u ≤ 1) ∧
      (∀ i (p : StandardHandle), ‖p.1.1 - c i‖ < a i →
        D.disc.framing p = Φ i (C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ i • p.2.1)))) ∧
      (∀ p : StandardHandle, (∀ i, a i ≤ ‖p.1.1 - c i‖) →
        D.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, scaleF p.1.1 • p.2.1))) ∧
      (∀ i (x : ClosedD2), ‖x.1 - c i‖ < a i → D.disc.core x = Φ i (C.disc.core x)) ∧
      (∀ x : ClosedD2, (∀ i, a i ≤ ‖x.1 - c i‖) → D.disc.core x = C.disc.core x) ∧
      (∀ p : StandardHandle, (∀ i, 2 * a i ≤ ‖(p.1 : Euc 2) - c i‖) →
        D.disc.framing p = C.disc.framing p) ∧
      Set.range D.disc.framing ⊆ Set.range C.disc.framing ∪ ⋃ i, S i := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let ann (i : Fin n) : Set ClosedD2 := {x : ClosedD2 | a i / 2 ≤ ‖x.1 - c i‖ ∧ ‖x.1 - c i‖ ≤ a i}
  have hac (i : Fin n) : IsCompact (ann i) :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
  choose q hq hq1 hguard using fun i =>
    swarmW13_disc_tube_avoid_closed_on_closedD2 C.disc (hac i) (hClosed i) (fun w hw => hAnn i w hw.1 hw.2)
  let disk_cl (i : Fin n) : Set ClosedD2 := {x : ClosedD2 | ‖x.1 - c i‖ ≤ a i}
  have hdisk_cpt (i : Fin n) : IsCompact (disk_cl i) :=
    (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const).isCompact
  let Z_bdy (i : Fin n) : Set M := (Φ i).toHomeomorph.symm '' Set.range b.map
  have hZbdy_cl (i : Fin n) : IsClosed (Z_bdy i) :=
    ((isCompact_range b.isEmbedding.continuous).image (Φ i).toHomeomorph.symm.continuous).isClosed
  have hCore_not_Zbdy (i : Fin n) (x : ClosedD2) (hx : x ∈ disk_cl i) : C.disc.core x ∉ Z_bdy i := by
    rintro ⟨y, hy, hEq⟩
    have hΦy : Φ i (C.disc.core x) = y := by
      rw [← hEq]; exact (Φ i).toHomeomorph.apply_symm_apply y
    rcases lt_or_eq_of_le (show ‖x.1 - c i‖ ≤ a i from hx) with hlt | heq
    · exact hPush_bdy i x hlt (hΦy.symm ▸ hy)
    · have hnotS : C.disc.core x ∉ S i := hAnn i x (by linarith [ha i]) heq.le
      rw [hFix i _ hnotS] at hΦy
      have hxOpen : x.1 ∈ OpenD2 := hInt i (Metric.mem_ball.mpr (by rw [dist_eq_norm, heq]; linarith [ha i]))
      exact Set.disjoint_left.mp C.open_disj_bdy ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxOpen, rfl⟩
        (hΦy.symm ▸ hy)
  choose q_bdy hqb hqb1 hguard_bdy using fun i =>
    swarmW13_disc_tube_avoid_closed_on_closedD2 C.disc (hdisk_cpt i) (hZbdy_cl i) (hCore_not_Zbdy i)
  let ρ (i : Fin n) : ℝ := min (min (q i / 2) (q_bdy i / 2)) (limit i)
  have hρ (i : Fin n) : 0 < ρ i := lt_min (lt_min (half_pos (hq i)) (half_pos (hqb i))) (hlim i)
  have hρq (i : Fin n) : ρ i ≤ q i / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρqb (i : Fin n) : ρ i ≤ q_bdy i / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 (i : Fin n) : ρ i ≤ 1 := (hρq i).trans (by linarith [hq1 i])
  obtain ⟨T, scaleF, _, hScale, _, hScaleIn, htext, hcore, hfr, hfrout, hbij⟩ :=
    swarmW13_thin_disc_in_balls C.disc C.bij_fderiv c (fun i => 2 * a i) ρ
      (fun i => mul_pos (by norm_num) (ha i)) hInt hSep hρ hρ1
  have ht (i : Fin n) : Metric.ball (c i) (a i) ⊆ Metric.ball (c i) (2 * a i) :=
    Metric.ball_subset_ball (by linarith [ha i])
  have hTann (i : Fin n) (u w : Euc 2) (h₁ : a i / 2 < ‖u - c i‖) (h₂ : ‖u - c i‖ < a i)
      (hw : ‖w‖ < 3 / 2) : T.extMap (euc2ProdToEuc4 (u, w)) ∉ S i := by
    have hu : u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hInt i (ht i (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using h₂))))
    have hqw : ‖ρ i • w‖ ≤ q i := by
      rw [norm_smul, Real.norm_of_nonneg (hρ i).le]
      calc ρ i * ‖w‖ ≤ ρ i * (3 / 2) := mul_le_mul_of_nonneg_left hw.le (hρ i).le
        _ ≤ (q i / 2) * (3 / 2) := mul_le_mul_of_nonneg_right (hρq i) (by norm_num)
        _ ≤ q i := by linarith [hq i]
    let p : StandardHandle := (⟨u, hu⟩, ⟨ρ i • w, mem_closedBall_zero_iff.mpr (hqw.trans (hq1 i))⟩)
    have hfst : euc4FstCLM (euc2ProdToEuc4 (u, w)) = u := by ext k; fin_cases k <;> rfl
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (u, w)) = w := by ext k; fin_cases k <;> rfl
    rw [htext, hfst, hsnd, hScaleIn i u (by linarith)]
    change C.disc.extMap (handleToEuc4 p) ∉ S i
    rw [C.disc.extMap_eq]
    exact Set.disjoint_left.mp (hguard i) ⟨p, ⟨⟨h₁.le, h₂.le⟩, hqw⟩, rfl⟩
  have hfix (i : Fin n) (x : M) (hx : x ∉ S i) : Φ i x = x ∧ (Φ i).toHomeomorph.symm x = x :=
    ⟨hFix i x hx, (congrArg (Φ i).toHomeomorph.symm (hFix i x hx).symm).trans
      ((Φ i).toHomeomorph.symm_apply_apply x)⟩
  obtain ⟨D, hDi, hDo, hCi, hCo, hImg, hDreg⟩ := swarmW13_piecewise_diffeo_disc T hbij c a ha
    (fun i => (ht i).trans (hInt i)) (fun i j hij => (hSep hij).mono (ht i) (ht j))
    S Φ hClosed hCleanK hfix hTann
  have hT_ext (p : StandardHandle) :
      T.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, scaleF p.1.1 • p.2.1)) := by
    have h₁ : euc4FstCLM (handleToEuc4 p) = p.1.1 := by ext k; fin_cases k <;> rfl
    have h₂ : euc4SndCLM (handleToEuc4 p) = p.2.1 := by ext k; fin_cases k <;> rfl
    rw [← T.extMap_eq, htext, h₁, h₂]
  have hTopen (p : StandardHandle) (hp : (p.1 : Euc 2) ∈ OpenD2) : T.framing p ∉ Set.range b.map := by
    have hv : ‖scaleF p.1.1 • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hScale p.1.1).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hScale p.1.1).1.le).trans
        (by simpa using (hScale p.1.1).2)
    let p' : StandardHandle := (p.1, ⟨scaleF p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr hv⟩)
    rw [hT_ext p]; change C.disc.extMap (handleToEuc4 p') ∉ _; rw [C.disc.extMap_eq]
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨p', hp, rfl⟩
  have hD_in (i : Fin n) (p : StandardHandle) (hp : ‖p.1.1 - c i‖ < a i) :
      D.framing p = Φ i (C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ i • p.2.1))) := by
    rw [hDi i p hp, hT_ext p, hScaleIn i _ (by linarith)]
  have hDopen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    by_cases hh : ∃ i, ‖(p.1 : Euc 2) - c i‖ < a i
    · obtain ⟨i, hi⟩ := hh
      rw [hD_in i p hi] at hb
      have hqw : ‖ρ i • p.2.1‖ ≤ q_bdy i := by
        rw [norm_smul, Real.norm_of_nonneg (hρ i).le]
        exact (mul_le_of_le_one_right (hρ i).le (mem_closedBall_zero_iff.mp p.2.2)).trans
          (by linarith [hρqb i, hqb i])
      let p' : StandardHandle := (p.1, ⟨ρ i • p.2.1, mem_closedBall_zero_iff.mpr (hqw.trans (hqb1 i))⟩)
      have hmem : C.disc.framing p' ∈ Z_bdy i := by
        refine ⟨_, hb, ?_⟩
        rw [← C.disc.extMap_eq]; exact (Φ i).toHomeomorph.symm_apply_apply _
      exact Set.disjoint_left.mp (hguard_bdy i) ⟨p', ⟨hi.le, hqw⟩, rfl⟩ hmem
    · have hout (i : Fin n) : a i ≤ ‖(p.1 : Euc 2) - c i‖ := le_of_not_gt fun hi => hh ⟨i, hi⟩
      exact hTopen p hp (by rwa [hDo p hout] at hb)
  refine ⟨⟨D, hDreg, hDopen⟩, ρ, scaleF, fun i => ⟨hρ i, hρ1 i, min_le_right _ _⟩, hScale,
    hD_in, fun p hout => (hDo p hout).trans (hT_ext p),
    fun i x hx => (hCi i x hx).trans (by rw [hcore]),
    fun x hx => (hCo x hx).trans (by rw [hcore]),
    fun p hp => (hDo p fun i => by linarith [hp i, ha i]).trans (hfrout p hp),
    hImg.trans (Set.union_subset_union_left _ hfr)⟩

/-- **Self-Hit 2D-Core Boundary Checker (`swFinalGroupA0_selfHit_core_avoids_bdy_of_torusDock`)**:
Discharges `hPush_bdy` of `swFinalGroupA0_source_local_fullFrame_push_selfHitSafe` for ANY A-partner
(`basisA` at `w 1 = 0`) OR B-partner (`basisB` at `w 1 = 57/200`) crossing, including self-hits! -/
theorem swFinalGroupA0_selfHit_core_avoids_bdy_of_torusDock
    {B_set S_pre : Set M} {Φ_sub : Euc4 → M} {Φ_pre Φ_flat Φ_exp Φ_tor : SmoothDiffeo4D M}
    {m₀ : M}
    (hm₀ : m₀ ∉ B_set) (hSpre_disj : Disjoint S_pre B_set)
    (hSpre_fix : ∀ y, y ∉ S_pre → Φ_pre y = y)
    (hFlat_out : ∀ y, y ∉ (Φ_sub ∘ fun z : Euc4 => WithLp.toLp 2 ![z 2, z 0, 9 / 8 + (1 / 512 : ℝ) * z 3, z 1]) ''
        Metric.ball (0 : Euc4) (3 / 64) → Φ_flat y = y)
    (hExp_out : ∀ y, y ∉ (Φ_sub ∘ fun z : Euc4 => WithLp.toLp 2 ![z 2, z 0, 9 / 8 + (1 / 512 : ℝ) * z 3, z 1]) ''
        Metric.ball (0 : Euc4) (3 / 64) → Φ_exp y = y)
    (hTor_out : ∀ y, y ∉ Φ_sub '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16} →
        Φ_tor y = y)
    (hTor_maps : MapsTo Φ_tor
        (Φ_sub '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16})
        (Φ_sub '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16}))
    (hTor_sheet : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
        |z 0| ≤ 1 / 16 → |z 2 - 9 / 8| ≤ 1 / 8192 → |z 3| < 1 / 8 →
        ∃ w ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
          Φ_tor (Φ_sub z) = Φ_sub w ∧
          ((3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM w‖ ∧ |w 3| ≤ 1 / 2)))
    (hB_dock : ∀ w ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
        ((3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM w‖ ∧ |w 3| ≤ 1 / 2)) → Φ_sub w ∉ B_set)
    (hPre_entry :
        Disjoint (Φ_sub '' {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}) B_set ∨
        Φ_pre m₀ ∉ Φ_sub '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16} ∨
        ∃ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
          Φ_pre m₀ = Φ_sub z ∧ |z 0| ≤ 1 / 16 ∧ |z 2 - 9 / 8| ≤ 1 / 8192 ∧ |z 3| < 1 / 8) :
    Φ_tor (Φ_exp (Φ_flat (Φ_pre m₀))) ∉ B_set := by
  let L_front : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, z 0, 9 / 8 + (1 / 512 : ℝ) * z 3, z 1]
  let F_fr : Euc4 → M := Φ_sub ∘ L_front
  let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
  let B_tot : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16}
  have hBtot_U : B_tot ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans (by norm_num), hz.2.1.trans (by norm_num), ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  by_cases hBall : Φ_pre m₀ ∈ F_fr '' Metric.ball (0 : Euc4) (3 / 64)
  · have hMid : Φ_exp (Φ_flat (Φ_pre m₀)) ∈ F_fr '' Metric.ball (0 : Euc4) (3 / 64) := by
      have h1 : Φ_flat (Φ_pre m₀) ∈ F_fr '' Metric.ball (0 : Euc4) (3 / 64) := by
        by_contra hnot; exact hnot ((Φ_flat.toHomeomorph.injective (hFlat_out _ hnot)).symm ▸ hBall)
      by_contra hnot; exact hnot ((Φ_exp.toHomeomorph.injective (hExp_out _ hnot)).symm ▸ h1)
    rcases hMid with ⟨z_fr, hzfr, hEq⟩
    rw [← hEq]
    have hc (k : Fin 4) : |z_fr k| < 3 / 64 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z_fr k).trans_lt (mem_ball_zero_iff.mp hzfr)
    have hLf_U : L_front z_fr ∈ U_sub := by
      refine ⟨by change |z_fr 2| < 3 / 16; linarith [hc 2], by change |z_fr 0| < 11 / 16; linarith [hc 0], ?_⟩
      have hsq := swMultiGlue05_snd_norm_sq (L_front z_fr)
      change ‖euc4SndCLM (L_front z_fr)‖ ^ 2 = (9 / 8 + (1 / 512 : ℝ) * z_fr 3) ^ 2 + (z_fr 1) ^ 2 at hsq
      have h2 : |9 / 8 + (1 / 512 : ℝ) * z_fr 3| ≤ 19 / 16 :=
        abs_le.mpr ⟨by linarith [(abs_lt.mp (hc 3)).1], by linarith [(abs_lt.mp (hc 3)).2]⟩
      have h2s : (9 / 8 + (1 / 512 : ℝ) * z_fr 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (9 / 8 + (1 / 512 : ℝ) * z_fr 3)]
      have h3s : (z_fr 1) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z_fr 1), hc 1]
      nlinarith [norm_nonneg (euc4SndCLM (L_front z_fr))]
    obtain ⟨w, hwU, hwE, hwCase⟩ := hTor_sheet (L_front z_fr) hLf_U
      (by change |z_fr 2| ≤ 1 / 16; linarith [hc 2])
      (by change |9 / 8 + (1 / 512 : ℝ) * z_fr 3 - 9 / 8| ≤ 1 / 8192
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512)]; linarith [hc 3])
      (by change |z_fr 1| < 1 / 8; linarith [hc 1])
    change Φ_tor (Φ_sub (L_front z_fr)) ∉ B_set
    rw [hwE]; exact hB_dock w hwU hwCase
  · rw [hFlat_out _ hBall, hExp_out _ hBall]
    have hPre_ok : Φ_pre m₀ ∉ B_set := by
      by_cases hS : m₀ ∈ S_pre
      · intro hB
        have hS' : Φ_pre m₀ ∈ S_pre := by
          by_contra hnot; exact hnot ((Φ_pre.toHomeomorph.injective (hSpre_fix _ hnot).symm) ▸ hS)
        exact Set.disjoint_left.mp hSpre_disj hS' hB
      · rw [hSpre_fix _ hS]; exact hm₀
    rcases hPre_entry with hU_disj | hNotB | ⟨z, hzU, hzEq, hz0, hdv, hz3⟩
    · by_cases hB : Φ_pre m₀ ∈ Φ_sub '' B_tot
      · exact Set.disjoint_left.mp hU_disj (Set.image_mono hBtot_U (hTor_maps hB))
      · rw [hTor_out _ hB]; exact hPre_ok
    · rw [hTor_out _ hNotB]; exact hPre_ok
    · rw [hzEq]
      obtain ⟨w, hwU, hwE, hwCase⟩ := hTor_sheet z hzU hz0 hdv hz3
      rw [hwE]; exact hB_dock w hwU hwCase

/-- **Kept Punctured 2D-Core `17/16 ≤ ‖snd‖` Torus Avoidance (`swFinalGroupA0_keptCore_snd_ge_17_16_avoids_torus`)**:
Directly exposes `#468` Catch #2(a): on `‖u‖ ≤ 1/64` outside both excised `(17/16) * ρ_s` discs,
`Φ_tor (Φ_sub !₂[0, u 0, 9/8, u 1])` lies at `17/16 ≤ ‖euc4SndCLM w‖` (strictly `> 17/16` off rims),
hence avoids any torus set `T_set` characterized by `Φ_sub z ∈ T_set ↔ ‖euc4SndCLM z‖ ≤ 1`! -/
theorem swFinalGroupA0_keptCore_snd_ge_17_16_avoids_torus
    {Φ_sub : Euc4 → M} {T_set : Set M}
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_mod : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Φ_sub z ∈ T_set ↔ ‖euc4SndCLM z‖ ≤ 1) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    ∃ Φ_tor : SmoothDiffeo4D M,
      ∀ u : Euc 2, ‖u‖ ≤ 1 / 64 →
        (17 / 16) * ρ_s ≤ ‖u - cP‖ → (17 / 16) * ρ_s ≤ ‖u - cM‖ →
        ∃ w ∈ U_sub, Φ_tor (Φ_sub (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])) = Φ_sub w ∧
          (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          ((17 / 16) * ρ_s < ‖u - cP‖ → (17 / 16) * ρ_s < ‖u - cM‖ → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
          Φ_tor (Φ_sub (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])) ∉ T_set := by
  intro U_sub ρ_s cP cM
  obtain ⟨Φ_tor, _, _, _, _, _, hCore, _⟩ :=
    swMultiGlue05_unified_torusDock_unshearedPush Φ_sub hΦ_cd hΦ_bij hΦ_inj
  refine ⟨Φ_tor, fun u hu hP hM => ?_⟩
  obtain ⟨w, hwU, hwE, hwGt, hwGe, _, _⟩ := hCore u hu hP hM
  refine ⟨w, hwU, hwE, hwGe, hwGt, ?_⟩
  rw [hwE, hΦ_mod w hwU]; linarith

end SelfHitSafeReplace

/-! ## Section 2: Piecewise `hC_inj` & Dual Closed+Open Punctured-Base Exterior Gate (`#8–#15`) -/

section PuncturedBaseUpgrade

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Piecewise Punctured-Base Injectivity (`swFinalGroupA0_piecewise_injOn_puncturedBase`)**:
Proves `Sub24_08F3.hC_inj` (#8) directly on any cap `D` produced by Theorem 1 from local injectivity
inside each crossing ball, injectivity outside all crossing balls, and pairwise-disjoint pushed
pieces on `E_punc`. -/
theorem swFinalGroupA0_piecewise_injOn_puncturedBase
    {K : Set M} {b : FramedDiskBoundary M K} {C₀ D : SmoothCap4D b}
    {n : ℕ} {c : Fin n → Euc 2} {a : Fin n → ℝ} {ρ : Fin n → ℝ} {scaleF : Euc 2 → ℝ}
    {Φ : Fin n → SmoothDiffeo4D M} {E_punc : Set (Euc 2)}
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (hScale : ∀ u, 0 < scaleF u ∧ scaleF u ≤ 1)
    (hD_in : ∀ i (p : StandardHandle), ‖p.1.1 - c i‖ < a i →
      D.disc.framing p = Φ i (C₀.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ i • p.2.1))))
    (hD_out : ∀ p : StandardHandle, (∀ i, a i ≤ ‖p.1.1 - c i‖) →
      D.disc.framing p = C₀.disc.extMap (euc2ProdToEuc4 (p.1.1, scaleF p.1.1 • p.2.1)))
    (hInj_out : Set.InjOn C₀.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ∀ i, a i ≤ ‖p.1.1 - c i‖}))
    (hInj_in : ∀ i, Set.InjOn C₀.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c i‖ < a i}))
    (hDisj_in_out : ∀ i, Disjoint
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c i‖ < a i})
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ∀ k, a k ≤ ‖p.1.1 - c k‖}))
    (hDisj_in_pw : Pairwise fun i j : Fin n => Disjoint
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c i‖ < a i})
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c j‖ < a j})) :
    Set.InjOn D.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc}) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
  rw [D.disc.extMap_eq, D.disc.extMap_eq] at hEq
  have hmk (p : StandardHandle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ euc2ProdToEuc4 (p.1.1, s • p.2.1) = handleToEuc4 q := by
    refine ⟨(p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩), rfl, rfl⟩
  by_cases h1 : ∃ i, ‖p₁.1.1 - c i‖ < a i
  · obtain ⟨i, hi1⟩ := h1
    by_cases h2 : ∃ j, ‖p₂.1.1 - c j‖ < a j
    · obtain ⟨j, hj2⟩ := h2
      by_cases hij : i = j
      · subst hij
        rw [hD_in i p₁ hi1, hD_in i p₂ hj2] at hEq
        have hCeq := (Φ i).injective hEq
        obtain ⟨q₁, hq1, hEq1⟩ := hmk p₁ (ρ i) (hρ i).1 (hρ i).2
        obtain ⟨q₂, hq2, hEq2⟩ := hmk p₂ (ρ i) (hρ i).1 (hρ i).2
        rw [hEq1, hEq2] at hCeq
        have hqEq := hInj_in i ⟨q₁, ⟨by simpa [hq1] using hp₁, by simpa [hq1] using hi1⟩, rfl⟩
          ⟨q₂, ⟨by simpa [hq2] using hp₂, by simpa [hq2] using hj2⟩, rfl⟩ hCeq
        rw [← hEq1, ← hEq2] at hqEq
        have hfst : p₁.1.1 = p₂.1.1 := by
          have := congrArg euc4FstCLM hqEq
          simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hsnd : ρ i • p₁.2.1 = ρ i • p₂.2.1 := by
          have := congrArg euc4SndCLM hqEq
          simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hp2Eq := smul_right_injective (Euc 2) (hρ i).1.ne' hsnd
        simp [handleToEuc4, hfst, hp2Eq]
      · exfalso
        exact Set.disjoint_left.mp (hDisj_in_pw hij) ⟨p₁, ⟨hp₁, hi1⟩, rfl⟩ ⟨p₂, ⟨hp₂, hj2⟩, hEq.symm⟩
    · exfalso
      have hout2 : ∀ k, a k ≤ ‖p₂.1.1 - c k‖ := fun k => le_of_not_gt fun hk => h2 ⟨k, hk⟩
      exact Set.disjoint_left.mp (hDisj_in_out i) ⟨p₁, ⟨hp₁, hi1⟩, rfl⟩ ⟨p₂, ⟨hp₂, hout2⟩, hEq.symm⟩
  · have hout1 : ∀ k, a k ≤ ‖p₁.1.1 - c k‖ := fun k => le_of_not_gt fun hk => h1 ⟨k, hk⟩
    by_cases h2 : ∃ j, ‖p₂.1.1 - c j‖ < a j
    · exfalso; obtain ⟨j, hj2⟩ := h2
      exact Set.disjoint_left.mp (hDisj_in_out j) ⟨p₂, ⟨hp₂, hj2⟩, rfl⟩ ⟨p₁, ⟨hp₁, hout1⟩, hEq⟩
    · have hout2 : ∀ k, a k ≤ ‖p₂.1.1 - c k‖ := fun k => le_of_not_gt fun hk => h2 ⟨k, hk⟩
      rw [hD_out p₁ hout1, hD_out p₂ hout2] at hEq
      obtain ⟨q₁, hq1, hEq1⟩ := hmk p₁ (scaleF p₁.1.1) (hScale _).1 (hScale _).2
      obtain ⟨q₂, hq2, hEq2⟩ := hmk p₂ (scaleF p₂.1.1) (hScale _).1 (hScale _).2
      rw [hEq1, hEq2] at hEq
      have hqEq := hInj_out ⟨q₁, ⟨by simpa [hq1] using hp₁, by simpa [hq1] using hout1⟩, rfl⟩
        ⟨q₂, ⟨by simpa [hq2] using hp₂, by simpa [hq2] using hout2⟩, rfl⟩ hEq
      rw [← hEq1, ← hEq2] at hqEq
      have hfst : p₁.1.1 = p₂.1.1 := by
        have := congrArg euc4FstCLM hqEq
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hsnd : scaleF p₁.1.1 • p₁.2.1 = scaleF p₂.1.1 • p₂.2.1 := by
        have := congrArg euc4SndCLM hqEq
        simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hfst] at hsnd
      have hp2Eq := smul_right_injective (Euc 2) (hScale _).1.ne' hsnd
      simp [handleToEuc4, hfst, hp2Eq]

/-- **Dual Closed+Open Punctured-Base Exterior Gate (`swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade`)**:
Fixes `#468` Catch #2 cleanly across ledger fields `#8, #9, #10, #11, #14, #15`:
Upgrades ANY cap `D : SmoothCap4D b` with `g` punctures `(u_p, δ_p, ε_p)` simultaneously for:
- ANY closed obstacle `Z_cl` avoided on the **ENTIRE CLOSED** punctured base (e.g.
  `swBBPush06ParBranchP1Obs sep x.1 ∪ Z_zeroCores ∪ TopAll ∪ D_thin_all`), AND
- ANY closed obstacle `Z_open` avoided on the **OPEN** punctured base (e.g. `v6StepDKbB Qv ∪ S1.T x.1.1`),
while preserving verbatim `hRim_in` (`σ = 1` on every `closedBall (u_p j) ((1 + ε_p j) * δ_p j)`),
verbatim native outer collar `r_c ≤ ‖p.1‖`, `C'.disc.core = D.disc.core`, punctured-base injectivity
`hC_inj`, and BOTH closed/open punctured-base carrier inclusions! -/
theorem swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade
    {K' : Set M} {b : FramedDiskBoundary M K'} (D : SmoothCap4D b)
    {Z_cl Z_open : Set M} (hZcl : IsClosed Z_cl) (hZopen : IsClosed Z_open) {g : ℕ}
    (u_p : Fin g → Euc 2) (δ_p ε_p : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ_p j) (hε0 : ∀ j, 0 < ε_p j)
    {r_c : ℝ} (hr_c1 : r_c < 1)
    -- Closed-base obstacle `Z_cl` (cleared on entire native collar `r_c ≤ ‖p.1‖`, INCLUDING `‖p.1‖ = 1`!):
    (hCore_cl : ∀ u' : ClosedD2, (∀ j : Fin g, δ_p j ≤ ‖u'.1 - u_p j‖) → ‖u'.1‖ ≤ r_c → D.disc.core u' ∉ Z_cl)
    (hKeep_cl : ∀ (j : Fin g) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u_p j) ((1 + ε_p j) * δ_p j) →
      (∀ l : Fin g, δ_p l ≤ ‖p.1.1 - u_p l‖) → ‖p.1.1‖ ≤ r_c → D.disc.framing p ∉ Z_cl)
    (hCol_cl : ∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → D.disc.framing p ∉ Z_cl)
    -- Open-base obstacle `Z_open` (cleared on open native collar `r_c ≤ ‖p.1‖ < 1`):
    (hCore_op : ∀ u' : ClosedD2, (∀ j : Fin g, δ_p j ≤ ‖u'.1 - u_p j‖) → ‖u'.1‖ ≤ r_c → D.disc.core u' ∉ Z_open)
    (hKeep_op : ∀ (j : Fin g) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u_p j) ((1 + ε_p j) * δ_p j) →
      (∀ l : Fin g, δ_p l ≤ ‖p.1.1 - u_p l‖) → ‖p.1.1‖ ≤ r_c → D.disc.framing p ∉ Z_open)
    (hCol_op : ∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 → D.disc.framing p ∉ Z_open)
    (hD_inj : Set.InjOn D.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖})) :
    ∃ C' : SmoothCap4D b,
      (∀ u' : ClosedD2, C'.disc.core u' = D.disc.core u') ∧
      (∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → C'.disc.framing p = D.disc.framing p) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        C'.disc.extMap (euc2ProdToEuc4 (u_p j + δ_p j • q.1.1.1, q.1.2.1)) =
          D.disc.extMap (euc2ProdToEuc4 (u_p j + δ_p j • q.1.1.1, q.1.2.1))) ∧
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}) ∧
      C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖} ⊆
        D.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖} ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖} ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}) Z_cl ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}) Z_open ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ_p j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ Z_open) := by
  -- Pass 1: Clear `Z_cl` on the ENTIRE CLOSED punctured base!
  obtain ⟨C₁, _, _, _, _, hC1_core, hC1_fr, hC1_rim, hC1_inj, hC1_subCl, hC1_subOp, hC1_cl⟩ :=
    swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D D hZcl u_p δ_p ε_p hδ0 hε0 hr_c1
      hCore_cl hKeep_cl (fun p hlo _ => hCol_cl p hlo) hD_inj
  have hC1_disj_cl :
      Disjoint (C₁.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}) Z_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hlt | heq
    · rw [← C₁.disc.extMap_eq] at hZ; exact hC1_cl p.1.1 hlt hp p.2 hZ
    · rw [hC1_fr p (Or.inr (by linarith [hr_c1, heq]))] at hZ
      exact hCol_cl p (by linarith [hr_c1, heq]) hZ
  -- Pass 2: Clear `Z_open` on the OPEN punctured base while preserving Pass 1 via `hC2_subCl`!
  obtain ⟨C', _, _, _, _, hC2_core, hC2_fr, hC2_rim, hC2_inj, hC2_subCl, hC2_subOp, hC2_op⟩ :=
    swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D C₁ hZopen u_p δ_p ε_p hδ0 hε0 hr_c1
      (fun u' hu' hr => by rw [hC1_core u']; exact hCore_op u' hu' hr)
      (fun j p hp hE hr => by rw [hC1_fr p (Or.inl (Set.mem_iUnion.mpr ⟨j, hp⟩))]; exact hKeep_op j p hp hE hr)
      (fun p hlo hlt => by rw [hC1_fr p (Or.inr hlo)]; exact hCol_op p hlo hlt)
      hC1_inj
  refine ⟨C', fun u' => (hC2_core u').trans (hC1_core u'),
    fun p hlo => (hC2_fr p (Or.inr hlo)).trans (hC1_fr p (Or.inr hlo)),
    fun j q => (hC2_rim j q).trans (hC1_rim j q), hC2_inj,
    hC2_subCl.trans hC1_subCl, hC2_subOp.trans hC1_subOp,
    hC1_disj_cl.mono_left hC2_subCl, ?_, hC2_op⟩
  rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hpO, hpD⟩, rfl⟩ hZ
  rw [← C'.disc.extMap_eq] at hZ
  exact hC2_op p.1.1 (mem_ball_zero_iff.mp hpO) hpD p.2 hZ

end PuncturedBaseUpgrade

#print axioms Poincare4DModern.Core.swFinalGroupA0_source_local_fullFrame_push_selfHitSafe
#print axioms Poincare4DModern.Core.swFinalGroupA0_selfHit_core_avoids_bdy_of_torusDock
#print axioms Poincare4DModern.Core.swFinalGroupA0_keptCore_snd_ge_17_16_avoids_torus
#print axioms Poincare4DModern.Core.swFinalGroupA0_piecewise_injOn_puncturedBase
#print axioms Poincare4DModern.Core.swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade

end Poincare4DModern.Core
