/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3C_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A3: `τ_u` + `w 0 > 0` Shift + Hi-Expand + Drop Stage-1 Engine (`SwFinal_99B_Step1BaseCapPushA3_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3_4D`)

Compact (`≤ 26 KiB`), zero-`SwFinal_99B`-dependency Stage-1 B1 + `#683` engine:
- **`swFinal99B_step1_stage1_posW0_hiExpand_drop_allPosBranches`**:
  Applies `Φ_shift ≫ Φ_exp ≫ Φ_drop` after `Φ_pre ≫ Φ_flat` on every crossing `p`:
  1. Supports arbitrary crossing-sign flip `τ_u : S2BPuncIdx Sel → Bool` (`s_u p := if τ_u p then -1 else 1` on `u_loc 0`, `#683`/`#685`);
  2. Preserves `{w 1 = c₁ p ∧ w 3 = 0}` pointwise (`#678` `Σ_p`-preservation);
  3. Directly closes `hD1_away_disj_push` with `w 0 = 0` matching `Step1BaseCapPushB_4D` / `GroupA0B5_ConcreteNeckCap4D`.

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

section Stage1PosW0HiExpandDrop

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Master Stage-1 B1 + `#683` Engine (`swFinal99B_step1_stage1_posW0_hiExpand_drop_allPosBranches`)**:
Applies `Φ_shift ≫ Φ_exp ≫ Φ_drop` after `Φ_pre ≫ Φ_flat`, preserving `{w 1 = c₁ p ∧ w 3 = 0}` (`#678`),
threading `τ_u` (`#683`), and directly closing `hD1_away_disj_push` (`w 0 = 0`). -/
theorem swFinal99B_step1_stage1_posW0_hiExpand_drop_allPosBranches
    {Sel : Extra05EPunctureSelection G}
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (Φ_ch : S2BPuncIdx Sel → Euc4 → M)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub))
    (hΦch_cleanK : ∀ p, Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (Φ_pre Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M) (S_pre : S2BPuncIdx Sel → Set M)
    (τ_u σ_n : S2BPuncIdx Sel → Bool) (d_germ : S2BPuncIdx Sel → ℝ)
    (hSpre_cl : ∀ p, IsClosed (S_pre p))
    (hSpre_cleanK : ∀ p, Disjoint (S_pre p) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hSpre_fix : ∀ p y, y ∉ S_pre p → Φ_pre p y = y)
    (hSpre_disj_otherCh : ∀ p q, p ≠ q → Disjoint (S_pre p) (Φ_ch q '' swFinalGroupA4Usub))
    (hd0 : ∀ p, 0 < d_germ p ∧ d_germ p ≤ 1 / 32)
    (hFlat_out : ∀ p y,
      y ∉ (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) → Φ_flat p y = y)
    (hFlat_germ : ∀ p, ∀ z ∈ Metric.ball (0 : Euc4) (d_germ p),
      let s_u : ℝ := if τ_u p then -1 else 1
      let z_u : Euc4 := WithLp.toLp 2 ![s_u * z 0, z 1, z 2, z 3]
      ((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z)) =
        (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) (cdxAstraV3B_normalFlip (σ_n p) z_u))
    (hAnn_1 : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      a x i / 2 ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
      (G.C x.1).disc.core u' ∉ S_pre p ∪ Φ_ch p '' s1bpKShiftTall (swFinalGroupA4CenterZ1 Sel p))
    (hSpre_bdy : ∀ p, Disjoint (S_pre p) (Set.range (extra05E_sub25_parBdry p.1).map))
    (hCh_bdy : ∀ p, Disjoint (Φ_ch p '' s1bpKShiftTall (swFinalGroupA4CenterZ1 Sel p))
      (Set.range (extra05E_sub25_parBdry p.1).map))
    (hD0_noAxis : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      d_germ p ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
      ∀ w ∈ s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p),
        Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')) = Φ_ch p w →
        ¬(w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0))
    (hD0_small_on_core : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
      d_germ p ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
      ∀ w ∈ swFinalGroupA4Usub,
        Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')) = Φ_ch p w →
        (w ∈ s1bpKShiftCore c₁ ∨
          (w 0 = 0 ∧ |w 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
            ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2))) →
        |w 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 64 ∧
        1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32)
    (hCore_out_clear : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
      a x i ≤ ‖u'.1 - p.2.1.1‖ →
      ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 2| < 43 / 32 → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
        ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) →
        (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
        (G.C x.1).disc.core u' ≠ Φ_ch p w) :
    ∃ (D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (Φ_shift Φ_exp Φ_drop : S2BPuncIdx Sel → SmoothDiffeo4D M) (scale : S2BPuncIdx Sel → ℝ),
      (∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2) ∧
      (∀ p, 0 < scale p ∧ scale p ≤ 1 / 8192) ∧
      (∀ p y, y ∉ Φ_ch p '' s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p) →
        Φ_drop p (Φ_exp p (Φ_shift p y)) = y) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
        Φ_drop p (Φ_exp p (Φ_shift p (Φ_ch p w))) = Φ_ch p w' ∧
        ((w' 1 = swFinalGroupA4CenterZ1 Sel p ∧ w' 3 = 0) ↔
          (w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0)) ∧
        (w 2 ≤ 45 / 32 → w' 2 ≤ 45 / 32) ∧
        (w' 2 ≤ 39 / 32 → w' 1 = w 1 ∧ w' 2 = w 2 ∧ w' 3 = w 3)) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        ‖u'.1 - p.2.1.1‖ < a x i →
        (D_1 x).disc.core u' = Φ_drop p (Φ_exp p (Φ_shift p (Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')))))) ∧
      (∀ x (u' : ClosedD2), (∀ i, a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        (D_1 x).disc.core u' = (G.C x.1).disc.core u') ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
        (D_1 x).disc.framing p_h = (G.C x.1).disc.framing p_h) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ ≤ 3 / 80 →
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        let s_u : ℝ := if τ_u p then -1 else 1
        let s_sig : ℝ := if σ_n p then 1 else -1
        (D_1 x).disc.extMap (euc2ProdToEuc4 (p.2.1.1 + k_exp x i • u_loc, v.1)) =
          Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0,
            swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
            5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1])) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
        k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - p.2.1.1‖ →
        ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 2| < 43 / 32 → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
          ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) →
          (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
          (D_1 x).disc.core u' ≠ Φ_ch p w) := by
  classical
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have hFhi_props (p : S2BPuncIdx Sel) :=
    s1bp_a3_frontChart_props (hc1_bd p) (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
  let xOf (p : S2BPuncIdx Sel) : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
  let iOf (p : S2BPuncIdx Sel) : Fin (swFinalGroupF_n Sel (xOf p)) := (swFinalGroupF_puncEquiv Sel (xOf p)).symm p.2
  let aP (p : S2BPuncIdx Sel) : ℝ := a (xOf p) (iOf p)
  have haP0 (p : S2BPuncIdx Sel) : 0 < aP p := ha0 (xOf p) (iOf p)
  let clampD2 : Euc 2 → ClosedD2 := fun u =>
    if h : ‖u‖ ≤ 1 then ⟨u, mem_closedBall_zero_iff.mpr h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  have hcl_cont : ContinuousOn clampD2 (Metric.ball (0 : Euc 2) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuous_subtype_val.congr fun u => by
      change u.1 = (clampD2 u.1).1; simp [clampD2, (mem_ball_zero_iff.mp u.2).le]) _
  have hSub_p (p : S2BPuncIdx Sel) : Metric.closedBall p.2.1.1 (aP p) ⊆ Metric.ball (0 : Euc 2) 1 := by
    intro u hu; rw [mem_ball_zero_iff]; rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have htri := norm_add_le (u - p.2.1.1) p.2.1.1; rw [sub_add_cancel] at htri
    have hR_i := ha_R (xOf p) (iOf p)
    have hp_eq : (swFinalGroupF_puncEquiv Sel (xOf p) (iOf p)).1.1 = p.2.1.1 := by simp [iOf]
    rw [hp_eq] at hR_i; linarith [(hR (xOf p)).2.2, haP0 p]
  have hAxisEx (p : S2BPuncIdx Sel) :=
    s1bp_axis_avoid_radius (hc1_bd p) (hΦch_cd p)
      ((Φ_flat p).toHomeomorph.continuous.comp_continuousOn
        ((Φ_pre p).toHomeomorph.continuous.comp_continuousOn ((G.C p.1).disc.core.continuous.comp_continuousOn hcl_cont)))
      (hd0 p).1 (hSub_p p) (fun u' hu_cb hu_ge w hw_kc hEq => by
        have hu1 : ‖u'‖ ≤ 1 := (mem_ball_zero_iff.mp (hSub_p p hu_cb)).le
        let uc : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu1⟩
        change Φ_flat p (Φ_pre p ((G.C p.1).disc.core (clampD2 u'))) = Φ_ch p w at hEq
        have hcl_eq : clampD2 u' = uc := by simp [clampD2, uc, hu1]
        rw [hcl_eq] at hEq
        have hno := hD0_noAxis (xOf p) (iOf p) uc
        have hp2 : swFinalGroupF_puncEquiv Sel (xOf p) (iOf p) = p.2 := Equiv.apply_symm_apply _ _
        dsimp only at hno
        rw [hp2] at hno
        exact hno hu_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_cb) w hw_kc hEq)
  choose r_ax hr0 hr_lt hAxis_ge using hAxisEx
  have hShiftEx (p : S2BPuncIdx Sel) :=
    s1bp_posW0_shift_diffeo (hc1_bd p) (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
      (hr0 p) ((hr_lt p).trans_le (min_le_right _ _))
  choose Φ_shift hShift_out hShift_prop using hShiftEx
  have hRoom_fr : Metric.closedBall (0 : Euc4) (3 / 64) ⊆ Metric.ball (0 : Euc4) (1 / 16) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hExpEx (p : S2BPuncIdx Sel) :=
    s1bp_a3_expand_regular_dock_radial Metric.isOpen_ball (hFhi_props p).1 (hFhi_props p).2.1
      (hFhi_props p).2.2.1 (by norm_num : (0 : ℝ) < 3 / 80 + 1 / 8192)
      (by norm_num : (3 / 80 + 1 / 8192 : ℝ) < 3 / 64)
      (lt_min (half_pos (hr0 p)) (half_pos (haP0 p))) hRoom_fr
  choose k_p Φ_exp hkp0 hkp1 hkp_sm hExp_eq hExp_out hExp_rad using hExpEx
  have hDropEx (p : S2BPuncIdx Sel) :=
    s1bp_a3_verticalDrop_diffeo (hc1_bd p) (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
  choose Φ_drop hDrop_out hDrop_prop hDrop_shift using hDropEx
  let Φ_1P (p : S2BPuncIdx Sel) : SmoothDiffeo4D M :=
    (Φ_pre p).trans ((Φ_flat p).trans ((Φ_shift p).trans ((Φ_exp p).trans (Φ_drop p))))
  have h1B_out (p : S2BPuncIdx Sel) (y : M) (hy : y ∉ Φ_ch p '' s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p)) :
      Φ_drop p (Φ_exp p (Φ_shift p y)) = y := by
    rw [hShift_out p y hy,
      hExp_out p y (fun ⟨z, hz, hE⟩ => hy ⟨s1bpA3Lhi _ z,
        s1bp_Lhi_closedBall_sub_KShiftCore _ (mem_ball_zero_iff.mp hz).le, hE⟩),
      hDrop_out p y (fun ⟨w, hw, hE⟩ => hy ⟨w, s1bp_Kdrop_sub_KShiftCore _ hw, hE⟩)]
  have hExp_prop (p : S2BPuncIdx Sel) :=
    s1bp_a3_exp_prop (hΦch_inj p) (hFhi_props p).2.2.2 (hExp_out p)
      (fun z hz => let ⟨c, hc0, hB, hE, _⟩ := hExp_rad p z hz; ⟨c, hc0, hB, hE⟩)
  let S_1P (p : S2BPuncIdx Sel) : Set M := S_pre p ∪ Φ_ch p '' s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p)
  have hS1_cl (p : S2BPuncIdx Sel) : IsClosed (S_1P p) :=
    (hSpre_cl p).union (((s1bp_isCompact_KShiftCore _).image_of_continuousOn
      ((hΦch_cd p).continuousOn.mono ((s1bp_KShiftCore_sub_KShiftTall _).trans (s1bp_KShiftTall_sub_Usub (hc1_bd p))))).isClosed)
  have hS1_clean (p : S2BPuncIdx Sel) : Disjoint (S_1P p) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (hSpre_cleanK p).union_left ((hΦch_cleanK p).mono_left
      (Set.image_mono ((s1bp_KShiftCore_sub_KShiftTall _).trans (s1bp_KShiftTall_sub_Usub (hc1_bd p)))))
  have hS1_bdy (p : S2BPuncIdx Sel) : Disjoint (S_1P p) (Set.range (extra05E_sub25_parBdry p.1).map) :=
    (hSpre_bdy p).union_left ((hCh_bdy p).mono_left (Set.image_mono (s1bp_KShiftCore_sub_KShiftTall _)))
  have hS1_fix (p : S2BPuncIdx Sel) (y : M) (hy : y ∉ S_1P p) : Φ_1P p y = y := by
    change Φ_drop p (Φ_exp p (Φ_shift p (Φ_flat p (Φ_pre p y)))) = y
    rw [hSpre_fix p y (fun h => hy (Or.inl h)),
      hFlat_out p y (fun ⟨z, hz, hE⟩ => hy (Or.inr ⟨s1bpA3Lhi _ z,
        s1bp_Lhi_closedBall_sub_KShiftCore _ ((mem_ball_zero_iff.mp hz).le.trans (by norm_num)), hE⟩)),
      h1B_out p y (fun h => hy (Or.inr h))]
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let k_exp (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : ℝ := k_p (pOf x i)
  have hk_sm (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      k_exp x i * (3 / 80 : ℝ) < a x i / 2 := by
    have h1 := (hkp_sm (pOf x i)).trans_le (min_le_right _ _)
    have hEq : aP (pOf x i) = a x i := by dsimp only [aP, xOf, iOf, pOf]; simp
    change k_p (pOf x i) * (3 / 80 + 1 / 8192 : ℝ) < aP (pOf x i) / 2 at h1
    rw [hEq] at h1; nlinarith [hkp0 (pOf x i)]
  have hOne (x : SwFinalGroupFPosIdx Sel) :=
    swFinalGroupA0_source_local_fullFrame_push_selfHitSafe (G.C x.1)
      (fun i => (swFinalGroupF_puncEquiv Sel x i).1.1) (a x) (ha0 x)
      (fun i u' hu => mem_ball_zero_iff.mpr (by
        have htri := norm_add_le (u' - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
        rw [sub_add_cancel] at htri; rw [Metric.mem_ball, dist_eq_norm] at hu; linarith [ha_R x i, (hR x).2.2]))
      (ha_sep x) (fun i => S_1P (pOf x i)) (fun i => Φ_1P (pOf x i))
      (fun i => hS1_cl (pOf x i)) (fun i => hS1_clean (pOf x i))
      (fun i => hS1_fix (pOf x i))
      (fun i u' hlo hhi hmem => hAnn_1 x i u' hlo hhi
        (hmem.elim Or.inl fun h => Or.inr (Set.image_mono (s1bp_KShiftCore_sub_KShiftTall _) h)))
      (fun i u' hu hmem => by
        have hlt1 : ‖u'.1‖ < 1 := by
          have htri := norm_add_le (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
          rw [sub_add_cancel] at htri; linarith [ha_R x i, (hR x).2.2, ha0 x i]
        have hfix_b : Φ_1P (pOf x i) (Φ_1P (pOf x i) ((G.C x.1).disc.core u')) =
            Φ_1P (pOf x i) ((G.C x.1).disc.core u') :=
          hS1_fix (pOf x i) _ (Set.disjoint_right.mp (hS1_bdy (pOf x i)) hmem)
        exact Set.disjoint_left.mp (G.C x.1).open_disj_bdy
          ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, rfl⟩
          ((Φ_1P (pOf x i)).toHomeomorph.injective hfix_b ▸ hmem))
      (fun i => k_exp x i / 8192) (fun i => div_pos (hkp0 (pOf x i)) (by norm_num))
  choose D_1 ρ_1 _ hρ1 _ hD1_fr_in _ hD1_core_in hD1_core_out hD1_fr_far _ using hOne
  let scale (p : S2BPuncIdx Sel) : ℝ := ρ_1 (xOf p) (iOf p) / k_exp (xOf p) (iOf p)
  have hscale_bd (p : S2BPuncIdx Sel) : 0 < scale p ∧ scale p ≤ 1 / 8192 :=
    ⟨div_pos (hρ1 (xOf p) (iOf p)).1 (hkp0 (pOf (xOf p) (iOf p))),
      (div_le_iff₀ (hkp0 (pOf (xOf p) (iOf p)))).mpr (by linarith [(hρ1 (xOf p) (iOf p)).2.2])⟩
  refine ⟨D_1, k_exp, Φ_shift, Φ_exp, Φ_drop, scale,
    fun x i => ⟨hkp0 (pOf x i), hkp1 (pOf x i), hk_sm x i⟩,
    hscale_bd, h1B_out, ?_, hD1_core_in, hD1_core_out, ?_, ?_, ?_⟩
  · intro p w hwU
    obtain ⟨w₁, hw₁U, hE₁, h11, h12, h13, _, _, _⟩ := hShift_prop p w hwU
    obtain ⟨w₂, hw₂U, hE₂, hax₂, _, _⟩ := hExp_prop p w₁ hw₁U
    obtain ⟨w₃, hw₃U, hE₃, _, h31, h33, _, _⟩ := hDrop_prop p w₂ hw₂U
    refine ⟨w₃, hw₃U, by rw [hE₁, hE₂, hE₃], by rw [h31, h33, hax₂, h11, h13], ?_, ?_⟩
    · intro hw2_le
      have hw₂_le : w₂ 2 ≤ 45 / 32 := by
        by_contra hgt; push Not at hgt
        obtain ⟨w₂', _, hE₂', _, _, hfix₂⟩ := hExp_prop p w₂ hw₂U
        rw [hfix₂ (Or.inr (by linarith))] at hE₂'
        have h12_eq := hΦch_inj p hw₁U hw₂U ((Φ_exp p).toHomeomorph.injective (hE₂.trans hE₂'.symm))
        linarith [congrArg (fun v : Euc4 => v 2) h12_eq]
      by_contra hgt; push Not at hgt
      obtain ⟨w₃', _, hE₃', _, _, _, _, hfix₃⟩ := hDrop_prop p w₃ hw₃U
      rw [hfix₃ (Or.inr (by linarith))] at hE₃'
      have h23_eq := hΦch_inj p hw₂U hw₃U ((Φ_drop p).toHomeomorph.injective (hE₃.trans hE₃'.symm))
      linarith [congrArg (fun v : Euc4 => v 2) h23_eq]
    · intro hw3_le
      obtain ⟨w₃', _, hE₃', _, _, _, _, hfix₃⟩ := hDrop_prop p w₃ hw₃U
      rw [hfix₃ (Or.inl hw3_le)] at hE₃'
      have h23_eq : w₂ = w₃ := hΦch_inj p hw₂U hw₃U ((Φ_drop p).toHomeomorph.injective (hE₃.trans hE₃'.symm))
      obtain ⟨w₂', _, hE₂', _, _, hfix₂⟩ := hExp_prop p w₂ hw₂U
      rw [hfix₂ (Or.inl (h23_eq ▸ hw3_le))] at hE₂'
      have h12_eq : w₁ = w₂ := hΦch_inj p hw₁U hw₂U ((Φ_exp p).toHomeomorph.injective (hE₂.trans hE₂'.symm))
      exact ⟨by rw [← h23_eq, ← h12_eq, h11], by rw [← h23_eq, ← h12_eq, h12], by rw [← h23_eq, ← h12_eq, h13]⟩
  · intro x p_h hcol
    refine hD1_fr_far x p_h fun i => ?_
    have htri := norm_add_le (p_h.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
    rw [sub_add_cancel] at htri; linarith [ha_R x i, (hR x).2.1]
  · intro x i u_loc v hu_loc p s_u s_sig
    have hk0 : 0 < k_exp x i := hkp0 p
    have hdist : ‖(p.2.1.1 + k_exp x i • u_loc) - p.2.1.1‖ < a x i := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk0.le]; nlinarith [hk_sm x i, ha0 x i]
    have hu_in : p.2.1.1 + k_exp x i • u_loc ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le p.2.1.1 (k_exp x i • u_loc)
      rw [norm_smul, Real.norm_of_nonneg hk0.le] at htri; nlinarith [ha_R x i, (hR x).2.2, hk_sm x i, ha0 x i, hu_loc, hk0]
    let pH : StandardHandle := (⟨p.2.1.1 + k_exp x i • u_loc, hu_in⟩, v)
    change (D_1 x).disc.extMap (handleToEuc4 pH) = _
    rw [(D_1 x).disc.extMap_eq, hD1_fr_in x i pH hdist]
    have hρ_eq : ρ_1 x i = k_exp x i * scale p := by
      have hsc : scale p = ρ_1 x i / k_exp x i := by dsimp only [scale, xOf, iOf, p, pOf]; simp
      rw [hsc]; field_simp [hk0.ne']
    let w_loc : Euc4 := euc2ProdToEuc4 (u_loc, scale p • v.1)
    have hw_norm : ‖w_loc‖ ≤ 3 / 80 + 1 / 8192 := by
      have hsq : ‖w_loc‖ ^ 2 = ‖u_loc‖ ^ 2 + ‖scale p • v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]; simp [w_loc, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      have hv1 : ‖scale p • v.1‖ ≤ 1 / 8192 := by
        rw [norm_smul, Real.norm_of_nonneg (hscale_bd p).1.le]
        exact (mul_le_of_le_one_right (hscale_bd p).1.le (mem_closedBall_zero_iff.mp v.2)).trans (hscale_bd p).2
      nlinarith [norm_nonneg w_loc, norm_nonneg u_loc, norm_nonneg (scale p • v.1)]
    have hkw_lt : ‖k_exp x i • w_loc‖ < d_germ p := by
      rw [norm_smul, Real.norm_of_nonneg hk0.le]
      have h1 := (mul_le_mul_of_nonneg_left hw_norm hk0.le).trans_lt ((hkp_sm p).trans_le (min_le_left _ _))
      linarith [(hr_lt p).trans_le (min_le_left _ _), hr0 p]
    have harg : euc2ProdToEuc4 (pH.1.1, ρ_1 x i • pH.2.1) = euc2ProdToEuc4 (p.2.1.1, 0) + k_exp x i • w_loc := by
      ext k; fin_cases k <;> simp [pH, p, w_loc, hρ_eq, euc2ProdToEuc4, mul_assoc]
    change Φ_drop p (Φ_exp p (Φ_shift p (((Φ_pre p).trans (Φ_flat p))
      ((G.C p.1).disc.extMap (euc2ProdToEuc4 (pH.1.1, ρ_1 x i • pH.2.1)))))) = _
    rw [harg, hFlat_germ p (k_exp x i • w_loc) (mem_ball_zero_iff.mpr hkw_lt)]
    exact s1bp_a3_germ_eval (hkp0 p) (hscale_bd p) ((hr_lt p).trans_le (min_le_right _ _)) (hFhi_props p).2.2.2
      (fun w hwU => let ⟨w', hw'U, hE, _, _, _, hfix, _, _⟩ := hShift_prop p w hwU; ⟨w', hw'U, hE, hfix⟩)
      (hExp_eq p) (hDrop_shift p) hu_loc ((hkp_sm p).trans_le (min_le_left _ _))
  · intro x i u' p c₁ hu_ge w hwU hw0 hw2_lt hw17 hwSig hwPush hEq
    by_cases hu_in : ‖u'.1 - p.2.1.1‖ < a x i
    · have hEq' := (hD1_core_in x i u' hu_in).symm.trans hEq
      exact s1bp_a3_away_disj_push_inner (hc1_bd p) (hkp0 p) (hd0 p).2 (hΦch_inj p) (hFhi_props p).2.2.2
        (h1B_out p) (hShift_prop p) (hExp_eq p) (hExp_rad p) (hExp_prop p) (hDrop_prop p) hu_ge
        (fun hu_g => by
          let s_u : ℝ := if τ_u p then -1 else 1
          have hsu_abs : |s_u| = 1 := by dsimp only [s_u]; split_ifs <;> norm_num
          let z0 : Euc4 := euc2ProdToEuc4 (u'.1 - p.2.1.1, 0)
          let z_u : Euc4 := WithLp.toLp 2 ![s_u * z0 0, z0 1, 0, 0]
          have hz0_norm : ‖z0‖ = ‖u'.1 - p.2.1.1‖ := by
            have hsq : ‖z0‖ ^ 2 = ‖u'.1 - p.2.1.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [z0, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg z0, norm_nonneg (u'.1 - p.2.1.1)]
          have hzu_norm : ‖z_u‖ = ‖u'.1 - p.2.1.1‖ := by
            have hsq : ‖z_u‖ ^ 2 = ‖z0‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
              simp [z_u, z0, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs, mul_pow,
                show s_u ^ 2 = 1 by rw [← sq_abs, hsu_abs]; norm_num]
            nlinarith [norm_nonneg z_u, norm_nonneg z0, hz0_norm]
          refine ⟨z_u, rfl, rfl, hzu_norm, ?_⟩
          have hcore : (G.C x.1).disc.core u' = (G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z0) := by
            rw [show euc2ProdToEuc4 (p.2.1.1, 0) + z0 = handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩) by
              ext k; fin_cases k <;> simp [z0, euc2ProdToEuc4, handleToEuc4]]
            exact ((G.C x.1).disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          rw [hcore]
          change ((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z0)) = _
          rw [hFlat_germ p z0 (mem_ball_zero_iff.mpr (hz0_norm.trans_lt hu_g))]
          have hzu_e : WithLp.toLp 2 ![s_u * z0 0, z0 1, z0 2, z0 3] =
              euc2ProdToEuc4 (WithLp.toLp 2 ![s_u * z0 0, z0 1], 0) := by
            ext k; fin_cases k <;> simp [z0, euc2ProdToEuc4, mkEuc4]
          congr 2; rw [hzu_e, s1bp_normalFlip_euc2Prod, map_zero]
          ext k; fin_cases k <;> simp [z_u, euc2ProdToEuc4, mkEuc4])
        (fun hu_g w0 hw0C hy0 => by
          have hax := hAxis_ge p u'.1 (by simpa [aP, xOf, iOf, p, pOf, Metric.mem_closedBall, dist_eq_norm] using hu_in.le) hu_g w0 hw0C
          have hcl : clampD2 u'.1 = u' := by simp [clampD2, mem_closedBall_zero_iff.mp u'.2]
          exact hax (by change Φ_flat p (Φ_pre p ((G.C p.1).disc.core (clampD2 u'.1))) = Φ_ch p w0; rw [hcl]; exact hy0))
        (fun hu_g w0 hw0U hy0 hcond => hD0_small_on_core x i u' hu_g hu_in.le w0 hw0U hy0 hcond)
        hwU hw0 hw2_lt hw17 hwSig hwPush hEq'
    · push Not at hu_in
      by_cases hother : ∃ j : Fin (swFinalGroupF_n Sel x), ‖u'.1 - (swFinalGroupF_puncEquiv Sel x j).1.1‖ < a x j
      · obtain ⟨j, hj_lt⟩ := hother
        have hji : j ≠ i := fun h => by subst h; linarith
        have hp_ne : pOf x j ≠ p := fun h => hji (((swFinalGroupF_puncEquiv Sel x).injective
          (Subtype.ext (by simpa [pOf, p] using congrArg (fun q : S2BPuncIdx Sel => q.2.1) h))))
        have hEq' := (hD1_core_in x j u' hj_lt).symm.trans hEq
        by_cases hInS : (G.C x.1).disc.core u' ∈ S_1P (pOf x j)
        · have hMapS : Φ_1P (pOf x j) ((G.C x.1).disc.core u') ∈ S_1P (pOf x j) := by
            by_contra hnot
            exact hnot (((Φ_1P (pOf x j)).toHomeomorph.injective (hS1_fix (pOf x j) _ hnot)).symm ▸ hInS)
          rw [hEq'] at hMapS
          rcases hMapS with hpre | ⟨w', hw'T, hEw'⟩
          · exact Set.disjoint_left.mp (hSpre_disj_otherCh (pOf x j) p hp_ne) hpre ⟨w, hwU, rfl⟩
          · exact Set.disjoint_left.mp (hΦch_pw hp_ne)
              ⟨w', s1bp_KShiftTall_sub_Usub (hc1_bd _) (s1bp_KShiftCore_sub_KShiftTall _ hw'T), hEw'⟩ ⟨w, hwU, rfl⟩
        · exact hCore_out_clear x i u' hu_in w hwU hw0 hw2_lt hw17 hwSig hwPush
            ((hS1_fix (pOf x j) ((G.C x.1).disc.core u') hInS).symm.trans hEq')
      · push Not at hother
        exact hCore_out_clear x i u' hu_in w hwU hw0 hw2_lt hw17 hwSig hwPush
          ((hD1_core_out x u' hother).symm.trans hEq)

end Stage1PosW0HiExpandDrop

#print axioms Poincare4DModern.Core.swFinal99B_step1_stage1_posW0_hiExpand_drop_allPosBranches

end Poincare4DModern.Core
