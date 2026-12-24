/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Endgame Step 1 Pre-Slide Route Master: 2-Stage Core-Invariant Spiral+Radial Routing -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreRouteB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Master 2-stage core-invariant spiral+radial routing `Φ_ch ≫ Φ_sp1 ≫ Φ_sp2`. -/
theorem s1pr_simultaneous_2stage_spiralRadial_slides_coreInv
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max ε : S2BPuncIdx Sel → ℝ}
    {Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    {s_ring α_ring t_p : S2BPuncIdx Sel → ℝ}
    (hd : ∀ i, ‖d i‖ = 1) (ht0 : ∀ p, 0 < t_max p) (hε0 : ∀ p, 0 < ε p)
    (haxis : ∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))
    (hinj : ∀ p, Set.InjOn ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv)
      (Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    (hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel =>
      ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    (hs_ring : ∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
      ‖(Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1‖ =
        G.r_col (Sel.partner p.1 p.2).1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p),
        ‖(Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1‖ <
          G.r_col (Sel.partner p.1 p.2).1))
    (hα_ring : ∀ p, 0 ≤ α_ring p ∧ α_ring p < 2 * Real.pi ∧
      G.r_col (Sel.partner p.1 p.2).1 • rotAngle2D (α_ring p) torusBaseE0 =
        (Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1)
    (hmono : ∀ p q : S2BPuncIdx Sel, p ≠ q → (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 →
      α_ring p ≠ α_ring q ∧ (α_ring p < α_ring q ↔ t_p p < t_p q) ∧ |t_p p - t_p q| < 2 * Real.pi)
    (r_turn r_self_min : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1)
    (hr_self_min : ∀ i, r_self_min i < G.r_col i)
    (r_strip : S2BPuncIdx Sel → ℝ) (hr_strip : ∀ p, 0 < r_strip p)
    (r_far : S2BPuncIdx Sel → ℝ)
    (hr_far : ∀ p, 0 < r_far p ∧ ‖p.2.1.1‖ + r_far p < G.r_col p.1 ∧
      ((Sel.partner p.1 p.2).1 = p.1 → r_far p ≤ ‖(Sel.partner p.1 p.2).2.1 - p.2.1.1‖))
    (Z_extra : S2BPuncIdx Sel → Set M) (hZ_cl : ∀ p, IsClosed (Z_extra p))
    (hZ_ch : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
      (G.C (Sel.partner p.1 p.2).1).disc.extMap
        (euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0)) ∉ Z_extra p)
    (hZ_sp1 : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (G.C (Sel.partner p.1 p.2).1).disc.extMap (euc2ProdToEuc4
        ((G.r_col (Sel.partner p.1 p.2).1 + s * (r_turn (Sel.partner p.1 p.2).1 - G.r_col (Sel.partner p.1 p.2).1)) •
          rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0, 0)) ∉ Z_extra p)
    (hZ_ray : ∀ p, ∀ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1,
      (G.C (Sel.partner p.1 p.2).1).disc.extMap (euc2ProdToEuc4 (r' • rotAngle2D (t_p p) torusBaseE0, 0)) ∉ Z_extra p)
    (W_tgt : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_tgt p))
    (hW_mem : ∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, s1pr_rotBase_norm]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, s1pr_rotBase_norm]⟩ ∈ W_tgt p) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ (r_dock r_self : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (S_route : S2BPuncIdx Sel → Set M) (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (δ_loc : S2BPuncIdx Sel → ℝ),
      (∀ i, r_turn i < r_dock i ∧ r_dock i < 1) ∧
      (∀ i, 0 < r_self i ∧ r_self_min i ≤ r_self i ∧ r_self i < G.r_col i) ∧
      (∀ p, IsCompact (S_route p)) ∧
      Pairwise (Disjoint on S_route) ∧
      LocallyFinite S_route ∧
      (∀ p, Disjoint (S_route p) (s2bZopen Qv S1)) ∧
      (∀ p, Disjoint (S_route p) (s2bZcore sep (y p))) ∧
      (∀ p, Disjoint (S_route p) (Z_extra p)) ∧
      (∀ p (x : M), x ∉ S_route p → Φ_route p x = x) ∧
      (∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)) ∧
      (∀ p (x : M), Φ_route p x ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | G.r_col (y p) ≤ ‖q.1‖} →
        x ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | r_self (y p) ≤ ‖q.1‖} ∨
        x ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p),
          dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_strip p}) ∧
      (∀ p, y p ≠ p.1 → ∀ x : M, Φ_route p x ∈ Set.range (G.C (y p)).disc.core →
        x ∈ Set.range (G.C (y p)).disc.core) ∧
      (∀ p, y p = p.1 → ∀ x : M,
        Φ_route p x ∈ (G.C p.1).disc.core '' {q : ClosedD2 | r_far p ≤ ‖q.1 - p.2.1.1‖} →
        (∃ q : ClosedD2, 0 < ‖q.1 - p.2.1.1‖ ∧ ‖q.1 - p.2.1.1‖ < r_far p ∧ Φ_route p x = (G.C p.1).disc.core q) ∨
        x ∈ (G.C p.1).disc.core '' {q : ClosedD2 | r_far p ≤ ‖q.1 - p.2.1.1‖} ∨
        x ∈ (G.C p.1).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p),
          dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_strip p}) ∧
      (∀ p, 0 < δ_loc p) ∧
      (∀ p (w : Euc 2), ‖w‖ ≤ δ_loc p →
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) =
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) ∈ W_tgt p) := by
  classical
  intro y v₀
  obtain ⟨r_self, hrself_bd, hrself_inj⟩ := s1pr_exists_rSelf_strict_lt_rCol G Sel r_self_min hr_self_min
  obtain ⟨r_dock, V_sep, V_lf, hrd_bd, hdock_in_W, hVsep_open, hVsep_pw,
    hVlf_open, hVlf_sub, hVlf_lf, hKch_sep, hKsp1_sep, hKsp2_sep⟩ :=
    s1pr_3seg_curves_voronoi_rooms G Sel hε0 haxis hpw hs_ring hα_ring hmono r_turn hr_turn W_tgt hW_open hW_mem
  have hrcol_pos (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : 0 < G.r_col i := by linarith [(G.hr_col i).1]
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let chU (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 := (v₀ p).1 + (s * t_max p) • d (y p)
  have hch_le (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : ‖chU p s‖ ≤ G.r_col (y p) := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hs_ring p).2.2.1.le
    · exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : IsClosed (s2bZcore sep i) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 i.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  let V_sp (p : S2BPuncIdx Sel) : Set M :=
    V_sep p ∩ V_lf (y p) ∩ (s2bZopen Qv S1)ᶜ ∩ (s2bZcore sep (y p))ᶜ ∩ (Z_extra p)ᶜ
  have hVsp_open (p : S2BPuncIdx Sel) : IsOpen (V_sp p) :=
    ((((hVsep_open p).inter (hVlf_open (y p))).inter hZopen_cl.isOpen_compl).inter
      (hZcore_cl (y p)).isOpen_compl).inter (hZ_cl p).isOpen_compl
  have hOne : ∀ p : S2BPuncIdx Sel,
      ∃ (B_ch B_sp1 B_sp2 : Set M) (Φ_ch Φ_sp1 Φ_sp2 : SmoothDiffeo4D M) (δ_p : ℝ),
        IsCompact B_ch ∧ IsCompact B_sp1 ∧ IsCompact B_sp2 ∧
        B_ch ⊆ V_sp p ∧ B_sp1 ⊆ V_sp p ∧ B_sp2 ⊆ V_sp p ∧
        (∀ x, x ∉ B_ch → Φ_ch x = x) ∧ MapsTo Φ_ch B_ch B_ch ∧
        (∀ x, x ∉ B_sp1 → Φ_sp1 x = x) ∧ MapsTo Φ_sp1 B_sp1 B_sp1 ∧
        (∀ x, x ∉ B_sp2 → Φ_sp2 x = x) ∧ MapsTo Φ_sp2 B_sp2 B_sp2 ∧
        (∀ x, Φ_sp2 (Φ_sp1 (Φ_ch x)) ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | G.r_col (y p) ≤ ‖q.1‖} →
          x ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | r_self (y p) ≤ ‖q.1‖} ∨
          x ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p), dist q.1 (chU p s) < r_strip p}) ∧
        (y p ≠ p.1 → ∀ x, Φ_sp2 (Φ_sp1 (Φ_ch x)) ∈ Set.range (G.C (y p)).disc.core →
          x ∈ Set.range (G.C (y p)).disc.core) ∧
        (y p = p.1 → ∀ x,
          Φ_sp2 (Φ_sp1 (Φ_ch x)) ∈ (G.C p.1).disc.core '' {q : ClosedD2 | r_far p ≤ ‖q.1 - p.2.1.1‖} →
          (∃ q : ClosedD2, 0 < ‖q.1 - p.2.1.1‖ ∧ ‖q.1 - p.2.1.1‖ < r_far p ∧
            Φ_sp2 (Φ_sp1 (Φ_ch x)) = (G.C p.1).disc.core q) ∨
          x ∈ (G.C p.1).disc.core '' {q : ClosedD2 | r_far p ≤ ‖q.1 - p.2.1.1‖} ∨
          x ∈ (G.C p.1).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p), dist q.1 (chU p s) < r_strip p}) ∧
        0 < δ_p ∧
        (∀ w : Euc 2, ‖w‖ ≤ δ_p →
          Φ_sp2 (Φ_sp1 (Φ_ch ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))))) =
            (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∈ W_tgt p) := by
    intro p
    have hKch_V : ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) ∈ V_sp p := fun s hs => by
      let pt : ClosedD2 := ⟨chU p s, mem_closedBall_zero_iff.mpr ((hch_le p s hs).trans (G.hr_col (y p)).2.le)⟩
      have hc : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) = (G.C (y p)).disc.core pt :=
        (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨⟨⟨⟨hKch_sep p s hs,
        hVlf_sub (y p) ((G.C (y p)).disc.range_core_subset ⟨pt, hc.symm⟩)⟩, ?_⟩, ?_⟩, hZ_ch p s hs⟩
      · rw [hc]; exact G.open_disj (y p) pt (mem_ball_zero_iff.mpr ((hch_le p s hs).trans_lt (G.hr_col (y p)).2))
      · rw [hc]; exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨pt, rfl⟩
    have hKch_inj : Set.InjOn (fun s => (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0))) (Set.Icc 0 (s_ring p)) :=
      fun s₁ hs₁ s₂ hs₂ hEq => by
        have h1 : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s₁, 0)) = Φ_tube p (WithLp.toLp 2 ![s₁, 0, 0, 0]) := by
          dsimp only [Φ_tube, Function.comp_def]; rw [haxis p s₁]
        have h2 : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s₂, 0)) = Φ_tube p (WithLp.toLp 2 ![s₂, 0, 0, 0]) := by
          dsimp only [Φ_tube, Function.comp_def]; rw [haxis p s₂]
        dsimp only at hEq; rw [h1, h2] at hEq
        have := hinj p
          (Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs₁.1, hs₁.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩)
          (Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs₂.1, hs₂.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩) hEq
        exact congrArg (fun z : Euc4 => z 0) this
    let r_self_p : ℝ := if y p = p.1 then r_self (y p) else 0
    have hrself_p_le : r_self_p ≤ r_self (y p) := by
      dsimp only [r_self_p]; split_ifs; exact le_rfl; exact (hrself_bd (y p)).1.le
    have hdisj_other (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p))
        (pt : ClosedD2) (hpt_eq : pt.1 = chU p s) (w : ClosedD2) (hwP : w ∈ Sel.P (y p))
        (hne_p : y p = p.1 → w ≠ p.2.1) (hwEq : (G.C (y p)).disc.core w = (G.C (y p)).disc.core pt) : False := by
      let q_idx : S2BPuncIdx Sel := ⟨y p, ⟨w, hwP⟩⟩
      have hqp : q_idx ≠ p := fun h => hne_p (congrArg Sigma.fst h) (congrArg (fun a : S2BPuncIdx Sel => a.2.1) h)
      have hmem_q : (G.C (y p)).disc.core w ∈ Φ_tube q_idx '' Metric.thickening (ε q_idx) K_seg :=
        ⟨WithLp.toLp 2 ![0, 0, 0, 0],
          Metric.self_subset_thickening (hε0 q_idx) K_seg ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩,
          by dsimp only [Φ_tube, Function.comp_def]; rw [haxis q_idx 0, zero_mul, zero_smul, add_zero]
             exact ((G.C (y q_idx)).disc.extMap_eq (v₀ q_idx, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
               (Sel.partner_hit (y p) ⟨w, hwP⟩).symm⟩
      have hmem_p : (G.C (y p)).disc.core pt ∈ Φ_tube p '' Metric.thickening (ε p) K_seg :=
        ⟨WithLp.toLp 2 ![s, 0, 0, 0],
          Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩,
          by dsimp only [Φ_tube, Function.comp_def]; rw [haxis p s]
             change (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) = _
             rw [← hpt_eq]; exact (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)⟩
      exact Set.disjoint_left.mp (hpw hqp) hmem_q (hwEq ▸ hmem_p)
    have hself_p : ∀ q : ClosedD2, ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        q.1 ≠ chU p s → (G.C (y p)).disc.core q = (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) →
        ‖q.1‖ < r_self_p := by
      intro q s hs hne1 hEq
      let pt : ClosedD2 := ⟨chU p s, mem_closedBall_zero_iff.mpr ((hch_le p s hs).trans (G.hr_col (y p)).2.le)⟩
      have hEqc : (G.C (y p)).disc.core q = (G.C (y p)).disc.core pt :=
        hEq.trans ((G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩))
      have hne_pt : q ≠ pt := fun h => hne1 (congrArg Subtype.val h)
      dsimp only [r_self_p]; split_ifs with hyeq
      · exact (hrself_inj (y p) q pt hne_pt hEqc).1
      · exfalso
        by_cases hq : q ∈ Sel.P (y p)
        · exact hdisj_other s hs pt rfl q hq (fun h => (hyeq h).elim) hEqc
        · by_cases hpt : pt ∈ Sel.P (y p)
          · exact hdisj_other s hs pt rfl pt hpt (fun h => (hyeq h).elim) rfl
          · exact Sel.self_inj_off_P (y p) q pt hq hpt hne_pt hEqc
    let K_far : Set ClosedD2 := if y p = p.1 then {q : ClosedD2 | r_far p ≤ ‖q.1 - p.2.1.1‖} else Set.univ
    have hKfar_cl : IsClosed K_far := by
      dsimp only [K_far]; split_ifs
      · exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      · exact isClosed_univ
    have hKfar_self : ∀ q ∈ K_far, ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        q.1 ≠ chU p s → (G.C (y p)).disc.core q ≠ (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) := by
      intro q hq s hs hne1 hEq
      let pt : ClosedD2 := ⟨chU p s, mem_closedBall_zero_iff.mpr ((hch_le p s hs).trans (G.hr_col (y p)).2.le)⟩
      have hEqc : (G.C (y p)).disc.core q = (G.C (y p)).disc.core pt :=
        hEq.trans ((G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩))
      have hne_pt : q ≠ pt := fun h => hne1 (congrArg Subtype.val h)
      by_cases hqP : q ∈ Sel.P (y p)
      · exact hdisj_other s hs pt rfl q hqP (fun hS hqp => by
          dsimp only [K_far] at hq; simp only [hS, ↓reduceIte] at hq
          have : r_far p ≤ ‖q.1 - p.2.1.1‖ := hq; rw [hqp, sub_self, norm_zero] at this; linarith [(hr_far p).1]) hEqc
      · by_cases hptP : pt ∈ Sel.P (y p)
        · by_cases hS : y p = p.1
          · by_cases hpt_p : pt = p.2.1
            · have h0 : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) =
                  (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p 0, 0)) := by
                have hc1 : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0)) = (G.C (y p)).disc.core pt :=
                  (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
                have hc0 : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p 0, 0)) = (G.C (y p)).disc.core (v₀ p) := by
                  simp only [chU, zero_mul, zero_smul, add_zero]; exact (G.C (y p)).disc.extMap_eq (v₀ p, ⟨0, mem_closedBall_self zero_le_one⟩)
                rw [hc1, hc0, hpt_p]; conv_lhs => rw [hS]; exact Sel.partner_hit p.1 p.2
              have hs0 : s = 0 := hKch_inj hs ⟨le_rfl, (hs_ring p).1.le⟩ h0
              have hv_eq : p.2.1 = v₀ p := Subtype.ext (by have h1 : pt.1 = chU p s := rfl; rw [hpt_p, hs0] at h1; simpa [chU] using h1)
              have hnot : v₀ p ∉ Sel.P (y p) := Sel.partner_not_P p.1 p.2
              rw [← hv_eq, hS] at hnot; exact hnot p.2.2
            · exact hdisj_other s hs pt rfl pt hptP (fun _ => hpt_p) rfl
          · exact hdisj_other s hs pt rfl pt hptP (fun h => (hS h).elim) rfl
        · exact Sel.self_inj_off_P (y p) q pt hqP hptP hne_pt hEqc
    obtain ⟨r_ch_b, Φ_ch, hrch0, hBch_cpt, hBch_sub, hΦch_out, hΦch_map, hΦch_inv, hΦch_far, hΦch_act⟩ :=
      s1pr_chord_slide_coreInv (G.C (y p)) (hd (y p)) (ht0 p) (hs_ring p).1 ⟨hrcol_pos (y p), (G.hr_col (y p)).2⟩
        ⟨by dsimp only [r_self_p]; split_ifs; exact (hrself_bd (y p)).1.le; exact le_rfl,
         hrself_p_le.trans (hrself_bd (y p)).2.2.le⟩ (hch_le p) hself_p (hVsp_open p)
        hKch_V hKch_inj (hr_strip p) hKfar_cl hKfar_self
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let K_ball_p : Set M := (G.C p.1).disc.core '' {q : ClosedD2 | ‖q.1 - p.2.1.1‖ ≤ r_far p}
    have hKball_cl : IsClosed K_ball_p :=
      ((isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
        (G.C p.1).disc.core.continuous).isClosed
    let V_sp_col : Set M := V_sp p ∩ K_ball_pᶜ
    have hVsp_col_open : IsOpen V_sp_col := (hVsp_open p).inter hKball_cl.isOpen_compl
    have hcol_not_Kball (pt : ClosedD2) (hge : G.r_col (y p) ≤ ‖pt.1‖) : (G.C (y p)).disc.core pt ∉ K_ball_p := by
      rintro ⟨q, hq_le, hqEq⟩
      have hq_lt : ‖q.1‖ < G.r_col p.1 := by
        have hq_le' : ‖q.1 - p.2.1.1‖ ≤ r_far p := hq_le
        have htri := norm_add_le (q.1 - p.2.1.1) p.2.1.1; rw [sub_add_cancel] at htri
        linarith [(hr_far p).2.1]
      by_cases hS : y p = p.1
      · have hne : pt ≠ q := fun h => by subst h; rw [hS] at hge; linarith
        have := (G.hit_lt_rcol_self (y p) pt q hne (by rw [← hS] at hqEq; exact hqEq.symm)).1; linarith
      · linarith [(G.hit_lt_rcol_pair (y p) p.1 hS pt q hqEq.symm).1]
    have hKsp1_V : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p))) •
          rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0, 0)) ∈ V_sp_col := fun s hs => by
      have hn : ‖(G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p))) •
          rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0‖ =
          G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p)) := by
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hrcol_pos (y p), (hr_turn (y p)).1, hs.1]), s1pr_rotBase_norm, mul_one]
      let pt : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by rw [hn]; nlinarith [(hr_turn (y p)).1, (hr_turn (y p)).2, hs.2])⟩
      have hc : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (pt.1, 0)) = (G.C (y p)).disc.core pt :=
        (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨⟨⟨⟨⟨hKsp1_sep p s hs,
        hVlf_sub (y p) ((G.C (y p)).disc.range_core_subset ⟨pt, hc.symm⟩)⟩, ?_⟩, ?_⟩, hZ_sp1 p s hs⟩, ?_⟩
      · rw [hc]; exact G.open_disj (y p) pt (mem_ball_zero_iff.mpr (by rw [hn]; nlinarith [(hr_turn (y p)).1, (hr_turn (y p)).2, hs.2]))
      · rw [hc]; exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨pt, rfl⟩
      · rw [hc]; exact hcol_not_Kball pt (by change G.r_col (y p) ≤ ‖_‖; rw [hn]; nlinarith [(hr_turn (y p)).1, hs.1])
    obtain ⟨r_sp1_b, Φ_sp1, hrsp10, hBsp1_cpt, hBsp1_sub_col, hΦsp1_out, hΦsp1_map, hΦsp1_core, hΦsp1_inv, hΦsp1_act⟩ :=
      s1pr_collar_spiral_slide_coreInv (G.C (y p)) (hrcol_pos (y p)) le_rfl (hr_turn (y p)).1 (hr_turn (y p)).2
        (G.hit_lt_rcol_self (y p)) hVsp_col_open hKsp1_V (hrself_bd (y p)).2.2
    have hKsp2_V : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((r_turn (y p) + s * (r_dock (y p) - r_turn (y p))) •
          rotAngle2D (t_p p + s * (t_p p - t_p p)) torusBaseE0, 0)) ∈ V_sp_col := fun s hs => by
      have heq : t_p p + s * (t_p p - t_p p) = t_p p := by ring
      rw [heq]
      have hn : ‖(r_turn (y p) + s * (r_dock (y p) - r_turn (y p))) • rotAngle2D (t_p p) torusBaseE0‖ =
          r_turn (y p) + s * (r_dock (y p) - r_turn (y p)) := by
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hrcol_pos (y p), (hr_turn (y p)).1, (hrd_bd (y p)).1, hs.1]),
          s1pr_rotBase_norm, mul_one]
      let pt : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by rw [hn]; nlinarith [(hrd_bd (y p)).1, (hrd_bd (y p)).2, hs.2])⟩
      have hc : (G.C (y p)).disc.extMap (euc2ProdToEuc4 (pt.1, 0)) = (G.C (y p)).disc.core pt :=
        (G.C (y p)).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨⟨⟨⟨⟨hKsp2_sep p s hs,
        hVlf_sub (y p) ((G.C (y p)).disc.range_core_subset ⟨pt, hc.symm⟩)⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [hc]; exact G.open_disj (y p) pt (mem_ball_zero_iff.mpr (by rw [hn]; nlinarith [(hrd_bd (y p)).1, (hrd_bd (y p)).2, hs.2]))
      · rw [hc]; exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨pt, rfl⟩
      · exact hZ_ray p (r_turn (y p) + s * (r_dock (y p) - r_turn (y p)))
          ⟨by nlinarith [(hrd_bd (y p)).1, hs.1], by nlinarith [(hrd_bd (y p)).1, (hrd_bd (y p)).2, hs.2]⟩
      · rw [hc]; exact hcol_not_Kball pt (by change G.r_col (y p) ≤ ‖_‖; rw [hn]; nlinarith [(hr_turn (y p)).1, (hrd_bd (y p)).1, hs.1])
    obtain ⟨r_sp2_b, Φ_sp2, hrsp20, hBsp2_cpt, hBsp2_sub_col, hΦsp2_out, hΦsp2_map, hΦsp2_core, hΦsp2_inv, hΦsp2_act⟩ :=
      s1pr_collar_spiral_slide_coreInv (G.C (y p)) (hrcol_pos (y p)) (hr_turn (y p)).1.le (hrd_bd (y p)).1 (hrd_bd (y p)).2
        (G.hit_lt_rcol_self (y p)) hVsp_col_open hKsp2_V (hr_turn (y p)).1
    have hBsp1_sub := hBsp1_sub_col.trans Set.inter_subset_left
    have hBsp2_sub := hBsp2_sub_col.trans Set.inter_subset_left
    have hw_c : Continuous (fun w : Euc 2 =>
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w))) :=
      (G.C (y p)).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨δ_w, hδw0, hδw_in⟩ := Metric.isOpen_iff.mp ((hW_open p).preimage hw_c) 0 (hdock_in_W p)
    let δ_p : ℝ := min (min (r_ch_b / 2) (r_sp1_b / 2)) (min (r_sp2_b / 2) (δ_w / 2))
    have hδp0 : 0 < δ_p := lt_min (lt_min (half_pos hrch0) (half_pos hrsp10)) (lt_min (half_pos hrsp20) (half_pos hδw0))
    refine ⟨_, _, _, Φ_ch, Φ_sp1, Φ_sp2, δ_p,
      hBch_cpt, hBsp1_cpt, hBsp2_cpt, hBch_sub, hBsp1_sub, hBsp2_sub,
      hΦch_out, hΦch_map, hΦsp1_out, hΦsp1_map, hΦsp2_out, hΦsp2_map, ?_, ?_, ?_, hδp0, ?_⟩
    · intro x hmem
      have h2 := hΦsp2_inv (Φ_sp1 (Φ_ch x)) (G.r_col (y p)) le_rfl hmem
      have h2' : Φ_sp1 (Φ_ch x) ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | G.r_col (y p) ≤ ‖q.1‖} :=
        h2.elim id (fun ⟨q, hq, he⟩ => ⟨q, hq.1.le, he⟩)
      have h1 := hΦsp1_inv (Φ_ch x) (G.r_col (y p)) le_rfl h2'
      have h1' : Φ_ch x ∈ (G.C (y p)).disc.core '' {q : ClosedD2 | r_self (y p) ≤ ‖q.1‖} :=
        h1.elim (fun ⟨q, hq, he⟩ => ⟨q, (hrself_bd (y p)).2.2.le.trans hq, he⟩) (fun ⟨q, hq, he⟩ => ⟨q, hq.1.le, he⟩)
      exact hΦch_inv x (r_self (y p)) hrself_p_le h1'
    · intro hne x hmem
      have h1 : Φ_ch x ∈ Set.range (G.C (y p)).disc.core := (hΦsp1_core _).mp ((hΦsp2_core _).mp hmem)
      rcases h1 with ⟨q, hq⟩
      have hrp0 : r_self_p = 0 := ite_eq_right_iff.mpr fun h => absurd h hne
      rcases hΦch_inv x 0 hrp0.le ⟨q, norm_nonneg _, hq⟩ with ⟨q', _, hq'⟩ | ⟨q', _, hq'⟩
      · exact ⟨q', hq'⟩
      · exact ⟨q', hq'⟩
    · intro hS x hmem
      have hmem_y : Φ_sp2 (Φ_sp1 (Φ_ch x)) ∈ Set.range (G.C (y p)).disc.core := by
        rcases hmem with ⟨q, _, hq⟩; exact ⟨q, by rw [hS]; exact hq⟩
      obtain ⟨q₃, hq₃⟩ := (hΦsp1_core _).mp ((hΦsp2_core _).mp hmem_y)
      have hq₃' : (G.C p.1).disc.core q₃ = Φ_ch x := by rw [← hS]; exact hq₃
      by_cases hfar : r_far p ≤ ‖q₃.1 - p.2.1.1‖
      · right
        have hch_in : Φ_ch x ∈ (G.C (y p)).disc.core '' K_far :=
          ⟨q₃, by dsimp only [K_far]; simp only [hS, ↓reduceIte]; exact hfar, hq₃⟩
        rcases hΦch_far x hch_in with ⟨q', hq', hq'Eq⟩ | ⟨q', hq', hq'Eq⟩
        · left; dsimp only [K_far] at hq'; simp only [hS, ↓reduceIte] at hq'; exact ⟨q', hq', by rw [← hS]; exact hq'Eq⟩
        · right; exact ⟨q', hq', by rw [← hS]; exact hq'Eq⟩
      · push Not at hfar
        by_cases hpos : 0 < ‖q₃.1 - p.2.1.1‖
        · left
          have hnot1 := fun hm => (hBsp1_sub_col hm).2 ⟨q₃, hfar.le, hq₃'⟩
          have hnot2 := fun hm => (hBsp2_sub_col hm).2 ⟨q₃, hfar.le, hq₃'⟩
          refine ⟨q₃, hpos, hfar, ?_⟩
          rw [hΦsp1_out _ hnot1, hΦsp2_out _ hnot2, hq₃']
        · right
          have hq₃p : q₃ = p.2.1 := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp hpos) (norm_nonneg _))))
          have hch_v0 : (G.C (y p)).disc.core (v₀ p) = Φ_ch x :=
            (Sel.partner_hit p.1 p.2).symm.trans (hq₃p ▸ hq₃')
          have hch_in : Φ_ch x ∈ (G.C (y p)).disc.core '' K_far :=
            ⟨v₀ p, by dsimp only [K_far]; simp only [hS, ↓reduceIte]; exact (hr_far p).2.2 hS, hch_v0⟩
          rcases hΦch_far x hch_in with ⟨q', hq', hq'Eq⟩ | ⟨q', hq', hq'Eq⟩
          · left; dsimp only [K_far] at hq'; simp only [hS, ↓reduceIte] at hq'; exact ⟨q', hq', by rw [← hS]; exact hq'Eq⟩
          · right; exact ⟨q', hq', by rw [← hS]; exact hq'Eq⟩
    · intro w hw
      have hw1 : ‖w‖ ≤ r_ch_b / 2 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hw2 : ‖w‖ ≤ r_sp1_b / 2 := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hw3 : ‖w‖ ≤ r_sp2_b / 2 := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hwW : w ∈ Metric.ball (0 : Euc 2) δ_w := by
        rw [mem_ball_zero_iff]; linarith [hw.trans ((min_le_right _ _).trans (min_le_right _ _))]
      rw [hΦch_act w hw1, ← (hα_ring p).2.2, hΦsp1_act w hw2, hΦsp2_act w hw3]
      exact ⟨rfl, hδw_in hwW⟩
  choose B_ch B_sp1 B_sp2 Φ_ch Φ_sp1 Φ_sp2 δ_loc
    hBch_cpt hBsp1_cpt hBsp2_cpt hBch_sub hBsp1_sub hBsp2_sub
    hΦch_out hΦch_map hΦsp1_out hΦsp1_map hΦsp2_out hΦsp2_map hCoreInv hCoreAll hCoreSelf hδp0 hAct using hOne
  let S_route (p : S2BPuncIdx Sel) : Set M := B_ch p ∪ B_sp1 p ∪ B_sp2 p
  let Φ_route (p : S2BPuncIdx Sel) : SmoothDiffeo4D M := ((Φ_ch p).trans (Φ_sp1 p)).trans (Φ_sp2 p)
  have hS_sub (p : S2BPuncIdx Sel) : S_route p ⊆ V_sp p :=
    Set.union_subset (Set.union_subset (hBch_sub p) (hBsp1_sub p)) (hBsp2_sub p)
  refine ⟨r_dock, r_self, S_route, Φ_route, δ_loc, hrd_bd, hrself_bd,
    fun p => ((hBch_cpt p).union (hBsp1_cpt p)).union (hBsp2_cpt p),
    fun p q hpq => (hVsep_pw hpq).mono ((hS_sub p).trans fun _ h => h.1.1.1.1) ((hS_sub q).trans fun _ h => h.1.1.1.1),
    hVlf_lf.subset fun p => (hS_sub p).trans fun _ h => h.1.1.1.2,
    fun p => Set.disjoint_left.mpr fun _ hm => (hS_sub p hm).1.1.2,
    fun p => Set.disjoint_left.mpr fun _ hm => (hS_sub p hm).1.2,
    fun p => Set.disjoint_left.mpr fun _ hm => (hS_sub p hm).2,
    fun p x hx => by
      change Φ_sp2 p (Φ_sp1 p (Φ_ch p x)) = x
      rw [hΦch_out p x (fun h => hx (Or.inl (Or.inl h))),
        hΦsp1_out p x (fun h => hx (Or.inl (Or.inr h))),
        hΦsp2_out p x (fun h => hx (Or.inr h))],
    fun p x hx => by
      change Φ_sp2 p (Φ_sp1 p (Φ_ch p x)) ∈ S_route p
      have h1 : Φ_ch p x ∈ S_route p := by
        by_cases hc : x ∈ B_ch p; · exact Or.inl (Or.inl (hΦch_map p hc))
        · rw [hΦch_out p x hc]; exact hx
      have h2 : Φ_sp1 p (Φ_ch p x) ∈ S_route p := by
        by_cases hc : Φ_ch p x ∈ B_sp1 p; · exact Or.inl (Or.inr (hΦsp1_map p hc))
        · rw [hΦsp1_out p _ hc]; exact h1
      by_cases hc : Φ_sp1 p (Φ_ch p x) ∈ B_sp2 p
      · exact Or.inr (hΦsp2_map p hc)
      · rw [hΦsp2_out p _ hc]; exact h2,
    hCoreInv, hCoreAll, hCoreSelf, hδp0, fun p w hw => let ⟨heq, hm⟩ := hAct p w hw; ⟨heq, heq.symm ▸ hm⟩⟩

end PreRouteB

#print axioms s1pr_simultaneous_2stage_spiralRadial_slides_coreInv

end Poincare4DModern.Core
