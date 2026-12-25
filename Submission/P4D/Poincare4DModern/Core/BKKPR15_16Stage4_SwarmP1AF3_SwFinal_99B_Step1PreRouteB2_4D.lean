/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteB1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Route B2: Self-Radius & 3-Segment Voronoi Rooms -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private sub24Seal10_partnerCap_crossings_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_10_SimultaneousAllCrossingsSpiralDockRouting4D

section PreRouteB2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Strict self-intersection radius `r_self i ∈ [r_min i, G.r_col i)` above all double points on cap `i`. -/
lemma s1pr_exists_rSelf_strict_lt_rCol
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_min : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (hr_min : ∀ i, r_min i < G.r_col i) :
    ∃ r_self : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ,
      (∀ i, 0 < r_self i ∧ r_min i ≤ r_self i ∧ r_self i < G.r_col i) ∧
      (∀ i (q₁ q₂ : ClosedD2), q₁ ≠ q₂ → (G.C i).disc.core q₁ = (G.C i).disc.core q₂ →
        ‖q₁.1‖ < r_self i ∧ ‖q₂.1‖ < r_self i) := by
  classical
  have hEach : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ r_s : ℝ, 0 < r_s ∧ r_min i ≤ r_s ∧ r_s < G.r_col i ∧
        ∀ q₁ q₂ : ClosedD2, q₁ ≠ q₂ → (G.C i).disc.core q₁ = (G.C i).disc.core q₂ →
          ‖q₁.1‖ < r_s ∧ ‖q₂.1‖ < r_s := by
    intro i
    let S_fin : Finset (S2BPuncIdx Sel) := (sub24Seal10_partnerCap_crossings_finite Sel i).toFinset
    let pts : Finset ClosedD2 := Sel.P i ∪ S_fin.image (fun p => (Sel.partner p.1 p.2).2)
    let vals : Finset ℝ := insert (max (G.r_col i / 2) (r_min i)) (pts.image fun u => ‖u.1‖)
    have hne : vals.Nonempty := Finset.insert_nonempty _ _
    let m : ℝ := vals.max' hne
    have hm_lt : m < G.r_col i := by
      refine (Finset.max'_lt_iff vals hne).mpr fun v hv => ?_
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact max_lt (by linarith [(G.hr_col i).1]) (hr_min i)
      · rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
        rcases Finset.mem_union.mp hu with huP | huPar
        · exact Sel.P_lt_rcol i u huP
        · rcases Finset.mem_image.mp huPar with ⟨p, hp, rfl⟩
          have hp_eq : (Sel.partner p.1 p.2).1 = i :=
            (Set.Finite.mem_toFinset (sub24Seal10_partnerCap_crossings_finite Sel i)).mp hp
          rw [← hp_eq]; exact Sel.partner_lt_rcol p.1 p.2
    have hm_ge : max (G.r_col i / 2) (r_min i) ≤ m := Finset.le_max' vals _ (Finset.mem_insert_self _ _)
    let r_s : ℝ := (m + G.r_col i) / 2
    have hmem_lt (u : ClosedD2) (hu : u ∈ pts) : ‖u.1‖ < r_s := by
      have hle : ‖u.1‖ ≤ m := Finset.le_max' vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
      dsimp only [r_s]; linarith
    refine ⟨r_s, by dsimp only [r_s]; linarith [(G.hr_col i).1, le_max_left (G.r_col i / 2) (r_min i)],
      by dsimp only [r_s]; linarith [le_max_right (G.r_col i / 2) (r_min i)], by dsimp only [r_s]; linarith, ?_⟩
    intro q₁ q₂ hne12 hEq
    have hMem_of_hit : ∀ a b : ClosedD2, a ≠ b → (G.C i).disc.core a = (G.C i).disc.core b → a ∈ pts := by
      intro a b hab hE
      by_cases ha : a ∈ Sel.P i
      · exact Finset.mem_union_left _ ha
      · have hb : b ∈ Sel.P i := by
          by_contra hnb; exact Sel.self_inj_off_P i a b ha hnb hab hE
        have hpar := Sel.partner_unique i ⟨b, hb⟩ i a ((Sel.partner_hit i ⟨b, hb⟩).symm.trans hE.symm)
        rcases hpar with h1 | h2
        · exfalso; exact hab (congrArg Prod.snd h1)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, ⟨b, hb⟩⟩, ?_, ?_⟩)
          · exact (Set.Finite.mem_toFinset _).mpr (congrArg Prod.fst h2).symm
          · exact (congrArg Prod.snd h2).symm
    exact ⟨hmem_lt q₁ (hMem_of_hit q₁ q₂ hne12 hEq), hmem_lt q₂ (hMem_of_hit q₂ q₁ hne12.symm hEq.symm)⟩
  choose r_self h0 hge hlt hself using hEach
  exact ⟨r_self, fun i => ⟨h0 i, hge i, hlt i⟩, hself⟩

/-- Builds per-cap docking radius `r_dock i ∈ (r_turn i, 1)`, pairwise-disjoint Voronoi open rooms
`V_sep p` around the 3-segment curve `K_ch p ∪ K_sp1 p ∪ K_sp2 p`, and locally-finite cap rooms `V_lf i`. -/
theorem s1pr_3seg_curves_voronoi_rooms
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max ε : S2BPuncIdx Sel → ℝ}
    {Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    {s_ring α_ring t_p : S2BPuncIdx Sel → ℝ}
    (hε0 : ∀ p, 0 < ε p)
    (haxis : ∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))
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
    (r_turn : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1)
    (W_tgt : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_tgt p))
    (hW_mem : ∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, s1pr_rotBase_norm]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, s1pr_rotBase_norm]⟩ ∈ W_tgt p) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ (r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (V_sep : S2BPuncIdx Sel → Set M) (V_lf : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M),
      (∀ i, r_turn i < r_dock i ∧ r_dock i < 1) ∧
      (∀ p, (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p) ∧
      (∀ p, IsOpen (V_sep p)) ∧ Pairwise (Disjoint on V_sep) ∧
      (∀ i, IsOpen (V_lf i)) ∧ (∀ i, Set.range (G.C i).disc.framing ⊆ V_lf i) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => V_lf (y p)) ∧
      (∀ p, ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) ∈ V_sep p) ∧
      (∀ p, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (G.C (y p)).disc.extMap (euc2ProdToEuc4
          ((G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p))) •
            rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0, 0)) ∈ V_sep p) ∧
      (∀ p, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (G.C (y p)).disc.extMap (euc2ProdToEuc4
          ((r_turn (y p) + s * (r_dock (y p) - r_turn (y p))) • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ V_sep p) := by
  classical
  intro y v₀
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
  have hr_each : ∀ p : S2BPuncIdx Sel, ∃ r_min : ℝ, r_turn (y p) < r_min ∧ r_min < 1 ∧
      ∀ r' : ℝ, r_min ≤ r' → r' < 1 →
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r' • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p := by
    intro p
    let u_bdy : ClosedD2 := ⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, s1pr_rotBase_norm]⟩
    have hcont : Continuous (fun s : ℝ =>
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (s • rotAngle2D (t_p p) torusBaseE0, 0))) :=
      (G.C (y p)).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const))
    have h1_mem : (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((1 : ℝ) • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p := by
      rw [one_smul]
      let pa : attachingRegion := ⟨(u_bdy, ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, s1pr_rotBase_norm]⟩
      change (G.C (y p)).disc.extMap (handleToEuc4 pa.1) ∈ W_tgt p
      rw [(G.C (y p)).disc.extMap_eq, (G.C (y p)).disc.agrees_boundary pa]; exact hW_mem p
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp ((hW_open p).preimage hcont) 1 h1_mem
    refine ⟨max ((r_turn (y p) + 1) / 2) (1 - δ / 2),
      lt_of_lt_of_le (by linarith [(hr_turn (y p)).2]) (le_max_left _ _),
      max_lt (by linarith [(hr_turn (y p)).2]) (by linarith), fun r' hr1 hr2 => hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right ((r_turn (y p) + 1) / 2) (1 - δ / 2)]
  choose r_min hrmin_gt hrmin_lt1 hrmin_ok using hr_each
  let S_fin (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Finset (S2BPuncIdx Sel) :=
    (sub24Seal10_partnerCap_crossings_finite Sel i).toFinset
  have hr_cap : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ r_d : ℝ, r_turn i < r_d ∧ r_d < 1 ∧ ∀ p : S2BPuncIdx Sel, y p = i → r_min p ≤ r_d := fun i => by
    let vals : Finset ℝ := insert ((r_turn i + 1) / 2) ((S_fin i).image r_min)
    have hne : vals.Nonempty := Finset.insert_nonempty _ _
    let r_d : ℝ := vals.max' hne
    refine ⟨r_d, lt_of_lt_of_le (by linarith [(hr_turn i).2])
        (Finset.le_max' vals _ (Finset.mem_insert_self _ _)), ?_, ?_⟩
    · refine (Finset.max'_lt_iff vals hne).mpr fun v hv => ?_
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · linarith [(hr_turn i).2]
      · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩; exact hrmin_lt1 p
    · intro p hp
      exact Finset.le_max' vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r_min
        ((Set.Finite.mem_toFinset _).mpr hp)))
  choose r_dock hrd_gt hrd_lt1 hrd_ge using hr_cap
  have hrcol_pos (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : 0 < G.r_col i := by linarith [(G.hr_col i).1]
  let chU (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 := (v₀ p).1 + (s * t_max p) • d (y p)
  let sp1U (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 :=
    (G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p))) • rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0
  let sp2U (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 :=
    (r_turn (y p) + s * (r_dock (y p) - r_turn (y p))) • rotAngle2D (t_p p) torusBaseE0
  have hch_le (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : ‖chU p s‖ ≤ G.r_col (y p) := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hs_ring p).2.2.1.le
    · exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
  have hsp1_norm (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖sp1U p s‖ = G.r_col (y p) + s * (r_turn (y p) - G.r_col (y p)) := by
    dsimp only [sp1U]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hrcol_pos (y p), (hr_turn (y p)).1, hs.1]),
      s1pr_rotBase_norm, mul_one]
  have hsp2_norm (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖sp2U p s‖ = r_turn (y p) + s * (r_dock (y p) - r_turn (y p)) := by
    dsimp only [sp2U]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hrcol_pos (y p), (hr_turn (y p)).1, hrd_gt (y p), hs.1]),
      s1pr_rotBase_norm, mul_one]
  let chPt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : ClosedD2 :=
    ⟨chU p s, mem_closedBall_zero_iff.mpr ((hch_le p s hs).trans (G.hr_col (y p)).2.le)⟩
  let sp1Pt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
    ⟨sp1U p s, mem_closedBall_zero_iff.mpr (by rw [hsp1_norm p s hs]; nlinarith [(hr_turn (y p)).1, (hr_turn (y p)).2, hs.2])⟩
  let sp2Pt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
    ⟨sp2U p s, mem_closedBall_zero_iff.mpr (by rw [hsp2_norm p s hs]; nlinarith [hrd_gt (y p), hrd_lt1 (y p), hs.2])⟩
  let fCh (p : S2BPuncIdx Sel) (s : ℝ) : M := (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, 0))
  let fSp1 (p : S2BPuncIdx Sel) (s : ℝ) : M := (G.C (y p)).disc.extMap (euc2ProdToEuc4 (sp1U p s, 0))
  let fSp2 (p : S2BPuncIdx Sel) (s : ℝ) : M := (G.C (y p)).disc.extMap (euc2ProdToEuc4 (sp2U p s, 0))
  have hfCh_core (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : fCh p s = (G.C (y p)).disc.core (chPt p s hs) :=
    (G.C (y p)).disc.extMap_eq (chPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfSp1_core (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : fSp1 p s = (G.C (y p)).disc.core (sp1Pt p s hs) :=
    (G.C (y p)).disc.extMap_eq (sp1Pt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfSp2_core (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : fSp2 p s = (G.C (y p)).disc.core (sp2Pt p s hs) :=
    (G.C (y p)).disc.extMap_eq (sp2Pt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  let K_ch (p : S2BPuncIdx Sel) : Set M := fCh p '' Set.Icc 0 (s_ring p)
  let K_sp1 (p : S2BPuncIdx Sel) : Set M := fSp1 p '' Set.Icc 0 1
  let K_sp2 (p : S2BPuncIdx Sel) : Set M := fSp2 p '' Set.Icc 0 1
  let Γ (p : S2BPuncIdx Sel) : Set M := K_ch p ∪ K_sp1 p ∪ K_sp2 p
  have hfCh_c (p : S2BPuncIdx Sel) : Continuous (fCh p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).prodMk continuous_const))
  have hfSp1_c (p : S2BPuncIdx Sel) : Continuous (fSp1 p) := by
    have hrot : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
      have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i : Fin 2 => match i with | ⟨0, _⟩ => Real.cos t | ⟨1, _⟩ => Real.sin t) := by
        funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      rw [hEq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)
    exact (G.C (y p)).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_id.mul continuous_const)).smul
        (hrot.comp (continuous_const.add (continuous_id.mul continuous_const)))).prodMk continuous_const))
  have hfSp2_c (p : S2BPuncIdx Sel) : Continuous (fSp2 p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const).prodMk continuous_const))
  have hΓ_cpt (p : S2BPuncIdx Sel) : IsCompact (Γ p) :=
    ((isCompact_Icc.image (hfCh_c p)).union (isCompact_Icc.image (hfSp1_c p))).union (isCompact_Icc.image (hfSp2_c p))
  have hΓ_ne (p : S2BPuncIdx Sel) : (Γ p).Nonempty := ⟨fCh p 0, Or.inl (Or.inl ⟨0, ⟨le_rfl, (hs_ring p).1.le⟩, rfl⟩)⟩
  have hKch_sub_tube (p : S2BPuncIdx Sel) : K_ch p ⊆ Φ_tube p '' U_tube p := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨WithLp.toLp 2 ![s, 0, 0, 0],
      Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩, ?_⟩
    dsimp only [Φ_tube, Function.comp_def, fCh]; rw [haxis p s]
  have hΓ_sub_core (p : S2BPuncIdx Sel) : Γ p ⊆ Set.range (G.C (y p)).disc.core := by
    rintro _ ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ⟨chPt p s hs, (hfCh_core p s hs).symm⟩
    · exact ⟨sp1Pt p s hs, (hfSp1_core p s hs).symm⟩
    · exact ⟨sp2Pt p s hs, (hfSp2_core p s hs).symm⟩
  have htr : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (_ : i₁ = i₂) {u₁ u₂ : ClosedD2},
      (G.C i₂).disc.core u₂ = (G.C i₁).disc.core u₁ → (G.C i₁).disc.core u₁ = (G.C i₁).disc.core u₂ := by
    rintro i _ rfl _ _ h; exact h.symm
  have hrot_tp_ne (p q : S2BPuncIdx Sel) (hpq : p ≠ q) (hy : y p = y q) :
      rotAngle2D (t_p p) torusBaseE0 ≠ rotAngle2D (t_p q) torusBaseE0 := by
    obtain ⟨hαne, hiff, htd⟩ := hmono p q hpq hy
    rcases lt_or_gt_of_ne hαne with hlt | hgt
    · exact s1pr_rotBase_ne_of_lt (sub_pos.mpr (hiff.mp hlt)) (by linarith [(abs_lt.mp htd).1])
    · exact (s1pr_rotBase_ne_of_lt (sub_pos.mpr ((hmono q p hpq.symm hy.symm).2.1.mp hgt)) (by linarith [(abs_lt.mp htd).2])).symm
  have hsp1_ch (p q : S2BPuncIdx Sel) (hpq : p ≠ q) : Disjoint (K_sp1 p) (K_ch q) := by
    rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    rw [hfSp1_core p s₁ hs₁, hfCh_core q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hu_eq : sp1Pt p s₁ hs₁ = chPt q s₂ hs₂ := by
        by_contra hne; have := (G.hit_lt_rcol_self (y p) _ _ hne (htr hy hEq)).1
        rw [show ‖(sp1Pt p s₁ hs₁).1‖ = _ from hsp1_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hs₁.1]
      have hval := congrArg Subtype.val hu_eq
      have hn := congrArg norm hval
      change ‖sp1U p s₁‖ = ‖chU q s₂‖ at hn
      rw [hsp1_norm p s₁ hs₁] at hn; have hle := hch_le q s₂ hs₂; rw [← hy] at hle
      have hs1z : s₁ = 0 := by nlinarith [(hr_turn (y p)).1, hs₁.1]
      have hs2r : s₂ = s_ring q := by
        by_contra hne; have hlt := (hs_ring q).2.2.2 s₂ ⟨hs₂.1, lt_of_le_of_ne hs₂.2 hne⟩
        change ‖chU q s₂‖ < G.r_col (y q) at hlt; rw [← hy] at hlt
        rw [hs1z, zero_mul, add_zero] at hn; linarith
      have hsame : chU p (s_ring p) = chU q (s_ring q) := by
        have h1 : sp1U p 0 = chU p (s_ring p) := by dsimp only [sp1U, chU]; rw [zero_mul, add_zero, zero_mul, add_zero]; exact (hα_ring p).2.2
        have h2 : sp1U p s₁ = chU q s₂ := hval
        rw [hs1z, hs2r] at h2; exact h1.symm.trans h2
      have hpt : Φ_tube p (WithLp.toLp 2 ![s_ring p, 0, 0, 0]) = Φ_tube q (WithLp.toLp 2 ![s_ring q, 0, 0, 0]) := by
        dsimp only [Φ_tube, Function.comp_def]; rw [haxis p (s_ring p), haxis q (s_ring q), hy]
        exact congrArg _ (congrArg _ (Prod.ext hsame rfl))
      exact Set.disjoint_left.mp (hpw hpq)
        ⟨_, Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨(hs_ring p).1.le, (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩, rfl⟩
        ⟨_, Metric.self_subset_thickening (hε0 q) K_seg ⟨⟨(hs_ring q).1.le, (hs_ring q).2.1.le⟩, rfl, rfl, rfl⟩, hpt.symm⟩
    · have := (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
      rw [show ‖(sp1Pt p s₁ hs₁).1‖ = _ from hsp1_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hs₁.1]
  have hsp2_ch (p q : S2BPuncIdx Sel) (_hpq : p ≠ q) : Disjoint (K_sp2 p) (K_ch q) := by
    rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    rw [hfSp2_core p s₁ hs₁, hfCh_core q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hu_eq : sp2Pt p s₁ hs₁ = chPt q s₂ hs₂ := by
        by_contra hne; have := (G.hit_lt_rcol_self (y p) _ _ hne (htr hy hEq)).1
        rw [show ‖(sp2Pt p s₁ hs₁).1‖ = _ from hsp2_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
      have hval := congrArg Subtype.val hu_eq
      have hn := congrArg norm hval
      change ‖sp2U p s₁‖ = ‖chU q s₂‖ at hn
      rw [hsp2_norm p s₁ hs₁] at hn; have hle := hch_le q s₂ hs₂; rw [← hy] at hle
      nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
    · have := (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
      rw [show ‖(sp2Pt p s₁ hs₁).1‖ = _ from hsp2_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
  have hsp1_pw : Pairwise (Disjoint on K_sp1) := by
    intro p q hpq; change Disjoint (K_sp1 p) (K_sp1 q); rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    rw [hfSp1_core p s₁ hs₁, hfSp1_core q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hu_eq : sp1Pt p s₁ hs₁ = sp1Pt q s₂ hs₂ := by
        by_contra hne; have := (G.hit_lt_rcol_self (y p) _ _ hne (htr hy hEq)).1
        rw [show ‖(sp1Pt p s₁ hs₁).1‖ = _ from hsp1_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hs₁.1]
      have hval := congrArg Subtype.val hu_eq
      have hn := congrArg norm hval; rw [hsp1_norm p s₁ hs₁, hsp1_norm q s₂ hs₂, ← hy] at hn
      have hs_eq : s₁ = s₂ := by nlinarith [(hr_turn (y p)).1]
      have hvec : sp1U p s₁ = sp1U q s₁ := hs_eq ▸ hval
      dsimp only [sp1U] at hvec; rw [← hy] at hvec
      have hrot := smul_right_injective (Euc 2)
        (by nlinarith [hrcol_pos (y p), (hr_turn (y p)).1, hs₁.1] : (G.r_col (y p) + s₁ * (r_turn (y p) - G.r_col (y p))) ≠ 0) hvec
      obtain ⟨hαne, hiff, htd⟩ := hmono p q hpq hy
      rcases lt_or_gt_of_ne hαne with hlt | hgt
      · have htp := hiff.mp hlt
        have hlin : (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) =
            (1 - s₁) * (α_ring q - α_ring p) + s₁ * (t_p q - t_p p) := by ring
        have hpos : 0 < (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) := by
          rw [hlin]; by_cases h0 : s₁ = 0; · subst h0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2]
        have hlt2 : (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) < 2 * Real.pi := by
          rw [hlin]; have h1 : α_ring q - α_ring p < 2 * Real.pi := by linarith [(hα_ring p).1, (hα_ring q).2.1]
          have h2 : t_p q - t_p p < 2 * Real.pi := by linarith [(abs_lt.mp htd).1]
          by_cases h0 : s₁ = 0; · subst h0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2]
        exact s1pr_rotBase_ne_of_lt (by linarith) hlt2 hrot
      · have htp := (hmono q p hpq.symm hy.symm).2.1.mp hgt
        have hlin : (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) =
            (1 - s₁) * (α_ring p - α_ring q) + s₁ * (t_p p - t_p q) := by ring
        have hpos : 0 < (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) := by
          rw [hlin]; by_cases h0 : s₁ = 0; · subst h0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2]
        have hlt2 : (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) < 2 * Real.pi := by
          rw [hlin]; have h1 : α_ring p - α_ring q < 2 * Real.pi := by linarith [(hα_ring q).1, (hα_ring p).2.1]
          have h2 : t_p p - t_p q < 2 * Real.pi := by linarith [(abs_lt.mp htd).2]
          by_cases h0 : s₁ = 0; · subst h0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2]
        exact s1pr_rotBase_ne_of_lt (by linarith) hlt2 hrot.symm
    · have := (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
      rw [show ‖(sp1Pt p s₁ hs₁).1‖ = _ from hsp1_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hs₁.1]
  have hsp2_sp1 (p q : S2BPuncIdx Sel) (hpq : p ≠ q) : Disjoint (K_sp2 p) (K_sp1 q) := by
    rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    rw [hfSp2_core p s₁ hs₁, hfSp1_core q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hu_eq : sp2Pt p s₁ hs₁ = sp1Pt q s₂ hs₂ := by
        by_contra hne; have := (G.hit_lt_rcol_self (y p) _ _ hne (htr hy hEq)).1
        rw [show ‖(sp2Pt p s₁ hs₁).1‖ = _ from hsp2_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
      have hval := congrArg Subtype.val hu_eq
      have hn := congrArg norm hval; rw [hsp2_norm p s₁ hs₁, hsp1_norm q s₂ hs₂, ← hy] at hn
      have hs1z : s₁ = 0 := by nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1, hs₂.2]
      have hs2o : s₂ = 1 := by nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1, hs₂.2]
      change sp2U p s₁ = sp1U q s₂ at hval
      rw [hs1z, hs2o] at hval; dsimp only [sp2U, sp1U] at hval; rw [← hy] at hval
      have hsimp : r_turn (y p) • rotAngle2D (t_p p) torusBaseE0 = r_turn (y p) • rotAngle2D (t_p q) torusBaseE0 := by
        simpa [add_sub_cancel] using hval
      exact hrot_tp_ne p q hpq hy (smul_right_injective (Euc 2) (by linarith [hrcol_pos (y p), (hr_turn (y p)).1] : r_turn (y p) ≠ 0) hsimp)
    · have := (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
      rw [show ‖(sp2Pt p s₁ hs₁).1‖ = _ from hsp2_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
  have hsp2_pw : Pairwise (Disjoint on K_sp2) := by
    intro p q hpq; change Disjoint (K_sp2 p) (K_sp2 q); rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    rw [hfSp2_core p s₁ hs₁, hfSp2_core q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hu_eq : sp2Pt p s₁ hs₁ = sp2Pt q s₂ hs₂ := by
        by_contra hne; have := (G.hit_lt_rcol_self (y p) _ _ hne (htr hy hEq)).1
        rw [show ‖(sp2Pt p s₁ hs₁).1‖ = _ from hsp2_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
      have hval := congrArg Subtype.val hu_eq
      have hn := congrArg norm hval; rw [hsp2_norm p s₁ hs₁, hsp2_norm q s₂ hs₂, ← hy] at hn
      have hs_eq : s₁ = s₂ := by nlinarith [hrd_gt (y p)]
      have hvec : sp2U p s₁ = sp2U q s₁ := hs_eq ▸ hval
      dsimp only [sp2U] at hvec; rw [← hy] at hvec
      exact hrot_tp_ne p q hpq hy (smul_right_injective (Euc 2)
        (by nlinarith [hrcol_pos (y p), (hr_turn (y p)).1, hrd_gt (y p), hs₁.1] : (r_turn (y p) + s₁ * (r_dock (y p) - r_turn (y p))) ≠ 0) hvec)
    · have := (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
      rw [show ‖(sp2Pt p s₁ hs₁).1‖ = _ from hsp2_norm p s₁ hs₁] at this; nlinarith [(hr_turn (y p)).1, hrd_gt (y p), hs₁.1]
  have hΓ_pw : Pairwise (Disjoint on Γ) := fun p q hpq =>
    ((((hpw hpq).mono (hKch_sub_tube p) (hKch_sub_tube q)).union_right (hsp1_ch q p hpq.symm).symm).union_left
      ((hsp1_ch p q hpq).union_right (hsp1_pw hpq))).union_right
      (((hsp2_ch q p hpq.symm).symm).union_left (hsp2_sp1 q p hpq.symm).symm) |>.union_left
    (((hsp2_ch p q hpq).union_right (hsp2_sp1 p q hpq)).union_right (hsp2_pw hpq))
  have hLF_pull : ∀ (S : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M), LocallyFinite S →
      LocallyFinite (fun p : S2BPuncIdx Sel => S (y p)) := fun S hS z => by
    obtain ⟨N₀, hNz, hNfin⟩ := hS z
    refine ⟨N₀, hNz, ?_⟩
    have hSub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) '' {p | (S (y p) ∩ N₀).Nonempty} ⊆
        ⋃ i ∈ {i | (S i ∩ N₀).Nonempty}, ({i} : Set _) ×ˢ {v : ClosedD2 | ∃ x u, Sel.partner x u = (i, v)} := by
      rintro _ ⟨p, hp, rfl⟩; exact mem_biUnion hp ⟨rfl, p.1, p.2, rfl⟩
    exact ((hNfin.biUnion fun i _ => (Set.finite_singleton i).prod (Sel.partner_set_fin i)).subset
      hSub).of_finite_image (swAlphaBody06_partner_injective Sel).injOn
  have hΓ_lf : LocallyFinite Γ :=
    (hLF_pull (fun i => Set.range (G.C i).disc.framing) G.lf).subset fun p =>
      (hΓ_sub_core p).trans (G.C (y p)).disc.range_core_subset
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ := r2b_voronoi_open_sep Γ hΓ_cpt hΓ_ne hΓ_pw hΓ_lf
  obtain ⟨V_lf, hVlf_open, hVlf_sub, hVlf_lf⟩ := exists_locallyFinite_open_expansion _ G.lf
  refine ⟨r_dock, V_sep, V_lf, fun i => ⟨hrd_gt i, hrd_lt1 i⟩,
    fun p => hrmin_ok p (r_dock (y p)) (hrd_ge (y p) p rfl) (hrd_lt1 (y p)),
    hVsep_open, hVsep_pw, hVlf_open, hVlf_sub, hLF_pull V_lf hVlf_lf,
    fun p s hs => hVsep_sub p (Or.inl (Or.inl ⟨s, hs, rfl⟩)),
    fun p s hs => hVsep_sub p (Or.inl (Or.inr ⟨s, hs, rfl⟩)),
    fun p s hs => hVsep_sub p (Or.inr ⟨s, hs, rfl⟩)⟩

end PreRouteB2

#print axioms s1pr_exists_rSelf_strict_lt_rCol
#print axioms s1pr_3seg_curves_voronoi_rooms

end Poincare4DModern.Core
