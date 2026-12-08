/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_03A_SpiralSlide4D

/-!
# Group A Slice `InstA_03B`: Chord+Spiral Pairwise-Disjoint Open Routing Rooms
Builds `r_dock` and globally pairwise-disjoint open rooms `V_room p` containing `K_ch p ∪ K_sp p`,
avoiding `s2bZopen ∪ s2bZcore ∪ Z_extra`, `hAnn` annuli, and non-partner cores.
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

section ArcRooms

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

lemma swFinalInstA03B_lf_pullback_partner
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (S : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M) (hS : LocallyFinite S) :
    LocallyFinite (fun p : S2BPuncIdx Sel => S (Sel.partner p.1 p.2).1) := fun z => by
  obtain ⟨N₀, hNz, hNfin⟩ := hS z
  refine ⟨N₀, hNz, ?_⟩
  have hSub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) '' {p | (S (Sel.partner p.1 p.2).1 ∩ N₀).Nonempty} ⊆
      ⋃ i ∈ {i | (S i ∩ N₀).Nonempty}, ({i} : Set _) ×ˢ {v : ClosedD2 | ∃ x u, Sel.partner x u = (i, v)} := by
    rintro _ ⟨p, hp, rfl⟩; exact mem_biUnion hp ⟨rfl, p.1, p.2, rfl⟩
  exact ((hNfin.biUnion fun i _ => (Set.finite_singleton i).prod (Sel.partner_set_fin i)).subset
    hSub).of_finite_image (swAlphaBody06_partner_injective Sel).injOn

/-- Builds `r_dock` and globally pairwise-disjoint open rooms `V_room p` for chord+spiral arcs. -/
theorem swFinalInstA03B_chordSpiral_arcRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (a : S2BPuncIdx Sel → ℝ) (ha0 : ∀ p, 0 < a p)
    (ha_in : ∀ p : S2BPuncIdx Sel, ‖p.2.1.1‖ + 2 * a p < G.r_col p.1)
    (ha_sep : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q₁ q₂ : Sel.P x), q₁ ≠ q₂ →
      Disjoint (Metric.ball q₁.1.1 (2 * a ⟨x, q₁⟩)) (Metric.ball q₂.1.1 (2 * a ⟨x, q₂⟩)))
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max ε : S2BPuncIdx Sel → ℝ} {Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    {s_ring α_ring t_p : S2BPuncIdx Sel → ℝ}
    (hd : ∀ i, ‖d i‖ = 1) (ht0 : ∀ p, 0 < t_max p) (hε0 : ∀ p, 0 < ε p)
    (haxis : ∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))
    (hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel =>
      ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    (hs_ring : ∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
      ‖(Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1‖ = G.r_col (Sel.partner p.1 p.2).1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p),
        ‖(Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1‖ < G.r_col (Sel.partner p.1 p.2).1))
    (hα_ring : ∀ p, 0 ≤ α_ring p ∧ α_ring p < 2 * Real.pi ∧
      G.r_col (Sel.partner p.1 p.2).1 • rotAngle2D (α_ring p) torusBaseE0 =
        (Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1)
    (hChClearP : ∀ (p : S2BPuncIdx Sel) (q : Sel.P (Sel.partner p.1 p.2).1) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) (s_ring p) →
      a ⟨(Sel.partner p.1 p.2).1, q⟩ <
        ‖q.1.1 - ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1)‖)
    (hmono : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 →
      α_ring p ≠ α_ring q ∧ (α_ring p < α_ring q ↔ t_p p < t_p q) ∧ |t_p p - t_p q| < 2 * Real.pi)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_disj : ∀ i, Disjoint (Set.range (G.C i).disc.core) Z_extra)
    (r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (hrd_gt : ∀ i, G.r_col i < r_dock i) (hrd_lt1 : ∀ i, r_dock i < 1) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ V_room : S2BPuncIdx Sel → Set M,
      (∀ p, IsOpen (V_room p)) ∧
      Pairwise (Disjoint on V_room) ∧
      (∀ p, ((G.C (y p)).disc.extMap ∘ (swAlphaBody05_affineStrip4D (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p)).toEquiv) ''
        {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (s_ring p) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ V_room p) ∧
      (∀ p, ((G.C (y p)).disc.extMap ∘ sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p)) ''
        {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ V_room p) ∧
      (∀ p, Disjoint (V_room p) (s2bZopen Qv S1 ∪ s2bZcore sep (y p) ∪ Z_extra)) ∧
      (∀ p (u : ClosedD2), a p / 2 ≤ ‖u.1 - p.2.1.1‖ → ‖u.1 - p.2.1.1‖ ≤ a p →
        (G.C p.1).disc.core u ∉ V_room p) ∧
      (∀ p z, z ≠ y p → z ≠ p.1 → Disjoint (V_room p) (Set.range (G.C z).disc.core)) := by
  classical
  intro y v₀
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
  have hrcol_pos (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : 0 < G.r_col i := by linarith [(G.hr_col i).1]
  let chU (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 := (v₀ p).1 + (s * t_max p) • d (y p)
  let spU (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 :=
    (G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p))) • rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0
  have hch_lt1 (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : ‖chU p s‖ ≤ G.r_col (y p) := by
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
    · exact (hs_ring p).2.2.1.le
  have hsp_norm (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖spU p s‖ = G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p)) := by
    dsimp only [spU]
    rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hrcol_pos (y p), hrd_gt (y p), hs.1]),
      norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hsp_bounds (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      G.r_col (y p) ≤ ‖spU p s‖ ∧ ‖spU p s‖ ≤ r_dock (y p) := by
    rw [hsp_norm p s hs]; constructor <;> nlinarith [hrd_gt (y p), hs.1, hs.2]
  let chPt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : ClosedD2 :=
    ⟨chU p s, mem_closedBall_zero_iff.mpr ((hch_lt1 p s hs).trans (G.hr_col (y p)).2.le)⟩
  let spPt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
    ⟨spU p s, mem_closedBall_zero_iff.mpr ((hsp_bounds p s hs).2.trans (hrd_lt1 (y p)).le)⟩
  let Ψ_ch (p : S2BPuncIdx Sel) : SmoothEucDiffeo 4 := swAlphaBody05_affineStrip4D (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p)
  let Φ_ch_chart (p : S2BPuncIdx Sel) : Euc4 → M := (G.C (y p)).disc.extMap ∘ (Ψ_ch p).toEquiv
  let Φ_sp_chart (p : S2BPuncIdx Sel) : Euc4 → M :=
    (G.C (y p)).disc.extMap ∘ sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p)
  have hΦch_cont (p : S2BPuncIdx Sel) : Continuous (Φ_ch_chart p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (Ψ_ch p).contDiff_toFun.continuous
  have hΦsp_cont (p : S2BPuncIdx Sel) : Continuous (Φ_sp_chart p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (swFinalInstA_spiralMap_cont _ _ _ _)
  let K_ch_dom (p : S2BPuncIdx Sel) : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (s_ring p) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hKch_eq (p : S2BPuncIdx Sel) : K_ch_dom p = (fun s : ℝ => WithLp.toLp 2 ![s, 0, 0, 0]) '' Set.Icc 0 (s_ring p) := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hKseg_eq : K_seg = (fun s : ℝ => WithLp.toLp 2 ![s, 0, 0, 0]) '' Set.Icc (0 : ℝ) 1 := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have haxis_cont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const)
  have hKch_dom_cpt (p : S2BPuncIdx Sel) : IsCompact (K_ch_dom p) := by rw [hKch_eq p]; exact isCompact_Icc.image haxis_cont
  have hKseg_cpt : IsCompact K_seg := by rw [hKseg_eq]; exact isCompact_Icc.image haxis_cont
  have hΦch_axis (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) :
      Φ_ch_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y p)).disc.core (chPt p s hs) := by
    dsimp only [Φ_ch_chart, Function.comp_def]
    rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s]
    exact (G.C (y p)).disc.extMap_eq (chPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hΦsp_axis (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Φ_sp_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y p)).disc.core (spPt p s hs) := by
    dsimp only [Φ_sp_chart, Function.comp_def, sub24Seal10SpiralMap]
    have harg : euc2ProdToEuc4
        ((G.r_col (y p) + (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4) 0 * (r_dock (y p) - G.r_col (y p))) •
          rotAngle2D (α_ring p + (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4) 0 * (t_p p - α_ring p) +
            (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4) 1) torusBaseE0,
          euc4SndCLM (WithLp.toLp 2 ![s, 0, 0, 0])) =
        handleToEuc4 (spPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      unfold handleToEuc4; congr 1; apply Prod.ext
      · change (G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p))) •
            rotAngle2D (α_ring p + s * (t_p p - α_ring p) + 0) torusBaseE0 = spU p s
        rw [add_zero]
      · ext i; fin_cases i <;> rfl
    rw [harg]; exact (G.C (y p)).disc.extMap_eq (spPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hΦch_eq_tube (p : S2BPuncIdx Sel) (s : ℝ) :
      Φ_ch_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) = Φ_tube p (WithLp.toLp 2 ![s, 0, 0, 0]) := by
    dsimp only [Φ_ch_chart, Φ_tube, Function.comp_def]
    rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s, haxis p s]
  have hch_not_P (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) :
      chPt p s hs ∉ Sel.P (y p) := fun hmem => by
    have hlt := hChClearP p ⟨chPt p s hs, hmem⟩ s hs
    change a ⟨y p, ⟨chPt p s hs, hmem⟩⟩ < ‖chU p s - chU p s‖ at hlt
    rw [sub_self, norm_zero] at hlt; linarith [ha0 ⟨y p, ⟨chPt p s hs, hmem⟩⟩]
  have hsp_not_P (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : spPt p s hs ∉ Sel.P (y p) := fun hmem =>
    not_lt_of_ge (hsp_bounds p s hs).1 (Sel.P_lt_rcol (y p) (spPt p s hs) hmem)
  let K_ch (p : S2BPuncIdx Sel) : Set M := Φ_ch_chart p '' K_ch_dom p
  let K_sp (p : S2BPuncIdx Sel) : Set M := Φ_sp_chart p '' K_seg
  let Γ (p : S2BPuncIdx Sel) : Set M := K_ch p ∪ K_sp p
  have hΓ_cpt (p : S2BPuncIdx Sel) : IsCompact (Γ p) :=
    ((hKch_dom_cpt p).image (hΦch_cont p)).union (hKseg_cpt.image (hΦsp_cont p))
  have hΓ_ne (p : S2BPuncIdx Sel) : (Γ p).Nonempty :=
    ⟨Φ_ch_chart p (WithLp.toLp 2 ![0, 0, 0, 0]), Or.inl ⟨_, ⟨⟨le_rfl, (hs_ring p).1.le⟩, rfl, rfl, rfl⟩, rfl⟩⟩
  have hKch_sub_tube (p : S2BPuncIdx Sel) : K_ch p ⊆ Φ_tube p '' U_tube p := by
    rintro _ ⟨z, hz, rfl⟩; rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩
    exact ⟨WithLp.toLp 2 ![s, 0, 0, 0],
      Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩,
      (hΦch_eq_tube p s).symm⟩
  have hΓ_sub_core (p : S2BPuncIdx Sel) : Γ p ⊆ Set.range (G.C (y p)).disc.core := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩; exact ⟨chPt p s hs, (hΦch_axis p s hs).symm⟩
    · rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩; exact ⟨spPt p s hs, (hΦsp_axis p s hs).symm⟩
  have hsp_disj_ch : ∀ p q : S2BPuncIdx Sel, p ≠ q → Disjoint (K_sp p) (K_ch q) := by
    intro p q hpq; rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hKseg_eq] at hz₁; rw [hKch_eq q] at hz₂; rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    rw [hΦsp_axis p s₁ hs₁, hΦch_axis q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hEq' : (G.C (y p)).disc.core (spPt p s₁ hs₁) = (G.C (y p)).disc.core (chPt q s₂ hs₂) := by
        have htr : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (_ : i₁ = i₂) {u₁ u₂ : ClosedD2},
            (G.C i₂).disc.core u₂ = (G.C i₁).disc.core u₁ → (G.C i₁).disc.core u₁ = (G.C i₁).disc.core u₂ := by
          rintro _ _ rfl _ _ h; exact h.symm
        exact htr hy hEq
      have hu_eq : spPt p s₁ hs₁ = chPt q s₂ hs₂ := by
        by_contra hne; exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_self (y p) (spPt p s₁ hs₁) (chPt q s₂ hs₂) hne hEq').1
      have hge := (hsp_bounds p s₁ hs₁).1
      have hle := hch_lt1 q s₂ hs₂; rw [← hy] at hle
      have hval : spU p s₁ = chU q s₂ := congrArg Subtype.val hu_eq
      have hnorm : ‖spU p s₁‖ = ‖chU q s₂‖ := congrArg norm hval
      have hs1_0 : s₁ = 0 := by have := hsp_norm p s₁ hs₁; nlinarith [hrd_gt (y p), hs₁.1]
      have hs2_r : s₂ = s_ring q := by
        by_contra hne; have hlt := (hs_ring q).2.2.2 s₂ ⟨hs₂.1, lt_of_le_of_ne hs₂.2 hne⟩
        change ‖chU q s₂‖ < G.r_col (y q) at hlt; rw [← hy] at hlt; linarith
      have hsame_u : chU p (s_ring p) = chU q (s_ring q) := by
        have h1 : spU p 0 = chU p (s_ring p) := by
          dsimp only [spU, chU]; rw [zero_mul, add_zero, zero_mul, add_zero]; exact (hα_ring p).2.2
        have h2 : spU p s₁ = chU q s₂ := congrArg Subtype.val hu_eq
        rw [hs1_0, hs2_r] at h2; exact h1.symm.trans h2
      have hpt_eq : Φ_tube p (WithLp.toLp 2 ![s_ring p, 0, 0, 0]) = Φ_tube q (WithLp.toLp 2 ![s_ring q, 0, 0, 0]) := by
        dsimp only [Φ_tube, Function.comp_def]
        rw [haxis p (s_ring p), haxis q (s_ring q), hy]; exact congrArg _ (congrArg _ (Prod.ext hsame_u rfl))
      exact Set.disjoint_left.mp (hpw hpq)
        ⟨_, Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨(hs_ring p).1.le, (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩, rfl⟩
        ⟨_, Metric.self_subset_thickening (hε0 q) K_seg ⟨⟨(hs_ring q).1.le, (hs_ring q).2.1.le⟩, rfl, rfl, rfl⟩, hpt_eq.symm⟩
    · exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_pair (y p) (y q) hy (spPt p s₁ hs₁) (chPt q s₂ hs₂) hEq.symm).1
  have hsp_pw : Pairwise (Disjoint on K_sp) := by
    intro p q hpq; change Disjoint (K_sp p) (K_sp q); rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hKseg_eq] at hz₁ hz₂; rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    rw [hΦsp_axis p s₁ hs₁, hΦsp_axis q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hEq' : (G.C (y p)).disc.core (spPt p s₁ hs₁) = (G.C (y p)).disc.core (spPt q s₂ hs₂) := by
        have htr : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (_ : i₁ = i₂) {u₁ u₂ : ClosedD2},
            (G.C i₂).disc.core u₂ = (G.C i₁).disc.core u₁ → (G.C i₁).disc.core u₁ = (G.C i₁).disc.core u₂ := by
          rintro _ _ rfl _ _ h; exact h.symm
        exact htr hy hEq
      have hu_eq : spPt p s₁ hs₁ = spPt q s₂ hs₂ := by
        by_contra hne; exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_self (y p) (spPt p s₁ hs₁) (spPt q s₂ hs₂) hne hEq').1
      have hval : spU p s₁ = spU q s₂ := congrArg Subtype.val hu_eq
      have hnorm : ‖spU p s₁‖ = ‖spU q s₂‖ := congrArg norm hval
      rw [hsp_norm p s₁ hs₁, hsp_norm q s₂ hs₂, ← hy] at hnorm
      have hs_eq : s₁ = s₂ := by nlinarith [hrd_gt (y p)]
      have hvec : spU p s₁ = spU q s₁ := hs_eq ▸ congrArg Subtype.val hu_eq
      dsimp only [spU] at hvec; rw [← hy] at hvec
      have hrot_eq : rotAngle2D (α_ring p + s₁ * (t_p p - α_ring p)) torusBaseE0 =
          rotAngle2D (α_ring q + s₁ * (t_p q - α_ring q)) torusBaseE0 := by
        have hc : G.r_col (y p) + s₁ * (r_dock (y p) - G.r_col (y p)) ≠ 0 := by
          have hpos : 0 < G.r_col (y p) + s₁ * (r_dock (y p) - G.r_col (y p)) := by
            nlinarith [hrcol_pos (y p), hrd_gt (y p), hs₁.1]
          exact hpos.ne'
        exact (smul_right_inj hc).mp hvec
      obtain ⟨hαne, hiff, htdiff⟩ := hmono p q hpq hy
      rcases lt_or_gt_of_ne hαne with hlt | hgt
      · have htp_lt := hiff.mp hlt
        have hlin : (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) =
            (1 - s₁) * (α_ring q - α_ring p) + s₁ * (t_p q - t_p p) := by ring
        have h1 : α_ring q - α_ring p < 2 * Real.pi := by linarith [(hα_ring p).1, (hα_ring q).2.1]
        have h2 : t_p q - t_p p < 2 * Real.pi := by linarith [(abs_lt.mp htdiff).1]
        exact swFinalInstA_rotBase_ne_of_lt
          (by
            rw [hlin]
            by_cases h0 : s₁ = 0
            · subst h0; linarith
            · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2])
          (by
            rw [hlin]
            by_cases h0 : s₁ = 0
            · subst h0; linarith
            · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2])
          hrot_eq
      · have htp_gt := (hmono q p hpq.symm hy.symm).2.1.mp hgt
        have hlin : (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) =
            (1 - s₁) * (α_ring p - α_ring q) + s₁ * (t_p p - t_p q) := by ring
        have h1 : α_ring p - α_ring q < 2 * Real.pi := by linarith [(hα_ring q).1, (hα_ring p).2.1]
        have h2 : t_p p - t_p q < 2 * Real.pi := by linarith [(abs_lt.mp htdiff).2]
        exact swFinalInstA_rotBase_ne_of_lt
          (by
            rw [hlin]
            by_cases h0 : s₁ = 0
            · subst h0; linarith
            · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2])
          (by
            rw [hlin]
            by_cases h0 : s₁ = 0
            · subst h0; linarith
            · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm h0), hs₁.2])
          hrot_eq.symm
    · exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_pair (y p) (y q) hy (spPt p s₁ hs₁) (spPt q s₂ hs₂) hEq.symm).1
  have hΓ_pw : Pairwise (Disjoint on Γ) := fun p q hpq =>
    (((hpw hpq).mono (hKch_sub_tube p) (hKch_sub_tube q)).union_right (hsp_disj_ch q p hpq.symm).symm).union_left
      ((hsp_disj_ch p q hpq).union_right (hsp_pw hpq))
  have hΓ_lf : LocallyFinite Γ :=
    (swFinalInstA03B_lf_pullback_partner Sel (fun i => Set.range (G.C i).disc.framing) G.lf).subset fun p =>
      (hΓ_sub_core p).trans (G.C (y p)).disc.range_core_subset
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ := r2b_voronoi_open_sep Γ hΓ_cpt hΓ_ne hΓ_pw hΓ_lf
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : IsClosed (s2bZcore sep i) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 i.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  let Z_ann (p : S2BPuncIdx Sel) : Set M :=
    (G.C p.1).disc.core '' {u : ClosedD2 | a p / 2 ≤ ‖u.1 - p.2.1.1‖ ∧ ‖u.1 - p.2.1.1‖ ≤ a p}
  let Z_other (p : S2BPuncIdx Sel) : Set M :=
    ⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ y p ∧ z ≠ p.1}, Set.range (G.C z.1).disc.core
  have hZann_cl (p : S2BPuncIdx Sel) : IsClosed (Z_ann p) :=
    (((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact.image
      (G.C p.1).disc.core.continuous).isClosed
  have hZother_cl (p : S2BPuncIdx Sel) : IsClosed (Z_other p) :=
    ((G.lf.comp_injective Subtype.val_injective).subset fun z => (G.C z.1).disc.range_core_subset).isClosed_iUnion
      fun z => (isCompact_range (G.C z.1).disc.core.continuous).isClosed
  have hAnn_notP (p : S2BPuncIdx Sel) (u : ClosedD2) (hlo : a p / 2 ≤ ‖u.1 - p.2.1.1‖) (hhi : ‖u.1 - p.2.1.1‖ ≤ a p) :
      u ∉ Sel.P p.1 := by
    intro hmem
    by_cases he : u = p.2.1
    · rw [he, sub_self, norm_zero] at hlo; linarith [ha0 p]
    · have hne : (⟨u, hmem⟩ : Sel.P p.1) ≠ p.2 := fun h => he (congrArg Subtype.val h)
      exact Set.disjoint_left.mp (ha_sep p.1 ⟨u, hmem⟩ p.2 hne)
        (Metric.mem_ball.mpr (by rw [dist_self]; linarith [ha0 ⟨p.1, ⟨u, hmem⟩⟩]))
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha0 p]))
  have hΓ_disj_Zann_other (p : S2BPuncIdx Sel) : Disjoint (Γ p) (Z_ann p ∪ Z_other p) := by
    rw [Set.disjoint_left]
    have hPoint (w : ClosedD2) (hw_notP : w ∉ Sel.P (y p))
        (hw_ch_or_sp : ((G.C (y p)).disc.core w ∈ K_ch p ∧
          ∀ q : Sel.P (y p), a ⟨y p, q⟩ < ‖q.1.1 - w.1‖) ∨ G.r_col (y p) ≤ ‖w.1‖) :
        (G.C (y p)).disc.core w ∉ Z_ann p ∪ Z_other p := by
      rintro (⟨u, ⟨hlo, hhi⟩, huEq⟩ | hOth)
      · have hu_notP := hAnn_notP p u hlo hhi
        by_cases hself : p.1 = y p
        · have huEq' : (G.C (y p)).disc.core u = (G.C (y p)).disc.core w := by
            have htr : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (_ : i₁ = i₂) {u₁ u₂ : ClosedD2},
                (G.C i₁).disc.core u₁ = (G.C i₂).disc.core u₂ → (G.C i₂).disc.core u₁ = (G.C i₂).disc.core u₂ := by
              rintro _ _ rfl _ _ h; exact h
            exact htr hself huEq
          have huw : u = w := by
            by_contra hne; exact Sel.self_inj_off_P (y p) u w (hself ▸ hu_notP) hw_notP hne huEq'
          subst huw
          rcases hw_ch_or_sp with ⟨_, hclr⟩ | hge
          · let q_self : Sel.P (y p) := ⟨p.2.1, hself ▸ p.2.2⟩
            have hlt := hclr q_self
            have ha_eq : a ⟨y p, q_self⟩ = a p := by
              have htrA : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (h : i₁ = i₂) (q : Sel.P i₁),
                  a ⟨i₂, ⟨q.1, h ▸ q.2⟩⟩ = a ⟨i₁, q⟩ := by rintro _ _ rfl _; rfl
              exact htrA hself p.2
            rw [ha_eq, norm_sub_rev] at hlt; linarith
          · have htri := norm_add_le (u.1 - p.2.1.1) p.2.1.1; rw [sub_add_cancel] at htri
            have hin := ha_in p; have hrcol_eq : G.r_col p.1 = G.r_col (y p) := congrArg G.r_col hself
            linarith [ha0 p]
        · exact Sel.pair_disj_off_P p.1 (y p) hself u w hu_notP hw_notP huEq
      · obtain ⟨⟨z, hzy, hzp⟩, u, huEq⟩ := Set.mem_iUnion.mp hOth
        by_cases huP : u ∈ Sel.P z
        · let q : S2BPuncIdx Sel := ⟨z, ⟨u, huP⟩⟩
          have hqp : q ≠ p := fun h => hzp (congrArg Sigma.fst h)
          rcases hw_ch_or_sp with ⟨hch, _⟩ | hge
          · have hInP := hKch_sub_tube p hch
            have hInQ : (G.C (y p)).disc.core w ∈ Φ_tube q '' U_tube q := by
              refine ⟨WithLp.toLp 2 ![0, 0, 0, 0],
                Metric.self_subset_thickening (hε0 q) K_seg ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩, ?_⟩
              rw [← hΦch_eq_tube q 0, hΦch_axis q 0 ⟨le_rfl, (hs_ring q).1.le⟩]
              have hch0 : chPt q 0 ⟨le_rfl, (hs_ring q).1.le⟩ = v₀ q := by ext k; simp [chPt, chU, v₀]
              rw [hch0, ← Sel.partner_hit q.1 q.2]; exact huEq
            exact Set.disjoint_left.mp (hpw (Ne.symm hqp)) hInP hInQ
          · exact not_lt_of_ge hge (G.hit_lt_rcol_pair z (y p) hzy u w huEq).2
        · exact Sel.pair_disj_off_P z (y p) hzy u w huP hw_notP huEq
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩; rw [hΦch_axis p s hs]
      exact hPoint (chPt p s hs) (hch_not_P p s hs)
        (Or.inl ⟨⟨WithLp.toLp 2 ![s, 0, 0, 0], ⟨hs, rfl, rfl, rfl⟩, hΦch_axis p s hs⟩, fun q => hChClearP p q s hs⟩)
    · rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩; rw [hΦsp_axis p s hs]
      exact hPoint (spPt p s hs) (hsp_not_P p s hs) (Or.inr (hsp_bounds p s hs).1)
  let V_room (p : S2BPuncIdx Sel) : Set M :=
    V_sep p ∩ (s2bZopen Qv S1)ᶜ ∩ (s2bZcore sep (y p))ᶜ ∩ Z_extraᶜ ∩ (Z_ann p ∪ Z_other p)ᶜ
  refine ⟨V_room,
    fun p => ((((hVsep_open p).inter hZopen_cl.isOpen_compl).inter (hZcore_cl (y p)).isOpen_compl).inter
      hZ_cl.isOpen_compl).inter ((hZann_cl p).union (hZother_cl p)).isOpen_compl,
    fun p q hpq => (hVsep_pw hpq).mono (fun _ h => h.1.1.1.1) (fun _ h => h.1.1.1.1),
    ?_, ?_,
    fun p => Set.disjoint_left.mpr fun _ hx hZ => by
      rcases hZ with (h1 | h2) | h3
      · exact hx.1.1.1.2 h1
      · exact hx.1.1.2 h2
      · exact hx.1.2 h3,
    fun p u hlo hhi hx => hx.2 (Or.inl ⟨u, ⟨hlo, hhi⟩, rfl⟩),
    fun p z hzy hzp => Set.disjoint_left.mpr fun _ hx hz => hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨z, hzy, hzp⟩, hz⟩))⟩
  · rintro p _ ⟨z, hz, rfl⟩; change z ∈ K_ch_dom p at hz; rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩
    change Φ_ch_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) ∈ V_room p
    have hcore := hΦch_axis p s hs
    exact ⟨⟨⟨⟨hVsep_sub p (Or.inl ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩),
      by rw [hcore]; exact G.open_disj (y p) (chPt p s hs) (mem_ball_zero_iff.mpr ((hch_lt1 p s hs).trans_lt (G.hr_col (y p)).2))⟩,
      by rw [hcore]; exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨chPt p s hs, rfl⟩⟩,
      by rw [hcore]; exact Set.disjoint_left.mp (hZ_disj (y p)) ⟨chPt p s hs, rfl⟩⟩,
      Set.disjoint_left.mp (hΓ_disj_Zann_other p) (Or.inl ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩)⟩
  · rintro p _ ⟨z, hz, rfl⟩; change z ∈ K_seg at hz; rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
    change Φ_sp_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) ∈ V_room p
    have hcore := hΦsp_axis p s hs
    exact ⟨⟨⟨⟨hVsep_sub p (Or.inr ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩),
      by rw [hcore]; exact G.open_disj (y p) (spPt p s hs) (mem_ball_zero_iff.mpr ((hsp_bounds p s hs).2.trans_lt (hrd_lt1 (y p))))⟩,
      by rw [hcore]; exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨spPt p s hs, rfl⟩⟩,
      by rw [hcore]; exact Set.disjoint_left.mp (hZ_disj (y p)) ⟨spPt p s hs, rfl⟩⟩,
      Set.disjoint_left.mp (hΓ_disj_Zann_other p) (Or.inr ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩)⟩

end ArcRooms

#print axioms Poincare4DModern.Core.swFinalInstA03B_lf_pullback_partner
#print axioms Poincare4DModern.Core.swFinalInstA03B_chordSpiral_arcRooms

end Poincare4DModern.Core
