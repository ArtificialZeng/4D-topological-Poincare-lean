/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_03B_ArcRooms4D

/-!
# Group A Slice `InstA_03C`: Simultaneous Core-Preserving Spiral Routing Combiner
Combines `InstA_02` (chord slide), `InstA_03A` (spiral slide), and `InstA_03B` (arc rooms)
into `swFinalInstA_corePreserving_spiralRouting`.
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

section CorePreservingRouting

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

private theorem swFinalInstA03C_r_dock_exists
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    {t_p : S2BPuncIdx Sel → ℝ}
    (W_tgt : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_tgt p))
    (hW_mem : ∀ p,
      let φ_p : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨φ_p.1, Metric.sphere_subset_closedBall φ_p.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), φ_p.2⟩ ∈ W_tgt p) :
    ∃ r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ,
      (∀ i, G.r_col i < r_dock i ∧ r_dock i < 1) ∧
      (∀ p : S2BPuncIdx Sel,
        (G.C (Sel.partner p.1 p.2).1).disc.extMap
          (euc2ProdToEuc4 (r_dock (Sel.partner p.1 p.2).1 • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p) := by
  classical
  let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
  have hr_each : ∀ p : S2BPuncIdx Sel,
      ∃ r_min : ℝ, G.r_col (y p) < r_min ∧ r_min < 1 ∧
        ∀ r' : ℝ, r_min ≤ r' → r' < 1 →
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r' • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p := by
    intro p
    let u_bdy : ClosedD2 := ⟨rotAngle2D (t_p p) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩
    have hcont : Continuous (fun s : ℝ =>
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (s • rotAngle2D (t_p p) torusBaseE0, 0))) :=
      (G.C (y p)).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const))
    have h1_mem : (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((1 : ℝ) • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p := by
      rw [one_smul]
      let pa : attachingRegion := ⟨(u_bdy, ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
      change (G.C (y p)).disc.extMap (handleToEuc4 pa.1) ∈ W_tgt p
      rw [(G.C (y p)).disc.extMap_eq, (G.C (y p)).disc.agrees_boundary pa]; exact hW_mem p
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp ((hW_open p).preimage hcont) 1 h1_mem
    refine ⟨max ((G.r_col (y p) + 1) / 2) (1 - δ / 2),
      lt_of_lt_of_le (by linarith [(G.hr_col (y p)).2]) (le_max_left _ _),
      max_lt (by linarith [(G.hr_col (y p)).2]) (by linarith), fun r' hr1 hr2 => hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right ((G.r_col (y p) + 1) / 2) (1 - δ / 2)]
  choose r_min _ hrmin_lt1 hrmin_ok using hr_each
  have hfin_cap (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      {p : S2BPuncIdx Sel | y p = i}.Finite := by
    have hSub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) '' {p : S2BPuncIdx Sel | y p = i} ⊆
        ({i} : Set _) ×ˢ {v : ClosedD2 | ∃ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
          (u : Sel.P x), Sel.partner x u = (i, v)} := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨hp, p.1, p.2, Prod.ext hp rfl⟩
    exact (((Set.finite_singleton i).prod (Sel.partner_set_fin i)).subset hSub).of_finite_image
      (swAlphaBody06_partner_injective Sel).injOn
  let S_fin (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Finset (S2BPuncIdx Sel) :=
    (hfin_cap i).toFinset
  have hr_cap : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ r_d : ℝ, G.r_col i < r_d ∧ r_d < 1 ∧
        ∀ p : S2BPuncIdx Sel, y p = i → r_min p ≤ r_d := fun i => by
    let vals : Finset ℝ := insert ((G.r_col i + 1) / 2) ((S_fin i).image r_min)
    have hne : vals.Nonempty := Finset.insert_nonempty _ _
    let r_d : ℝ := vals.max' hne
    refine ⟨r_d, lt_of_lt_of_le (by linarith [(G.hr_col i).2])
        (Finset.le_max' vals _ (Finset.mem_insert_self _ _)), ?_, ?_⟩
    · refine (Finset.max'_lt_iff vals hne).mpr fun v hv => ?_
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · linarith [(G.hr_col i).2]
      · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩; exact hrmin_lt1 p
    · intro p hp
      exact Finset.le_max' vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r_min
        ((Set.Finite.mem_toFinset (hfin_cap i)).mpr hp)))
  choose r_dock hrd_gt hrd_lt1 hrd_ge using hr_cap
  exact ⟨r_dock, fun i => ⟨hrd_gt i, hrd_lt1 i⟩,
    fun p => hrmin_ok p (r_dock (y p)) (hrd_ge (y p) p rfl) (hrd_lt1 (y p))⟩

/-- Simultaneous `S_partner`-preserving spiral routing upgrading `Sub24Seal_10` via `SwFinal_GroupA3`. -/
theorem swFinalInstA_corePreserving_spiralRouting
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
    (hinj : ∀ p, Set.InjOn ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv)
      (Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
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
    (W_tgt : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_tgt p))
    (hW_mem : ∀ p,
      let φ_p : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨φ_p.1, Metric.sphere_subset_closedBall φ_p.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), φ_p.2⟩ ∈ W_tgt p) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    let S_partner (p : S2BPuncIdx Sel) : Set M :=
      (G.C (y p)).disc.core '' {v : ClosedD2 | ∀ q : Sel.P (y p), a ⟨y p, q⟩ / 2 ≤ ‖v.1 - q.1.1‖}
    ∃ (r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (S_route : S2BPuncIdx Sel → Set M)
      (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (δ_loc : S2BPuncIdx Sel → ℝ),
      (∀ i, G.r_col i < r_dock i ∧ r_dock i < 1) ∧
      (∀ p, IsCompact (S_route p)) ∧
      Pairwise (Disjoint on S_route) ∧
      LocallyFinite S_route ∧
      (∀ p, S_route p ⊆ Set.range (G.C (y p)).disc.framing) ∧
      (∀ p, Disjoint (S_route p) (s2bZopen Qv S1 ∪ s2bZcore sep (y p) ∪ Z_extra)) ∧
      (∀ p (u : ClosedD2), a p / 2 ≤ ‖u.1 - p.2.1.1‖ → ‖u.1 - p.2.1.1‖ ≤ a p →
        (G.C p.1).disc.core u ∉ S_route p) ∧
      (∀ p z, z ≠ y p → z ≠ p.1 → Disjoint (S_route p) (Set.range (G.C z).disc.core)) ∧
      (∀ p (x : M), x ∉ S_route p → Φ_route p x = x) ∧
      (∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)) ∧
      (∀ p (x : M), Φ_route p x ∈ S_partner p ↔ x ∈ S_partner p) ∧
      (∀ p, 0 < δ_loc p) ∧
      (∀ p (w : Euc 2), ‖w‖ ≤ δ_loc p →
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) =
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) ∈ W_tgt p) := by
  classical
  intro y v₀ S_partner
  obtain ⟨r_dock, hrd, hdock_in_W⟩ := swFinalInstA03C_r_dock_exists Sel W_tgt hW_open hW_mem
  obtain ⟨V_room, hV_open, hV_pw, hV_ch, hV_sp, hV_disj, hV_ann, hV_other⟩ :=
    swFinalInstA03B_chordSpiral_arcRooms hFull G Sel a ha0 ha_in ha_sep
      hd ht0 hε0 haxis hpw hs_ring hα_ring hChClearP hmono hZ_cl hZ_disj r_dock
      (fun i => (hrd i).1) (fun i => (hrd i).2)
  have hch_lt1 (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) :
      ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ < 1 := by
    have hle : ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ ≤ G.r_col (y p) := by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
      · exact (hs_ring p).2.2.1.le
    exact hle.trans_lt (G.hr_col (y p)).2
  have hCh_inj (p : S2BPuncIdx Sel) :
      Set.InjOn ((G.C (y p)).disc.extMap ∘ (swAlphaBody05_affineStrip4D (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p)).toEquiv)
        {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (s_ring p) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 : z₁ = WithLp.toLp 2 ![z₁ 0, 0, 0, 0] := by ext i; fin_cases i <;> simp [hz₁.2.1, hz₁.2.2.1, hz₁.2.2.2]
    have h2 : z₂ = WithLp.toLp 2 ![z₂ 0, 0, 0, 0] := by ext i; fin_cases i <;> simp [hz₂.2.1, hz₂.2.2.1, hz₂.2.2.2]
    rw [h1, h2] at hEq ⊢
    dsimp only [Function.comp_def] at hEq
    rw [swAlphaBody05_affineStrip4D_axis, swAlphaBody05_affineStrip4D_axis, ← haxis p (z₁ 0), ← haxis p (z₂ 0)] at hEq
    have hmem1 : (WithLp.toLp 2 ![z₁ 0, 0, 0, 0] : Euc4) ∈ Metric.thickening (ε p)
        {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
      Metric.self_subset_thickening (hε0 p) _ ⟨⟨hz₁.1.1, hz₁.1.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩
    have hmem2 : (WithLp.toLp 2 ![z₂ 0, 0, 0, 0] : Euc4) ∈ Metric.thickening (ε p)
        {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
      Metric.self_subset_thickening (hε0 p) _ ⟨⟨hz₂.1.1, hz₂.1.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩
    exact hinj p hmem1 hmem2 hEq
  have hChEx (p : S2BPuncIdx Sel) := swFinalInstA_chordSlide_preserves_Spartner Sel (y p) (v₀ p) (d (y p)) (hd (y p))
    (ht0 p) (hs_ring p).1 (fun q => a ⟨y p, q⟩) (fun q => ha0 ⟨y p, q⟩) (hch_lt1 p) (hChClearP p) (hCh_inj p)
    (V_room p) (hV_open p) (hV_ch p)
  choose B_ch Φ_ch δ_ch hBch_cpt hBch_V hBch_fr hΦch_fix hΦch_map hΦch_pres hδch0 hΦch_act using hChEx
  have hSpEx (p : S2BPuncIdx Sel) := swFinalInstA_spiralSlide_preserves_Spartner Sel (y p)
    (hrd (y p)).1 (hrd (y p)).2 (fun q => a ⟨y p, q⟩) (fun q => ha0 ⟨y p, q⟩) (fun q => ha_in ⟨y p, q⟩)
    (V_room p) (hV_open p) (hV_sp p)
  choose B_sp Φ_sp δ_sp hBsp_cpt hBsp_V hBsp_fr hΦsp_fix hΦsp_map hΦsp_pres hδsp0 hΦsp_act using hSpEx
  have hW_δ : ∀ p : S2BPuncIdx Sel, ∃ δ_w : ℝ, 0 < δ_w ∧
      ∀ w : Euc 2, ‖w‖ ≤ δ_w →
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∈ W_tgt p := by
    intro p
    have hw_cont : Continuous (fun w : Euc 2 =>
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w))) :=
      (G.C (y p)).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨δ, hδ0, hδ_in⟩ := Metric.isOpen_iff.mp ((hW_open p).preimage hw_cont) 0 (hdock_in_W p)
    exact ⟨δ / 2, half_pos hδ0, fun w hw => hδ_in (by rw [mem_ball_zero_iff]; linarith)⟩
  choose δ_w hδw0 hδw_in using hW_δ
  let S_route (p : S2BPuncIdx Sel) : Set M := B_ch p ∪ B_sp p
  let Φ_route (p : S2BPuncIdx Sel) : SmoothDiffeo4D M :=
    { toHomeomorph := (Φ_ch p).toHomeomorph.trans (Φ_sp p).toHomeomorph
      contMDiff_fwd := (Φ_sp p).contMDiff_fwd.comp (Φ_ch p).contMDiff_fwd
      contMDiff_bwd := (Φ_ch p).contMDiff_bwd.comp (Φ_sp p).contMDiff_bwd }
  let δ_loc (p : S2BPuncIdx Sel) : ℝ := min (min (δ_ch p) (δ_sp p)) (δ_w p)
  have hS_V (p : S2BPuncIdx Sel) : S_route p ⊆ V_room p := Set.union_subset (hBch_V p) (hBsp_V p)
  have hS_fr (p : S2BPuncIdx Sel) : S_route p ⊆ Set.range (G.C (y p)).disc.framing :=
    Set.union_subset (hBch_fr p) (hBsp_fr p)
  refine ⟨r_dock, S_route, Φ_route, δ_loc, hrd,
    fun p => (hBch_cpt p).union (hBsp_cpt p),
    fun p q hpq => (hV_pw hpq).mono (hS_V p) (hS_V q),
    (swFinalInstA03B_lf_pullback_partner Sel (fun i => Set.range (G.C i).disc.framing) G.lf).subset hS_fr,
    hS_fr,
    fun p => (hV_disj p).mono_left (hS_V p),
    fun p u hlo hhi hx => hV_ann p u hlo hhi (hS_V p hx),
    fun p z hzy hzp => (hV_other p z hzy hzp).mono_left (hS_V p),
    fun p x hx => by
      change Φ_sp p (Φ_ch p x) = x
      rw [hΦch_fix p x fun h => hx (Or.inl h), hΦsp_fix p x fun h => hx (Or.inr h)],
    fun p x hx => by
      change Φ_sp p (Φ_ch p x) ∈ B_ch p ∪ B_sp p
      have hmid : Φ_ch p x ∈ B_ch p ∪ B_sp p := by
        by_cases hc : x ∈ B_ch p
        · exact Or.inl (hΦch_map p hc)
        · rw [hΦch_fix p x hc]; exact hx
      by_cases hs : Φ_ch p x ∈ B_sp p
      · exact Or.inr (hΦsp_map p hs)
      · rw [hΦsp_fix p _ hs]; exact hmid,
    fun p x => (hΦsp_pres p (Φ_ch p x)).trans (hΦch_pres p x),
    fun p => lt_min (lt_min (hδch0 p) (hδsp0 p)) (hδw0 p),
    fun p w hw => by
      have hw_ch : ‖w‖ ≤ δ_ch p := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hw_sp : ‖w‖ ≤ δ_sp p := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hw_w : ‖w‖ ≤ δ_w p := hw.trans (min_le_right _ _)
      change Φ_sp p (Φ_ch p _) = _ ∧ Φ_sp p (Φ_ch p _) ∈ W_tgt p
      rw [hΦch_act p w hw_ch, ← (hα_ring p).2.2, hΦsp_act p w hw_sp]
      exact ⟨rfl, hδw_in p w hw_w⟩⟩

end CorePreservingRouting

#print axioms Poincare4DModern.Core.swFinalInstA_corePreserving_spiralRouting

end Poincare4DModern.Core
