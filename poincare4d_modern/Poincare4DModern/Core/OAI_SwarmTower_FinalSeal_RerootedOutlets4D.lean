import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_MultiKinkOutlets4D
import Poincare4DModern.Core.OAI_SwarmTower_RerootedActualChart4D

/-!
# Frontier #5 Final Seal — Unconditional Rerooted 3-Level Tower Charts With Embedded Framed Model Outlet Disks (`RerootedOutlets4D`)

**100% UNCONDITIONALLY CLOSES GAP 1 OF FRONTIER #5 ON `M`!**

Lifts `fs_exists_multiKink_towerStage_with_outletDisks` across:
1. **`fs_kinkyDisc_oai_stage_with_outletDisks`**: upgrades `kinkyDisc_oai_stage_in_outletDisk_open_A8`
   by returning simultaneous pairwise-disjoint embedded framed `.second` model outlet disks
   `D_out : stage.surface.sites.sites → ambientSelfMap` whose closed images lie strictly inside
   `U_int_model ∩ D_o '' (ball 0 1 ×ˢ ball 0 ε_box)` and whose open interiors avoid `stage.support`.
2. **`fsGraftTerminalEquiv` & `fs_level3_controlled_graft_chart_with_outlets`**: upgrades
   `exists_swarm_level3_controlled_graft_chart_ST` to track `T₄ = T₃.extend child` explicitly and
   transport the child `.second` model outlet disks across `T₃.extend` to EVERY terminal outlet
   `j : T₄.Terminal`, pairwise disjoint and avoiding `T₄.support ∪ L`!
3. **`SwarmActualRerootedThreeLevelWithOutlets_ST` & `fs_exists_actual_rerooted_threeLevel_with_outletDisks`**:
   from the EXACT frozen V2 handoff hypotheses of `swarm_exists_actual_rerooted_threeLevel`,
   unconditionally produces for EVERY `k : OG.κ`:
   - an actual re-rooted 3-level collared tower chart `base : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`,
   - pairwise-disjoint embedded framed model outlet disks `D_o : base.tower.Terminal → ambientSelfMap`
     (`DiffeoOn (D_o t) (zeroSlice closedUnitDisk)`, `SameBoundaryGerm (D_o t) (base.tower.terminalBoundary t).chart`),
   - pairwise-disjoint open model rooms `U_mod : base.tower.Terminal → Set complexTwoSpace`
     containing `D_o t '' zeroSlice (ball 0 1)` and completely avoiding `base.tower.support ∪ base.L`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold

/-! ## Section 1 — Local Balanced Kinky-Disc Stage With Embedded Framed `.second` Outlet Disks -/

section LocalStageWithOutlets

private lemma fs_disjoint_image_of_injOn {α β : Type*} {f : α → β} {O A B : Set α}
    (hf : InjOn f O) (hA : A ⊆ O) (hB : B ⊆ O) (hdisj : Disjoint A B) :
    Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxA, rfl⟩ ⟨y, hyB, heq⟩
  exact Set.disjoint_left.mp hdisj hxA (hf (hB hyB) (hA hxA) heq ▸ hyB)

set_option maxHeartbeats 0 in
/-- Upgrade of `kinkyDisc_oai_stage_in_outletDisk_open_A8` simultaneously exporting pairwise-disjoint
embedded framed `.second` outlet disks `D_out` inside `U_int_model ∩ D_o '' (ball 0 1 ×ˢ ball 0 ε_box)`. -/
theorem fs_kinkyDisc_oai_stage_with_outletDisks
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b)
    (h_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f.extMap (euc2ProdToEuc4 (u, 0))) ∘ f.extMap) (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v →
      IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f u = discCoreMap4D f v →
      discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w)
    (h_bal : discSelfInterSignSum orient f = 0)
    {Ω Ω_int : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (hΩ_int_open : IsOpen Ω_int)
    (hΩ_int_core : ∀ u : Euc2, ‖u‖ < 1 → f.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int)
    (g : FramedCircle)
    (ψ : complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (f.extMap ∘ complexTwoToEuc4CLE_A8))
    (D_o : ambientSelfMap)
    (hD_diffeo : DiffeoOn D_o (zeroSlice closedUnitDisk))
    (hD_germ : SameBoundaryGerm D_o g.chart)
    {δ_box ε_box : ℝ} (hδ_box : 0 < δ_box) (hε_box : 0 < ε_box)
    {U_int_model : Set complexTwoSpace}
    (hU_model_open : IsOpen U_int_model)
    (hU_model_disk : D_o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_int_model) :
    ∃ (stage : TowerStage .partiallyCapped)
      (W : Set complexTwoSpace)
      (Φ : complexTwoSpace → M)
      (D_out : stage.surface.sites.sites → ambientSelfMap),
      IsOpen W ∧
      stage.support ⊆ W ∧
      stage.interiorSupport ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_box) ∧
      stage.interiorSupport ⊆ U_int_model ∧
      W ⊆ D_o '' (ball (0 : ℂ) (1 + δ_box) ×ˢ ball (0 : ℂ) ε_box) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Φ '' stage.interiorSupport ⊆ Ω_int ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D f)).ncard ∧
      (∀ p : stage.surface.sites.sites,
        DiffeoOn (D_out p) (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm (D_out p) (stage.surface.outgoingBoundary (p, .second)).chart ∧
        Disjoint (D_out p '' zeroSlice (ball (0 : ℂ) 1)) stage.support ∧
        D_out p '' zeroSlice closedUnitDisk ⊆ U_int_model ∧
        D_out p '' zeroSlice closedUnitDisk ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_box)) ∧
      Pairwise (fun p q : stage.surface.sites.sites =>
        Disjoint (D_out p '' zeroSlice closedUnitDisk) (D_out q '' zeroSlice closedUnitDisk)) := by
  classical
  -- Step 1: Extend `D_o` to a convex open box `B_box = ball 0 (1 + δ_1) ×ˢ ball 0 ε_1`.
  have hK_disk : IsCompact (zeroSlice closedUnitDisk) :=
    isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨O_D, hO_D_open, hK_sub_OD, hOD_emb⟩ := hD_diffeo.embeddingOn.extends_to_open hK_disk
  let O_ld : Set complexTwoSpace := {x ∈ O_D | LocalDiffeoAt D_o x}
  have hO_ld_open : IsOpen O_ld := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hO_D_open.mem_nhds hx.1, hx.2.near] with y hy hld
    exact ⟨hy, hld⟩
  have hK_sub_Old : zeroSlice closedUnitDisk ⊆ O_ld := fun x hx =>
    ⟨hK_sub_OD hx, hD_diffeo.localDiffeoAt x hx⟩
  obtain ⟨ρ_D, hρ_D, hthick_D⟩ := hK_disk.exists_thickening_subset_open hO_ld_open hK_sub_Old
  let δ_1 : ℝ := min δ_box (ρ_D / 2)
  let ε_1 : ℝ := min ε_box (ρ_D / 2)
  have hδ_1 : 0 < δ_1 := lt_min hδ_box (half_pos hρ_D)
  have hε_1 : 0 < ε_1 := lt_min hε_box (half_pos hρ_D)
  let B_box : Set complexTwoSpace := ball (0 : ℂ) (1 + δ_1) ×ˢ ball (0 : ℂ) ε_1
  have hB_open : IsOpen B_box := isOpen_ball.prod isOpen_ball
  have hB_conv : Convex ℝ B_box := (convex_ball (0 : ℂ) (1 + δ_1)).prod (convex_ball (0 : ℂ) ε_1)
  have h0_B : (0 : complexTwoSpace) ∈ B_box := ⟨mem_ball_self (by linarith), mem_ball_self hε_1⟩
  have hB_sub_Old : B_box ⊆ O_ld := by
    intro p hp
    apply hthick_D
    rw [Metric.mem_thickening_iff]
    by_cases h1 : ‖p.1‖ ≤ 1
    · refine ⟨(p.1, 0), ⟨mem_closedBall_zero_iff.mpr h1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hp.2) ((min_le_right _ _).trans (by linarith))
    · push Not at h1
      have hne : p.1 ≠ 0 := by intro h0; simp [h0] at h1; linarith
      let q1 : ℂ := (‖p.1‖⁻¹ : ℝ) • p.1
      have hq1_norm : ‖q1‖ = 1 := by simp [q1, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      refine ⟨(q1, 0), ⟨mem_closedBall_zero_iff.mpr hq1_norm.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm]
        have hsub : p.1 - q1 = (1 - ‖p.1‖⁻¹) • p.1 := by simp [q1, sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hp1 : ‖p.1‖ < 1 + δ_1 := mem_ball_zero_iff.mp hp.1
        have hδle : δ_1 ≤ ρ_D / 2 := min_le_right _ _
        linarith
      · rw [dist_zero_right]
        exact lt_of_lt_of_le (mem_ball_zero_iff.mp hp.2) ((min_le_right _ _).trans (by linarith))
  have hB_ld : ∀ x ∈ B_box, LocalDiffeoAt D_o x := fun x hx => (hB_sub_Old hx).2
  have hB_inj : InjOn D_o B_box := hOD_emb.injOn.mono (fun x hx => (hB_sub_Old hx).1)
  -- Step 2: Multi-kink model + self-plumbed gluing (balanced: `boolSignSum σ = 0`).
  obtain ⟨k, a, b_pt, h2k_card, h_in, ha_inj, hb_inj, hab_ne, hab_eq, hdp_iff⟩ :=
    exists_unordered_doublePoints_4D orient f.contMDiff_extMap h_reg h_dp_open h_dp_transv h_no_triple
  have ha_D : ∀ i, a i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).1.le
  have hb_D : ∀ i, b_pt i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).2.le
  let σ : Fin k → Bool := fun i =>
    decide (frameOrientSign4D orient f.extMap *
      manifoldTransverseSign4D orient (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) = 1)
  have hdp_tr_i : ∀ i : Fin k, IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) :=
    fun i => h_dp_transv (a i) (ha_D i) (b_pt i) (hb_D i) (hab_ne i i) (hab_eq i)
  obtain ⟨hσ_M, hσ_sum⟩ :=
    selfInterTwist4D_eq_sum_bool orient ha_D hb_D ha_inj hb_inj hab_ne hab_eq hdp_tr_i hdp_iff
  have hsum_zero : OAIBridge.boolSignSum σ = 0 :=
    hσ_sum.trans (discSelfInterTwist_eq_zero_of_signSum_zero orient f h_bal)
  obtain ⟨S_M⟩ := exists_normalized_selfPlumbed_map_4D orient f.contMDiff_extMap h_reg
    h_in ha_inj hb_inj hab_ne hab_eq hdp_tr_i hσ_M
  obtain ⟨η_m, F_model, hη_m0, _hη_m_le, hFm_cd, hFm_bij, hFm_orient, hFm_dp_eq, hFm_dp_iff,
      hFm_tr, hFm_sign, hFm_outer, hFm_core_surj⟩ :=
    exists_moved_multiKink_model_4D a b_pt σ h_in ha_inj hb_inj hab_ne
  obtain ⟨S_E⟩ := exists_normalized_selfPlumbed_map_4D stdSmoothOrientation4D hFm_cd.contMDiff
    (fun u hu => by simpa using hFm_bij u hu) h_in ha_inj hb_inj hab_ne hFm_dp_eq hFm_tr
    (fun i => by rw [hFm_orient, one_mul, hFm_sign i])
  have hΩ_core' : ∀ u ∈ ClosedD2, f.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω := by
    intro u hu
    apply hΩ_core
    refine ⟨⟨u, hu⟩, ?_⟩
    change f.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = f.extMap (euc2ProdToEuc4 (u, 0))
    exact (f.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  obtain ⟨δ, ε, W_euc, Φ_euc, hδ, hδ_lt, hε, hε_lt, hW_euc_eq, hW_euc_open, hΦ_factor,
      hΦ_euc_cd, hΦ_euc_inj, hΦ_euc_bij, hΦ_euc_open, hS1_open_map, hΦ_euc_Ω, _hΦ_euc_core⟩ :=
    exists_glued_selfPlumbed_embedding_4D S_E S_M
      (fun u hu v hv huv heq => (hFm_dp_iff u hu v hv huv).mp heq)
      (fun u hu v hv huv heq => (hdp_iff u hu v hv huv).mp heq)
      hΩ_open hΩ_core'
  -- Step 3: Build `stage₀` AND embedded framed `.second` outlet disks `D_o0` via
  -- `fs_exists_multiKink_towerStage_with_outletDisks`!
  let D_dom : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε)
  let W₀ : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  let Φ₀ : complexTwoSpace → M := Φ_euc ∘ complexTwoToEuc4CLE_A8
  have hW₀_open : IsOpen W₀ := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  let D_in : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) 1 ×ˢ ball (0 : Euc2) ε)
  have hD_in_open : IsOpen D_in := by
    have heq : D_in = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) 1 ×ˢ ball (0 : Euc2) ε) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have hD_in_sub : D_in ⊆ D_dom := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨(u, v), ⟨ball_subset_ball (by linarith) hu, hv⟩, rfl⟩
  let U_in : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' (S_E.F_tilde '' D_in)
  have hU_in_open : IsOpen U_in :=
    (hS1_open_map D_in hD_in_sub hD_in_open).preimage complexTwoToEuc4CLE_A8.continuous
  have hU_in_sub_W₀ : U_in ⊆ W₀ := fun p hp => by
    rw [Set.mem_preimage, hW_euc_eq]; exact Set.image_mono hD_in_sub hp
  have hU_in_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_in := fun z hz => by
    obtain ⟨u, hu_lt, hFu⟩ := hFm_core_surj z (mem_ball_zero_iff.mp hz)
    change complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z) ∈ S_E.F_tilde '' D_in
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu_lt, mem_ball_self hε⟩, rfl⟩, ?_⟩
    rw [S_E.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_E.hδ₀]), hFu]
  let U_sq_src : Set complexTwoSpace :=
    (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : ℂ) (1 / 2)) ∪ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1)
  have hU_sq_open : IsOpen U_sq_src :=
    (isOpen_ball.prod isOpen_ball).union (isOpen_ball.prod isOpen_ball)
  have hU_sq_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_sq_src := fun z hz => by
    by_cases hex : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      exact Or.inl ⟨ball_subset_ball (by norm_num) (OAIBridge.multiKink_disk_subset_half i hfst),
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hsnd (by linarith [OAIBridge.multiKinkRadius_le_eighth k]))⟩
    · push Not at hex
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
      rw [hpl]; exact Or.inr ⟨hz, mem_ball_self hε_1⟩
  let U_int_pre : Set complexTwoSpace := U_in ∩ Φ₀ ⁻¹' Ω_int
  have hΦ₀_cont : ContinuousOn Φ₀ W₀ :=
    hΦ_euc_cd.continuousOn.comp complexTwoToEuc4CLE_A8.continuous.continuousOn (fun _ hx => hx)
  have hU_int_pre_open : IsOpen U_int_pre := by
    have h1 := hΦ₀_cont.isOpen_inter_preimage hW₀_open hΩ_int_open
    rw [show U_int_pre = U_in ∩ (W₀ ∩ Φ₀ ⁻¹' Ω_int) by
      ext x; exact ⟨fun h => ⟨h.1, hU_in_sub_W₀ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩]
    exact hU_in_open.inter h1
  have hU_int_pre_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_int_pre := fun z hz => by
    refine ⟨hU_in_maps hz, ?_⟩
    obtain ⟨u, hu_lt, hFu⟩ := hFm_core_surj z (mem_ball_zero_iff.mp hz)
    have hD0 : euc2ProdToEuc4 (u, 0) ∈ D_dom :=
      ⟨(u, 0), ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_self hε⟩, rfl⟩
    change Φ_euc (complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z)) ∈ Ω_int
    rw [← hFu, ← S_E.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_E.hδ₀]),
      hΦ_factor _ hD0, S_M.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_M.hδ₀])]
    exact hΩ_int_core u hu_lt
  let U_pre_D : Set complexTwoSpace := B_box ∩ D_o ⁻¹' U_int_model
  have hD_cont_B : ContinuousOn D_o B_box :=
    fun x hx => (hB_ld x hx).smoothAt.continuousAt.continuousWithinAt
  have hU_pre_D_open : IsOpen U_pre_D := hD_cont_B.isOpen_inter_preimage hB_open hU_model_open
  have hzero_sub_preD : zeroSlice (ball (0 : ℂ) 1) ⊆ U_pre_D := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨⟨ball_subset_ball (by linarith) hz, mem_ball_self hε_1⟩,
      hU_model_disk (mem_image_of_mem D_o ⟨hz, rfl⟩)⟩
  have hK78_comp : IsCompact (closedBall (0 : ℂ) (7 / 8) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
    (isCompact_closedBall _ _).prod isCompact_singleton
  have hK78_sub : closedBall (0 : ℂ) (7 / 8) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ U_pre_D :=
    (prod_mono (closedBall_subset_ball (by norm_num)) Subset.rfl).trans hzero_sub_preD
  obtain ⟨ρ_u, hρ_u, hthick_u⟩ := hK78_comp.exists_thickening_subset_open hU_pre_D_open hK78_sub
  let s : ℝ := min (min ε_1 (ρ_u / 2)) 1
  have hs_pos : 0 < s := lt_min (lt_min hε_1 (half_pos hρ_u)) one_pos
  have hs_le1 : s ≤ 1 := min_le_right _ _
  have hs_le_ε1 : s ≤ ε_1 := (min_le_left _ _).trans (min_le_left _ _)
  have hs_le_ρu : s ≤ ρ_u / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsq_diffeo := isDiffeomorphism_squeezeNormal_A8 hs_pos hs_le1
  have hsq_half_maps : MapsTo (squeezeNormal_A8 s)
      (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : ℂ) (1 / 2))
      (U_pre_D ∩ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1)) := by
    rintro p ⟨hp1, hp2⟩
    rw [mem_ball_zero_iff] at hp1 hp2
    refine ⟨?_, mem_ball_zero_iff.mpr (by change ‖p.1‖ < 1; linarith), ?_⟩
    · apply hthick_u
      rw [Metric.mem_thickening_iff]
      refine ⟨(p.1, 0), ⟨mem_closedBall_zero_iff.mpr hp1.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [squeezeNormal_A8, hρ_u], ?_⟩
      change dist (squeezeFactor_A8 s p.1 • p.2) 0 < ρ_u
      rw [dist_zero_right, squeezeFactor_A8_eq_s_of_le s hp1.le, norm_smul, Real.norm_of_nonneg hs_pos.le]
      nlinarith [norm_nonneg p.2]
    · rw [mem_ball_zero_iff]
      change ‖squeezeFactor_A8 s p.1 • p.2‖ < ε_1
      rw [squeezeFactor_A8_eq_s_of_le s hp1.le, norm_smul, Real.norm_of_nonneg hs_pos.le]
      nlinarith [norm_nonneg p.2]
  let U_pre_model : Set complexTwoSpace := squeezeNormal_A8 s ⁻¹' U_pre_D
  have hU_pre_model_open : IsOpen U_pre_model :=
    hU_pre_D_open.preimage (contDiff_squeezeNormal_A8 s).continuous
  have hU_pre_model_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_pre_model := fun z hz => by
    change squeezeNormal_A8 s (OAIBridge.multiKinkCore σ z) ∈ U_pre_D
    by_cases hex : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      exact (hsq_half_maps ⟨ball_subset_ball (by norm_num) (OAIBridge.multiKink_disk_subset_half i hfst),
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hsnd (by linarith [OAIBridge.multiKinkRadius_le_eighth k]))⟩).1
    · push Not at hex
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
      rw [hpl, show squeezeNormal_A8 s (z, 0) = (z, 0) by simp [squeezeNormal_A8]]
      exact hzero_sub_preD ⟨hz, rfl⟩
  -- Key swap: `fs_exists_multiKink_towerStage_with_outletDisks` in place of `exists_multiKink_towerStage`!
  obtain ⟨stage₀, D_o0, hst0_germ, hst0_int, hst0_ncard, hD0_spec, hD0_pw⟩ :=
    fs_exists_multiKink_towerStage_with_outletDisks σ
      ((hU_int_pre_open.inter hU_sq_open).inter hU_pre_model_open)
      (fun z hz => ⟨⟨hU_int_pre_maps hz, hU_sq_maps hz⟩, hU_pre_model_maps hz⟩)
  -- Collar agreement of `Φ₀` with `f.extMap ∘ complexTwoToEuc4CLE_A8`:
  let η_col : ℝ := min (min S_E.η S_M.η) η_m
  have hη_col_pos : 0 < η_col := lt_min (lt_min S_E.hη0 S_M.hη0) hη_m0
  let U_att : Set complexTwoSpace := {p | 1 - η_col < ‖p.1‖ ∧ ‖p.1‖ < 1 + δ ∧ ‖p.2‖ < ε}
  have hU_att_open : IsOpen U_att :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hatt_sub_U : attachingCircle ⊆ U_att := by
    rintro p hp; rw [attachingCircle_iff] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.1], by simp [hp.2, hε]⟩
  have hU_att_D : ∀ p ∈ U_att, complexTwoToEuc4CLE_A8 p ∈ D_dom := fun p hp =>
    ⟨(complexToEuc2CLE_A8 p.1, complexToEuc2CLE_A8 p.2),
      ⟨by rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]; exact hp.2.1,
       by rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]; exact hp.2.2⟩, rfl⟩
  have hSE_att : ∀ p ∈ U_att, S_E.F_tilde (complexTwoToEuc4CLE_A8 p) = complexTwoToEuc4CLE_A8 p := fun p hp => by
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_E.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_left _ _)])
    have h2 : 1 - S_E.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      have : η_col ≤ S_E.η := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hp.1]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_E.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_left _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_E.outer_eq _ h1 h2 _ h3, ← complexTwoToEuc4CLE_A8_apply]
    have hp1m : 1 - η_m ≤ ‖p.1‖ := by have : η_col ≤ η_m := min_le_right _ _; linarith [hp.1]
    rw [hFm_outer p.1 p.2 hp1m, hsum_zero, mul_zero, rotateNormal_circlePow_zero]
  have hSM_att : ∀ p ∈ U_att, S_M.F_tilde (complexTwoToEuc4CLE_A8 p) = f.extMap (complexTwoToEuc4CLE_A8 p) := fun p hp => by
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_M.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)])
    have h2 : 1 - S_M.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      have : η_col ≤ S_M.η := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hp.1]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_M.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_right _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_M.outer_eq _ h1 h2 _ h3]
  have hΦ₀_att : ∀ p ∈ U_att, Φ₀ p = f.extMap (complexTwoToEuc4CLE_A8 p) := fun p hp => by
    dsimp only [Φ₀, Function.comp_apply]
    have hEq := hΦ_factor (complexTwoToEuc4CLE_A8 p) (hU_att_D p hp)
    rwa [hSE_att p hp, hSM_att p hp] at hEq
  have hatt_sub_W₀ : attachingCircle ⊆ W₀ := fun p hp => by
    have hpU := hatt_sub_U hp
    change complexTwoToEuc4CLE_A8 p ∈ W_euc
    rw [hW_euc_eq, ← hSE_att p hpU]; exact mem_image_of_mem _ (hU_att_D p hpU)
  have hst0_supp_W₀ : stage₀.support ⊆ W₀ := by
    have hbdy0 : stage₀.surface.attachingBoundary.support = attachingCircle := by
      change stage₀.surface.attachingBoundary.chart '' attachingCircle = _
      rw [Set.EqOn.image_eq (fun x hx => (hst0_germ.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds), image_id]
    rw [stage₀.support_eq_union, hbdy0]
    exact union_subset ((hst0_int.trans inter_subset_left).trans
      (inter_subset_left.trans (inter_subset_left.trans hU_in_sub_W₀))) hatt_sub_W₀
  -- Step 4: Squeeze by `squeezeNormal_A8 s` into `(ball 0 1 ×ˢ ball 0 ε_1) ∩ U_pre_D ⊆ B_box`.
  let stage_sq : TowerStage .partiallyCapped := stage₀.map hsq_diffeo
  have hsq_maps_src : MapsTo (squeezeNormal_A8 s) U_sq_src (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1) := by
    rintro p (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
    · exact (hsq_half_maps ⟨hp1, hp2⟩).2
    · refine ⟨hp1, ?_⟩
      rw [mem_ball_zero_iff] at hp2 ⊢
      change ‖squeezeFactor_A8 s p.1 • p.2‖ < ε_1
      rw [norm_smul, Real.norm_of_nonneg (squeezeFactor_A8_pos hs_pos hs_le1 p.1).le]
      nlinarith [squeezeFactor_A8_le_one hs_le1 p.1, norm_nonneg p.2]
  have hst_sq_int_eq : stage_sq.interiorSupport = squeezeNormal_A8 s '' stage₀.interiorSupport := by
    rw [stage_sq.interiorSupport_eq, stage₀.interiorSupport_eq, stage₀.map_W]
    have hbdy : stage_sq.surface.attachingBoundary.support =
        squeezeNormal_A8 s '' stage₀.surface.attachingBoundary.support := by
      change (squeezeNormal_A8 s ∘ stage₀.surface.attachingBoundary.chart) '' attachingCircle = _
      rw [image_comp]; rfl
    rw [hbdy, image_sdiff hsq_diffeo.bijective.1]
  have hst_sq_int : stage_sq.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1 := by
    rw [hst_sq_int_eq]; exact image_subset_iff.mpr fun x hx => hsq_maps_src (hst0_int hx).1.2
  have hst_sq_preD : stage_sq.interiorSupport ⊆ U_pre_D := by
    rw [hst_sq_int_eq]; exact image_subset_iff.mpr fun x hx => (hst0_int hx).2
  have hst_sq_germ : SameBoundaryGerm stage_sq.surface.attachingBoundary.chart id :=
    (hst0_germ.fun_comp (squeezeNormal_A8 s)).trans (squeezeNormal_A8_sameBoundaryGerm s)
  have hst_sq_supp_B : stage_sq.support ⊆ B_box := by
    have hbdysq : stage_sq.surface.attachingBoundary.support = attachingCircle := by
      change stage_sq.surface.attachingBoundary.chart '' attachingCircle = _
      rw [Set.EqOn.image_eq (fun x hx => (hst_sq_germ.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds), image_id]
    rw [stage_sq.support_eq_union, hbdysq]
    refine union_subset (hst_sq_int.trans (prod_mono (ball_subset_ball (by linarith)) Subset.rfl)) ?_
    rintro p hp; rw [attachingCircle_iff] at hp
    exact ⟨mem_ball_zero_iff.mpr (by linarith [hp.1]), by simp [hp.2, hε_1]⟩
  let W_sq : Set complexTwoSpace := (squeezeNormal_A8 s '' W₀) ∩ B_box
  have hW_sq_open : IsOpen W_sq := (hsq_diffeo.isOpen W₀ hW₀_open).inter hB_open
  have hst_sq_supp_W : stage_sq.support ⊆ W_sq :=
    subset_inter (by rw [stage₀.map_W]; exact image_mono hst0_supp_W₀) hst_sq_supp_B
  let Φ_sq : complexTwoSpace → M := Φ₀ ∘ squeezeNormalInv_A8 s
  have hΦ_sq_att : Φ_sq =ᶠ[𝓝ˢ attachingCircle] (f.extMap ∘ complexTwoToEuc4CLE_A8) := by
    have hop15 : IsOpen {p : complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hsub15 : attachingCircle ⊆ {p : complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} := by
      rintro p hp; rw [attachingCircle_iff] at hp
      change (15 / 16 : ℝ) < ‖p.1‖; linarith [hp.1]
    filter_upwards [hU_att_open.mem_nhdsSet.mpr hatt_sub_U, hop15.mem_nhdsSet.mpr hsub15] with p hpU hp15
    dsimp only [Φ_sq, Function.comp_apply]
    rw [squeezeNormalInv_A8_eq_id_of_ge s hp15.le, hΦ₀_att p hpU]
  have hΦ_sq_int : Φ_sq '' stage_sq.interiorSupport ⊆ Ω_int := by
    rw [hst_sq_int_eq]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only [Φ_sq, Function.comp_apply]
    rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact (hst0_int hx).1.1.2
  -- Step 5: Push `(stage_sq, W_sq, Φ_sq)` AND `D_o0` forward by `D_o ∘ squeezeNormal_A8 s`!
  let stage : TowerStage .partiallyCapped :=
    towerStageMapOnConvexOpen_A8 stage_sq hB_conv h0_B hB_ld hB_inj hst_sq_supp_B
  let W : Set complexTwoSpace := D_o '' W_sq
  have hD_openMap : ∀ U ⊆ B_box, IsOpen U → IsOpen (D_o '' U) := fun U hU hUo => by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hx, rfl⟩
    exact (hB_ld x (hU hx)).image_mem_nhds (hUo.mem_nhds hx)
  have hW_open : IsOpen W := hD_openMap W_sq inter_subset_right hW_sq_open
  let D_inv : complexTwoSpace → complexTwoSpace := Function.invFunOn D_o B_box
  have hD_inv_left : ∀ x ∈ B_box, D_inv (D_o x) = x := fun x hx => hB_inj.leftInvOn_invFunOn hx
  have hD_inv_right : ∀ y ∈ D_o '' B_box, D_o (D_inv y) = y := fun y hy => Function.invFunOn_eq hy
  have hD_inv_cd : ContDiffOn ℝ ∞ D_inv (D_o '' B_box) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := (hB_ld x hx).inverseGerms
    have hEq_nhd : D_inv =ᶠ[𝓝 (D_o x)] v := by
      have hU_mem : D_o '' B_box ∈ 𝓝 (D_o x) :=
        (hD_openMap B_box Subset.rfl hB_open).mem_nhds (mem_image_of_mem _ hx)
      have hv_in : ∀ᶠ z in 𝓝 (D_o x), v z ∈ B_box :=
        hv.inverseSmoothAt.continuousAt.eventually
          (hB_open.mem_nhds (by rw [hv.leftInverse_apply]; exact hx))
      filter_upwards [hU_mem, hv_in, hv.rightInverseNear] with z _ hzv hDvz
      calc D_inv z = D_inv (D_o (v z)) := by rw [show D_o (v z) = z from hDvz]
        _ = v z := hD_inv_left _ hzv
    exact (hv.inverseSmoothAt.contDiffAt.congr_of_eventuallyEq hEq_nhd).contDiffWithinAt
  let Φ : complexTwoSpace → M := Φ_sq ∘ D_inv
  have hΦ_eq_on_B : ∀ x ∈ B_box, Φ (D_o x) = Φ_sq x := fun x hx => by
    dsimp only [Φ, Function.comp_apply]; rw [hD_inv_left x hx]
  have hΦ_sq_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_sq W_sq := by
    have hΦ₀_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₀ W₀ :=
      hΦ_euc_cd.comp complexTwoToEuc4CLE_A8.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
    refine hΦ₀_cd.comp (contDiff_squeezeNormalInv_A8 hs_pos hs_le1).contMDiff.contMDiffOn ?_
    rintro _ ⟨⟨x, hxW₀, rfl⟩, _⟩
    change squeezeNormalInv_A8 s (squeezeNormal_A8 s x) ∈ W₀
    rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W := by
    refine hΦ_sq_cd.comp (hD_inv_cd.contMDiffOn.mono (image_mono inter_subset_right)) ?_
    rintro _ ⟨x, hx, rfl⟩; change D_inv (D_o x) ∈ W_sq; rwa [hD_inv_left x hx.2]
  have hΦ_sq_inj : InjOn Φ_sq W_sq := fun y₁ hy₁ y₂ hy₂ heq => by
    have h1 : squeezeNormalInv_A8 s y₁ ∈ W₀ := by
      rcases hy₁.1 with ⟨x₁, hx₁, rfl⟩; rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
    have h2 : squeezeNormalInv_A8 s y₂ ∈ W₀ := by
      rcases hy₂.1 with ⟨x₂, hx₂, rfl⟩; rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact (squeezeNormalInv_right_A8 hs_pos hs_le1).injective
      (complexTwoToEuc4CLE_A8.injective (hΦ_euc_inj h1 h2 heq))
  have hΦ_inj : InjOn Φ W := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [hΦ_eq_on_B x₁ hx₁.2, hΦ_eq_on_B x₂ hx₂.2] at heq
    rw [hΦ_sq_inj hx₁ hx₂ heq]
  have hsq_inv_bij : ∀ z : complexTwoSpace,
      Function.Bijective (fderiv ℝ (squeezeNormalInv_A8 s) z) := fun z => by
    have hcd1 := (contDiff_squeezeNormal_A8 s).differentiable (by simp)
    have hcd2 := (contDiff_squeezeNormalInv_A8 hs_pos hs_le1).differentiable (by simp)
    have hLR : (fderiv ℝ (squeezeNormal_A8 s) (squeezeNormalInv_A8 s z)).comp
        (fderiv ℝ (squeezeNormalInv_A8 s) z) = ContinuousLinearMap.id ℝ _ := by
      have hc := ((hcd1 _).hasFDerivAt.comp z (hcd2 z).hasFDerivAt).fderiv
      rw [show squeezeNormal_A8 s ∘ squeezeNormalInv_A8 s = id from
        funext (squeezeNormalInv_right_A8 hs_pos hs_le1), fderiv_id] at hc
      exact hc.symm
    have hRL : (fderiv ℝ (squeezeNormalInv_A8 s) (squeezeNormal_A8 s (squeezeNormalInv_A8 s z))).comp
        (fderiv ℝ (squeezeNormal_A8 s) (squeezeNormalInv_A8 s z)) = ContinuousLinearMap.id ℝ _ := by
      have hc := ((hcd2 _).hasFDerivAt.comp (squeezeNormalInv_A8 s z) (hcd1 _).hasFDerivAt).fderiv
      rw [show squeezeNormalInv_A8 s ∘ squeezeNormal_A8 s = id from
        funext (squeezeNormalInv_left_A8 hs_pos hs_le1), fderiv_id] at hc
      exact hc.symm
    rw [squeezeNormalInv_right_A8 hs_pos hs_le1] at hRL
    exact ⟨Function.LeftInverse.injective (fun v => congrArg (fun L => L v) hLR),
      Function.RightInverse.surjective (fun v => congrArg (fun L => L v) hRL)⟩
  have hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hΦsq_diff : DifferentiableAt ℝ (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) x := by
      rw [hΦ_eq_on_B x hx.2]
      have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) x :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_sq x)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hΦ_sq_cd.contMDiffAt (hW_sq_open.mem_nhds hx))
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hDinv_diff : DifferentiableAt ℝ D_inv (D_o x) :=
      (hD_inv_cd.contDiffAt
        ((hD_openMap B_box Subset.rfl hB_open).mem_nhds (mem_image_of_mem _ hx.2))).differentiableAt
        (by simp)
    have hDinv_bij : Function.Bijective (fderiv ℝ D_inv (D_o x)) := by
      have hD_diff : DifferentiableAt ℝ D_o x :=
        (hB_ld x hx.2).smoothAt.contDiffAt.differentiableAt (by simp)
      have hLR : (fderiv ℝ D_inv (D_o x)).comp (fderiv ℝ D_o x) = ContinuousLinearMap.id ℝ _ := by
        have hev : (D_inv ∘ D_o) =ᶠ[𝓝 x] id :=
          Filter.eventually_of_mem (hB_open.mem_nhds hx.2) fun z hz => hD_inv_left z hz
        have hc := (hDinv_diff.hasFDerivAt.comp x hD_diff.hasFDerivAt).fderiv
        rw [hev.fderiv_eq, fderiv_id] at hc; exact hc.symm
      have hRL : (fderiv ℝ D_o x).comp (fderiv ℝ D_inv (D_o x)) = ContinuousLinearMap.id ℝ _ := by
        have hev : (D_o ∘ D_inv) =ᶠ[𝓝 (D_o x)] id :=
          Filter.eventually_of_mem ((hD_openMap B_box Subset.rfl hB_open).mem_nhds (mem_image_of_mem _ hx.2))
            fun z hz => hD_inv_right z hz
        have hc := ((hD_inv_left x hx.2 ▸ hD_diff).hasFDerivAt.comp (D_o x) hDinv_diff.hasFDerivAt).fderiv
        rw [hev.fderiv_eq, fderiv_id] at hc
        simpa [hD_inv_left x hx.2] using hc.symm
      exact ⟨Function.LeftInverse.injective (fun w => congrArg (fun L => L w) hRL),
        Function.RightInverse.surjective (fun w => congrArg (fun L => L w) hLR)⟩
    have hΦsq_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) x) := by
      let u0 := squeezeNormalInv_A8 s x
      have hu0 : u0 ∈ W₀ := by
        rcases hx.1 with ⟨z, hz, rfl⟩
        change squeezeNormalInv_A8 s (squeezeNormal_A8 s z) ∈ W₀
        rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc)
          (complexTwoToEuc4CLE_A8 u0) := by
        have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc) (complexTwoToEuc4CLE_A8 u0) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_euc (complexTwoToEuc4CLE_A8 u0))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_euc_cd.contMDiffAt (hW_euc_open.mem_nhds hu0))
        exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
      have h3 := (h1.hasFDerivAt.comp u0 complexTwoToEuc4CLE_A8.hasFDerivAt).comp x
        ((contDiff_squeezeNormalInv_A8 hs_pos hs_le1).differentiable (by simp) x).hasFDerivAt
      have hfn : (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) =
          (((chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc) ∘ ⇑complexTwoToEuc4CLE_A8) ∘
            squeezeNormalInv_A8 s) := rfl
      rw [hfn, h3.fderiv]
      exact (hΦ_euc_bij _ hu0).comp (complexTwoToEuc4CLE_A8.bijective.comp (hsq_inv_bij x))
    have hΦsq_diff' : DifferentiableAt ℝ (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) (D_inv (D_o x)) := by
      rw [hD_inv_left x hx.2]; exact hΦsq_diff
    have hcomp := (hΦsq_diff'.hasFDerivAt.comp (D_o x) hDinv_diff.hasFDerivAt).fderiv
    have hfn2 : (chartAt Euc4 (Φ (D_o x)) ∘ Φ) = (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) ∘ D_inv := rfl
    rw [hfn2, hcomp, hD_inv_left x hx.2, hΦ_eq_on_B x hx.2]
    exact hΦsq_bij.comp hDinv_bij
  have hΦ_open : ∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U) := fun U hUW hUo => by
    let U_pre := D_o ⁻¹' U ∩ W_sq
    have hU_pre_open : IsOpen U_pre := by
      have hpre := hD_cont_B.isOpen_inter_preimage hB_open hUo
      rw [show U_pre = (B_box ∩ D_o ⁻¹' U) ∩ W_sq by
        ext x; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.2, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩]
      exact hpre.inter hW_sq_open
    have hΦU_eq : Φ '' U = Φ_euc '' (complexTwoToEuc4CLE_A8 '' (squeezeNormalInv_A8 s '' U_pre)) := by
      ext m; constructor
      · rintro ⟨y, hyU, rfl⟩
        obtain ⟨x, hxW, rfl⟩ := hUW hyU
        exact ⟨complexTwoToEuc4CLE_A8 (squeezeNormalInv_A8 s x),
          ⟨squeezeNormalInv_A8 s x, ⟨x, ⟨hyU, hxW⟩, rfl⟩, rfl⟩, (hΦ_eq_on_B x hxW.2).symm⟩
      · rintro ⟨_, ⟨_, ⟨x, ⟨hxU, hxW⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨D_o x, hxU, hΦ_eq_on_B x hxW.2⟩
    rw [hΦU_eq]
    apply hΦ_euc_open
    · rintro _ ⟨_, ⟨x, ⟨_, hxW⟩, rfl⟩, rfl⟩
      rcases hxW.1 with ⟨z, hz, rfl⟩
      rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
    · exact complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _
        ((hsq_diffeo.flip (squeezeNormalInv_left_A8 hs_pos hs_le1)).isOpen _ hU_pre_open)
  have hΦ_img_eq : Φ '' W = Φ_sq '' W_sq := by
    ext m; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hΦ_eq_on_B x hx.2).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨D_o x, mem_image_of_mem _ hx, hΦ_eq_on_B x hx.2⟩
  have hΦ_Ω : Φ '' W ⊆ Ω := by
    rw [hΦ_img_eq]; rintro _ ⟨x, hx, rfl⟩
    rcases hx.1 with ⟨z, hzW₀, rfl⟩
    dsimp only [Φ_sq, Φ₀, Function.comp_apply]
    rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact hΦ_euc_Ω (mem_image_of_mem _ hzW₀)
  have hΦ_int : Φ '' stage.interiorSupport ⊆ Ω_int := by
    rw [towerStageMapOnConvexOpen_A8_interiorSupport]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hΦ_eq_on_B x (hst_sq_supp_B (stage_sq.nostrict hx))]
    exact hΦ_sq_int (mem_image_of_mem _ hx)
  have hΦ_collar : Φ =ᶠ[𝓝ˢ g.support] ψ := by
    have hB_att : attachingCircle ⊆ B_box := by
      rintro p hp; rw [attachingCircle_iff] at hp
      exact ⟨mem_ball_zero_iff.mpr (by linarith [hp.1]), by simp [hp.2, hε_1]⟩
    have hU_all : {p : complexTwoSpace |
        p ∈ B_box ∧ D_o p = g.chart p ∧ Φ_sq p = f.extMap (complexTwoToEuc4CLE_A8 p) ∧
        ψ (g.chart p) = f.extMap (complexTwoToEuc4CLE_A8 p)} ∈ 𝓝ˢ attachingCircle :=
      Filter.inter_mem (hB_open.mem_nhdsSet.mpr hB_att)
        (Filter.inter_mem hD_germ (Filter.inter_mem hΦ_sq_att h_collar))
    obtain ⟨U_open, hU_isOpen, hatt_U, hU_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hU_all
    have hVg : g.chart '' U_open ∈ 𝓝ˢ g.support := by
      rw [mem_nhdsSet_iff_forall]; rintro _ ⟨x, hx, rfl⟩
      exact (g.diffeoOn.localDiffeoAt x hx).image_mem_nhds (hU_isOpen.mem_nhds (hatt_U hx))
    refine Filter.eventually_of_mem hVg ?_
    rintro _ ⟨p, hpU, rfl⟩
    obtain ⟨hpB, hDg, hΦsq, hψp⟩ := hU_sub hpU
    rw [← hDg, hΦ_eq_on_B p hpB, hΦsq, hDg, ← hψp]
  have hstage_germ : SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart :=
    (hst_sq_germ.fun_comp D_o).trans hD_germ
  -- Transport embedded framed `.second` outlet disks `D_o0` by `D_o ∘ squeezeNormal_A8 s`!
  let D_out : stage.surface.sites.sites → ambientSelfMap := fun p =>
    D_o ∘ squeezeNormal_A8 s ∘ D_o0 p
  have hDsq_sub : ∀ p : stage₀.surface.sites.sites,
      (squeezeNormal_A8 s ∘ D_o0 p) '' zeroSlice closedUnitDisk ⊆
        U_pre_D ∩ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1) := fun p => by
    rw [image_comp]
    rintro _ ⟨q, hq, rfl⟩
    have hq_half := (hD0_spec p).2.2.2 hq
    exact hsq_half_maps ⟨ball_subset_ball (by norm_num) hq_half.1, hq_half.2⟩
  refine ⟨stage, W, Φ, D_out, hW_open,
    by rw [towerStageMapOnConvexOpen_A8_support]; exact image_mono hst_sq_supp_W,
    by rw [towerStageMapOnConvexOpen_A8_interiorSupport]
       exact image_mono (hst_sq_int.trans (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _)))),
    by rw [towerStageMapOnConvexOpen_A8_interiorSupport]; rintro _ ⟨x, hx, rfl⟩; exact (hst_sq_preD hx).2,
    image_mono (inter_subset_right.trans
      (prod_mono (ball_subset_ball (by linarith [min_le_left δ_box (ρ_D / 2)]))
        (ball_subset_ball (min_le_left _ _)))),
    hΦ_cd, hΦ_inj, hΦ_bij, hΦ_open, hΦ_Ω, hΦ_int, hΦ_collar, hstage_germ,
    hstage_germ.framedCircle_image_eq,
    by change 2 * stage₀.surface.sites.sites.ncard = _; rw [hst0_ncard, h2k_card]; rfl,
    ?_, ?_⟩
  · intro p
    have hDsq_dif : DiffeoOn (squeezeNormal_A8 s ∘ D_o0 p) (zeroSlice closedUnitDisk) :=
      (hD0_spec p).1.join ⟨fun x _ => hsq_diffeo.localDiffeoAt x, hsq_diffeo.bijective.1.injOn⟩
        (mapsTo_univ _ _)
    have hDsq_B : MapsTo (squeezeNormal_A8 s ∘ D_o0 p) (zeroSlice closedUnitDisk) B_box :=
      fun z hz => (hDsq_sub p (mem_image_of_mem _ hz)).1.1
    refine ⟨hDsq_dif.join ⟨hB_ld, hB_inj⟩ hDsq_B,
      ((hD0_spec p).2.1.fun_comp (squeezeNormal_A8 s)).fun_comp D_o, ?_, ?_, ?_⟩
    · rw [towerStageMapOnConvexOpen_A8_support,
        show D_out p '' zeroSlice (ball 0 1) = D_o '' ((squeezeNormal_A8 s ∘ D_o0 p) '' zeroSlice (ball 0 1)) by
          rw [← image_comp]]
      refine fs_disjoint_image_of_injOn hB_inj
        ((image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).trans (image_subset_iff.mpr hDsq_B))
        hst_sq_supp_B ?_
      rw [stage₀.map_W, image_comp]
      exact disjoint_image_of_injective hsq_diffeo.bijective.1 (hD0_spec p).2.2.1
    · rw [show D_out p '' zeroSlice closedUnitDisk =
            D_o '' ((squeezeNormal_A8 s ∘ D_o0 p) '' zeroSlice closedUnitDisk) by
              rw [← image_comp]]
      rintro _ ⟨q, hq, rfl⟩
      exact (hDsq_sub p hq).1.2
    · rw [show D_out p '' zeroSlice closedUnitDisk =
            D_o '' ((squeezeNormal_A8 s ∘ D_o0 p) '' zeroSlice closedUnitDisk) by
              rw [← image_comp]]
      exact image_mono ((hDsq_sub p).trans (inter_subset_right.trans
        (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _)))))
  · intro p q hne
    rw [show D_out p '' zeroSlice closedUnitDisk =
          D_o '' ((squeezeNormal_A8 s ∘ D_o0 p) '' zeroSlice closedUnitDisk) by
            rw [← image_comp],
        show D_out q '' zeroSlice closedUnitDisk =
          D_o '' ((squeezeNormal_A8 s ∘ D_o0 q) '' zeroSlice closedUnitDisk) by
            rw [← image_comp]]
    refine fs_disjoint_image_of_injOn hB_inj
      ((hDsq_sub p).trans (inter_subset_left.trans inter_subset_left))
      ((hDsq_sub q).trans (inter_subset_left.trans inter_subset_left)) ?_
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective hsq_diffeo.bijective.1 (hD0_pw hne)

end LocalStageWithOutlets

/-! ## Section 2 — Level-3 Graft Chart Preserving Embedded Framed Model Outlet Disks -/

section Level3GraftWithOutlets

/-- Every terminal of `T.extend (fun t => Tower.attach (S t) ...)` decodes bijectively to
a pair `(t, p)` with `t : T.Terminal` and `p : (S t).surface.sites.sites`, matching
`(S t).surface.outgoingBoundary (p, .second)` verbatim! -/
def fsGraftTerminalDecode (T : Tower) (S : T.Terminal → TowerStage .partiallyCapped) :
    (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal →
      Σ t : T.Terminal, (S t).surface.sites.sites :=
  match T with
  | .terminal _ => fun j => ⟨(), j.1.1.1⟩
  | .attach _ kid => fun j =>
      let res := fsGraftTerminalDecode (kid j.1) (fun t => S ⟨j.1, t⟩) j.2
      ⟨⟨j.1, res.1⟩, res.2⟩

lemma fsGraftTerminalDecode_injective (T : Tower) (S : T.Terminal → TowerStage .partiallyCapped) :
    Injective (fsGraftTerminalDecode T S) := by
  induction T with
  | terminal _ =>
    rintro ⟨⟨⟨p, r⟩, hr⟩, ⟨⟩⟩ ⟨⟨⟨p', r'⟩, hr'⟩, ⟨⟩⟩ h
    have hp : p = p' := by
      dsimp only [fsGraftTerminalDecode] at h
      exact eq_of_heq (Sigma.mk.inj h).2
    have hr2 : r = .second := by cases r <;> simp [IsFreeFactor] at hr ⊢
    have hr2' : r' = .second := by cases r' <;> simp [IsFreeFactor] at hr' ⊢
    subst hp hr2 hr2'; rfl
  | attach _ kid ih =>
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := by
      have := congrArg (fun x : Σ t : (Tower.attach _ kid).Terminal, _ => x.1.1) h
      simpa [fsGraftTerminalDecode] using this
    subst hi
    have hj : fsGraftTerminalDecode (kid i) (fun t => S ⟨i, t⟩) j =
        fsGraftTerminalDecode (kid i) (fun t => S ⟨i, t⟩) j' := by
      dsimp only [fsGraftTerminalDecode] at h
      have h1 : (fsGraftTerminalDecode (kid i) (fun t => S ⟨i, t⟩) j).1 =
          (fsGraftTerminalDecode (kid i) (fun t => S ⟨i, t⟩) j').1 :=
        eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
      exact Sigma.ext h1 (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk i) (ih i (fun t => S ⟨i, t⟩) hj)

lemma fsGraftTerminalDecode_boundary (T : Tower) (S : T.Terminal → TowerStage .partiallyCapped)
    (j : (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal) :
    (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).terminalBoundary j =
      (S (fsGraftTerminalDecode T S j).1).surface.outgoingBoundary
        ((fsGraftTerminalDecode T S j).2, .second) := by
  induction T with
  | terminal _ =>
    rcases j with ⟨⟨⟨p, r⟩, hr⟩, ⟨⟩⟩
    have hr2 : r = .second := by cases r <;> simp [IsFreeFactor] at hr ⊢
    subst hr2; rfl
  | attach _ kid ih =>
    rcases j with ⟨i, j⟩
    exact ih i (fun t => S ⟨i, t⟩) j

lemma fsGraftTerminalDecode_support_sub (T : Tower) (S : T.Terminal → TowerStage .partiallyCapped)
    (j : (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal) :
    ((T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).terminalBoundary j).support ⊆
      (S (fsGraftTerminalDecode T S j).1).interiorSupport := by
  rw [fsGraftTerminalDecode_boundary]
  exact (S _).tips ⟨(_, .second), Or.inr rfl⟩

/-- Child stage chart bundled with its embedded framed `.second` outlet disks inside `U_mod`. -/
structure FsLevel3StageChartWithOutlets
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : FramedCircle) (ψ : complexTwoSpace → M) (D_o : ambientSelfMap)
    (U_mod : Set complexTwoSpace) (Ω V_t : Set M) (δ ε : ℝ)
    extends SwarmLevel4StageChart g ψ D_o U_mod Ω V_t δ ε where
  D_out : stage.surface.sites.sites → ambientSelfMap
  D_out_diffeo : ∀ p, DiffeoOn (D_out p) (zeroSlice closedUnitDisk)
  D_out_germ : ∀ p, SameBoundaryGerm (D_out p) (stage.surface.outgoingBoundary (p, .second)).chart
  D_out_disj_stage : ∀ p, Disjoint (D_out p '' zeroSlice (ball (0 : ℂ) 1)) stage.support
  D_out_sub_model : ∀ p, D_out p '' zeroSlice closedUnitDisk ⊆ U_mod
  D_out_pw : Pairwise (fun p q : stage.surface.sites.sites =>
    Disjoint (D_out p '' zeroSlice closedUnitDisk) (D_out q '' zeroSlice closedUnitDisk))

set_option maxHeartbeats 0 in
/-- Upgrade of `exists_swarm_level3_controlled_graft_chart_ST` preserving embedded framed model
outlet disks `D_term : T₄.Terminal → ambientSelfMap` (pairwise disjoint, avoiding `T₄.support ∪ L`). -/
theorem fs_level3_controlled_graft_chart_with_outlets
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (T₃ : Tower) (ha : T₃.Admissible)
    (hl : T₃.HasLevels [.uncapped, .uncapped])
    {W₀ : Set complexTwoSpace} (hW₀ : IsOpen W₀)
    (ψ : complexTwoSpace → M)
    (hψcd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ W₀)
    (hψbij : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z))
    (hψinj : InjOn ψ W₀)
    (L : Set complexTwoSpace) (hLc : IsCompact L)
    (hBase : T₃.support ∪ L ⊆ W₀)
    (Ω : Set M) (hψΩ : ψ '' W₀ ⊆ Ω)
    (D_o : T₃.Terminal → ambientSelfMap)
    (U_mod : T₃.Terminal → Set complexTwoSpace)
    (V_t : T₃.Terminal → Set M)
    (hU_mod_open : ∀ t, IsOpen (U_mod t))
    (hU_mod_disj_base : ∀ t, Disjoint (U_mod t) (T₃.support ∪ L))
    (hU_mod_pw : Pairwise fun t₁ t₂ => Disjoint (U_mod t₁) (U_mod t₂))
    (hV_open : ∀ t, IsOpen (V_t t))
    (hV_disj_base : ∀ t, Disjoint (V_t t) (ψ '' (T₃.support ∪ L)))
    (hV_pw : Pairwise fun t₁ t₂ => Disjoint (V_t t₁) (V_t t₂))
    (δ ε : T₃.Terminal → ℝ)
    (C : ∀ t, FsLevel3StageChartWithOutlets (T₃.terminalBoundary t) ψ (D_o t)
      (U_mod t) Ω (V_t t) (δ t) (ε t)) :
    ∃ (T₄ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W)
      (D_term : T₄.Terminal → ambientSelfMap),
      T₄.Admissible ∧ T₄.HasLevels [.uncapped, .uncapped, .partiallyCapped] ∧
      T₄.attachingBoundary = T₃.attachingBoundary ∧
      T₄.support = T₃.support ∪ ⋃ t, (C t).stage.interiorSupport ∧
      T₄.interiorSupport = T₃.interiorSupport ∪ ⋃ t, (C t).stage.interiorSupport ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₄.support ∪ L ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      EqOn Φ ψ (T₃.support ∪ L) ∧
      (∀ x ∈ T₃.support ∪ L, Φ =ᶠ[𝓝 x] ψ) ∧
      (∀ t, EqOn Φ (C t).Φ (C t).stage.support) ∧
      (∀ j : T₄.Terminal, Φ '' (T₄.terminalBoundary j).support ⊆ ⋃ t, V_t t) ∧
      (∀ j : T₄.Terminal,
        DiffeoOn (D_term j) (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm (D_term j) (T₄.terminalBoundary j).chart ∧
        Disjoint (D_term j '' zeroSlice (ball (0 : ℂ) 1)) (T₄.support ∪ L)) ∧
      Pairwise (fun j₁ j₂ : T₄.Terminal =>
        Disjoint (D_term j₁ '' zeroSlice closedUnitDisk) (D_term j₂ '' zeroSlice closedUnitDisk)) := by
  classical
  let T := T₃.Terminal
  let K_base := T₃.support ∪ L
  let stage (t : T) := (C t).stage
  let W_t (t : T) := (C t).W
  let Φ_t (t : T) := (C t).Φ
  have hW_t_open (t : T) := (C t).open_W
  have hst_sub_W (t : T) := (C t).support_subset
  have hst_int_U (t : T) := (C t).interior_model
  have hΦ_t_cd (t : T) := (C t).smooth
  have hΦ_t_inj (t : T) := (C t).injective
  have hΦ_t_bij (t : T) := (C t).regular
  have hΦ_t_Ω (t : T) := (C t).room
  have hΦ_t_int (t : T) := (C t).interior_room
  have hΦ_t_col (t : T) := (C t).manifold_germ
  have hst_germ (t : T) := (C t).model_germ
  let child : T → Tower := fun t =>
    Tower.attach (stage t) (fun o => Tower.terminal ((stage t).outletCircle o))
  have hchild_supp (t : T) : (child t).support = (stage t).support := by
    rw [Tower.support, union_eq_left]
    exact iUnion_subset fun o => ((stage t).tips o).trans (stage t).nostrict
  have hchild_int (t : T) : (child t).interiorSupport = (stage t).interiorSupport := by
    rw [Tower.interiorSupport, hchild_supp t, (stage t).interiorSupport_eq]; rfl
  have hchild_adm (t : T) : (child t).Admissible :=
    Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by simp [Tower.interiorSupport, Tower.support])
      (fun _ _ _ => by simp [Tower.interiorSupport, Tower.support])
  have hchild_levels (t : T) : (child t).HasLevels [.partiallyCapped] := ⟨[], rfl, fun _ => rfl⟩
  have hdisjExt : T₃.DisjointExtensions child := by
    refine ⟨ha, hchild_adm, fun t => hst_germ t, ?_, ?_⟩
    · intro t; rw [hchild_int t]
      exact (hU_mod_disj_base t).mono (hst_int_U t) subset_union_left
    · intro t₁ t₂ hne; rw [hchild_int t₁, hchild_int t₂]
      exact (hU_mod_pw hne).mono (hst_int_U t₁) (hst_int_U t₂)
  let tower_4 : Tower := T₃.extend child
  have h_adm_3 : tower_4.Admissible := hdisjExt.admissible_graft
  have h_levels_3 : tower_4.HasLevels [.uncapped, .uncapped, .partiallyCapped] :=
    Tower.depth_graft hl hchild_levels
  have hsupp_eq : tower_4.support = T₃.support ∪ ⋃ t, (stage t).interiorSupport := by
    dsimp only [tower_4]; rw [hdisjExt.compatible.W_extend]; simp_rw [hchild_int]; rfl
  have hint_eq : tower_4.interiorSupport = T₃.interiorSupport ∪ ⋃ t, (stage t).interiorSupport := by
    dsimp only [tower_4]; rw [hdisjExt.interiorSupport_extend]; simp_rw [hchild_int]; rfl
  -- Glue `ψ` and `Φ_t` on an open neighborhood of compact `K_tot = tower_4.support ∪ L`:
  have hex_patch (t : T) :
      ∃ (O_t W_ti : Set complexTwoSpace),
        IsOpen O_t ∧ IsOpen W_ti ∧
        (T₃.terminalBoundary t).support ⊆ O_t ∧
        O_t ⊆ W₀ ∩ W_t t ∧
        EqOn (Φ_t t) ψ O_t ∧
        (stage t).support \ O_t ⊆ W_ti ∧
        W_ti ⊆ W_t t ∧
        closure W_ti ⊆ U_mod t ∧
        Φ_t t '' W_ti ⊆ V_t t := by
    have hEq_nhd : {x | x ∈ W₀ ∧ x ∈ W_t t ∧ Φ_t t x = ψ x} ∈
        𝓝ˢ (T₃.terminalBoundary t).support :=
      Filter.inter_mem
        (hW₀.mem_nhdsSet.mpr ((T₃.outlet_subset t).trans (subset_union_left.trans hBase)))
        (Filter.inter_mem
          ((hW_t_open t).mem_nhdsSet.mpr
            (((hst_germ t).framedCircle_image_eq.symm ▸ (stage t).inlet_subset).trans (hst_sub_W t)))
          (hΦ_t_col t))
    obtain ⟨O_t, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hK_int_comp : IsCompact ((stage t).support \ O_t) :=
      (hchild_supp t ▸ (child t).compact_support).diff hO_open
    have hK_int_sub_int : (stage t).support \ O_t ⊆ (stage t).interiorSupport := by
      rintro x ⟨hx_s, hx_nO⟩; rw [(stage t).interiorSupport_eq]
      refine ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ?_)⟩
      rwa [(hst_germ t).framedCircle_image_eq] at hx_b
    let U_ti : Set complexTwoSpace := (W_t t ∩ U_mod t) ∩ (W_t t ∩ (Φ_t t ⁻¹' V_t t))
    have hU_ti_open : IsOpen U_ti :=
      ((hW_t_open t).inter (hU_mod_open t)).inter
        ((hΦ_t_cd t).continuousOn.isOpen_inter_preimage (hW_t_open t) (hV_open t))
    obtain ⟨W_ti, hW_ti_open, hK_sub_Wti, hcl_Wti⟩ :=
      exists_open_closure_subset_of_compact_A8 hK_int_comp hU_ti_open fun x hx =>
        ⟨⟨hst_sub_W t hx.1, hst_int_U t (hK_int_sub_int hx)⟩,
         ⟨hst_sub_W t hx.1, hΦ_t_int t (mem_image_of_mem _ (hK_int_sub_int hx))⟩⟩
    exact ⟨O_t, W_ti, hO_open, hW_ti_open, hg_sub_O,
      fun x hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩, fun x hx => (hO_prop hx).2.2,
      hK_sub_Wti, fun x hx => (hcl_Wti (subset_closure hx)).1.1,
      hcl_Wti.trans (fun _ h => h.1.2),
      image_subset_iff.mpr fun x hx => (hcl_Wti (subset_closure hx)).2.2⟩
  choose O_t W_ti hO_open hWti_open _hg_sub_O hO_sub hO_eq hKint_sub hWti_sub_Wt hcl_Wti hWti_img using
    hex_patch
  let W_body_s : Set complexTwoSpace := W₀ \ ⋃ t : T, closure (W_ti t)
  have hW_body_s_open : IsOpen W_body_s :=
    hW₀.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hK_base_sub_Wbs : K_base ⊆ W_body_s := fun x hx =>
    ⟨hBase hx, fun hmem => by
      obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
      exact disjoint_left.mp (hU_mod_disj_base t) (hcl_Wti t ht) hx⟩
  let O_t' : T → Set complexTwoSpace := fun t =>
    O_t t \ ⋃ t' : {t' : T // t' ≠ t}, closure (W_ti t'.1)
  have hO'_open : ∀ t, IsOpen (O_t' t) := fun t =>
    (hO_open t).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_t_s : T → Set complexTwoSpace := fun t => O_t' t ∪ W_ti t
  have hWt_s_open : ∀ t, IsOpen (W_t_s t) := fun t => (hO'_open t).union (hWti_open t)
  have hWt_s_sub_Wt : ∀ t, W_t_s t ⊆ W_t t := fun t =>
    union_subset (sdiff_subset.trans ((hO_sub t).trans inter_subset_right)) (hWti_sub_Wt t)
  have hst_sub_Wts : ∀ t, (stage t).support ⊆ W_t_s t := fun t x hx => by
    by_cases hxO : x ∈ O_t t
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨t', hne⟩, ht'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_mod t' := hcl_Wti t' ht'
      by_cases hxb : x ∈ (stage t).surface.attachingBoundary.support
      · rw [(hst_germ t).framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hU_mod_disj_base t') hxU' (Or.inl (T₃.outlet_subset t hxb))
      · exact disjoint_left.mp (hU_mod_pw hne) hxU'
          (hst_int_U t ((stage t).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
    · exact Or.inr (hKint_sub t ⟨hx, hxO⟩)
  have h_agree_body (t : T) {x : complexTwoSpace} (hxt : x ∈ W_t_s t) (hxb : x ∈ W_body_s) :
      Φ_t t x = ψ x := by
    rcases hxt with hxO | hxti
    · exact hO_eq t hxO.1
    · exact (hxb.2 (mem_iUnion.mpr ⟨t, subset_closure hxti⟩)).elim
  have h_agree_pair (t₁ t₂ : T) {x : complexTwoSpace} (hx₁ : x ∈ W_t_s t₁) (hx₂ : x ∈ W_t_s t₂) :
      Φ_t t₁ x = Φ_t t₂ x := by
    by_cases heq : t₁ = t₂
    · subst heq; rfl
    · have hn₁ : x ∉ W_ti t₁ := fun h1 => by
        rcases hx₂ with hxO₂ | hxti₂
        · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨t₁, heq⟩, subset_closure h1⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure h1))
            (hcl_Wti t₂ (subset_closure hxti₂))
      have hn₂ : x ∉ W_ti t₂ := fun h2 => by
        rcases hx₁ with hxO₁ | hxti₁
        · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨t₂, Ne.symm heq⟩, subset_closure h2⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure hxti₁))
            (hcl_Wti t₂ (subset_closure h2))
      rw [hO_eq t₁ (hx₁.resolve_right hn₁).1, hO_eq t₂ (hx₂.resolve_right hn₂).1]
  let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ t : T, W_t_s t
  have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWt_s_open)
  let Φ_glued : complexTwoSpace → M := fun x =>
    if h : ∃ t : T, x ∈ W_t_s t then Φ_t (Classical.choose h) x else ψ x
  have hΦ_glued_eq_t (t : T) : EqOn Φ_glued (Φ_t t) (W_t_s t) := fun x hx => by
    have hex : ∃ t' : T, x ∈ W_t_s t' := ⟨t, hx⟩
    dsimp only [Φ_glued]; rw [dite_eq_left hex]
    exact h_agree_pair (Classical.choose hex) t (Classical.choose_spec hex) hx
  have hΦ_glued_eq_body : EqOn Φ_glued ψ W_body_s := fun x hx => by
    dsimp only [Φ_glued]; split_ifs with hex
    · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
    · rfl
  have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := fun x hx => by
    rcases hx with hxb | hxt
    · exact ((hψcd.contMDiffAt (hW₀.mem_nhds hxb.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) hΦ_glued_eq_body)).contMDiffWithinAt
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      exact (((hΦ_t_cd t).contMDiffAt ((hW_t_open t).mem_nhds (hWt_s_sub_Wt t hxt))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hxt) (hΦ_glued_eq_t t))).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := fun z hz => by
    rcases hz with hzb | hzt
    · have hev : Φ_glued =ᶠ[𝓝 z] ψ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) hΦ_glued_eq_body
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (ψ z))).fderiv_eq]; exact hψbij z hzb.1
    · obtain ⟨t, hzt⟩ := mem_iUnion.mp hzt
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hzt) (hΦ_glued_eq_t t)
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ_t t z))).fderiv_eq]
      exact hΦ_t_bij t z (hWt_s_sub_Wt t hzt)
  have hΦ_glued_Ω : Φ_glued '' W_glued ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxt
    · rw [hΦ_glued_eq_body hxb]; exact hψΩ (mem_image_of_mem _ hxb.1)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      rw [hΦ_glued_eq_t t hxt]; exact hΦ_t_Ω t (mem_image_of_mem _ (hWt_s_sub_Wt t hxt))
  let K_tot : Set complexTwoSpace := tower_4.support ∪ L
  have hK_tot_eq : K_tot = K_base ∪ ⋃ t : T, (stage t).interiorSupport := by
    dsimp only [K_tot, K_base]; rw [hsupp_eq]; exact union_right_comm _ _ _
  have hK_tot_sub : K_tot ⊆ W_glued := by
    rw [hK_tot_eq]
    exact union_subset (hK_base_sub_Wbs.trans subset_union_left)
      (iUnion_subset fun t => (((stage t).nostrict).trans (hst_sub_Wts t)).trans
        ((subset_iUnion W_t_s t).trans subset_union_right))
  have hK_tot_inj : InjOn Φ_glued K_tot := fun x hx y hy hEq => by
    rw [hK_tot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_base) : Φ_glued z ∈ ψ '' K_base := by
      rw [hΦ_glued_eq_body (hK_base_sub_Wbs hz)]; exact mem_image_of_mem _ hz
    have hcap_mem (t : T) (z : complexTwoSpace) (hz : z ∈ (stage t).interiorSupport) :
        Φ_glued z ∈ V_t t := by
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hz))]
      exact hΦ_t_int t (mem_image_of_mem _ hz)
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc
    · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
      exact hψinj (hBase hxb) (hBase hyb) hEq
    · obtain ⟨t, hyt⟩ := mem_iUnion.mp hyc
      exact (disjoint_left.mp (hV_disj_base t) (hcap_mem t y hyt) (hEq ▸ hbase_mem x hxb)).elim
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
      exact (disjoint_left.mp (hV_disj_base t) (hcap_mem t x hxt) (hEq.symm ▸ hbase_mem y hyb)).elim
    · obtain ⟨t₁, hxt₁⟩ := mem_iUnion.mp hxc
      obtain ⟨t₂, hyt₂⟩ := mem_iUnion.mp hyc
      by_cases hteq : t₁ = t₂
      · subst hteq
        rw [hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hxt₁)),
            hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hyt₂))] at hEq
        exact hΦ_t_inj t₁ (hst_sub_W t₁ ((stage t₁).nostrict hxt₁))
          (hst_sub_W t₁ ((stage t₁).nostrict hyt₂)) hEq
      · exact (disjoint_left.mp (hV_pw hteq) (hcap_mem t₁ x hxt₁) (hEq ▸ hcap_mem t₂ y hyt₂)).elim
  let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
  let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
  let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
  have hK_euc_comp : IsCompact K_euc := by
    have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
      ext z; constructor
      · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩
        change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 x) ∈ K_tot
        rwa [ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]; exact (tower_4.compact_support.union hLc).image complexTwoToEuc4CLE_A8.continuous
  have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := fun z hz => by
    have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) (complexTwoToEuc4CLE_A8.symm z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz))
    have hcomp := ((contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)).hasFDerivAt.comp z
      complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
    rw [hfn, hcomp.fderiv]
    exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
  obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, _hF_inj_W, hFW_open, hinv_cd, hinv_left, _hinv_right⟩ :=
    exists_open_diffeo_of_compact_injOn (hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous)
      hK_euc_comp (preimage_mono hK_tot_sub)
      (hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx))
      hF_euc_bij (fun _ hx _ hy hEq => complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq))
  let W_3 : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW_3_open : IsOpen W_3 := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW_3_sub : W_3 ⊆ W_glued := fun x hx => by simpa [U_euc] using hWeuc_sub_U hx
  let Φ_inv_3 : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inv_left : ∀ z ∈ W_3, Φ_inv_3 (Φ_glued z) = z := fun z hz => by
    dsimp only [Φ_inv_3, Function.comp_apply]
    have h1 := hinv_left _ hz
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W_3, Φ_glued (Φ_inv_3 y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
  have hV_eq : Φ_glued '' W_3 = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_3] using hz, rfl⟩
  have hinv_cd_3 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_3 (Φ_glued '' W_3) := by
    rw [hV_eq]; exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  let chart_3 : (Φ_glued '' W_3) ≃ₜ W_3 :=
    { toFun := fun y => ⟨Φ_inv_3 y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rwa [← hEq, hΦ_inv_left x hx]⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
      continuous_toFun := continuous_induced_rng.mpr
        (hinv_cd_3.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2))
      continuous_invFun := continuous_induced_rng.mpr
        ((hΦ_glued_cd.mono hW_3_sub).continuousOn.comp_continuous continuous_subtype_val (fun z => z.2)) }
  -- Transport embedded framed `.second` outlet disks to every `j : tower_4.Terminal`!
  let D_term : tower_4.Terminal → ambientSelfMap := fun j =>
    let dec := fsGraftTerminalDecode T₃ stage j
    (C dec.1).D_out dec.2
  refine ⟨tower_4, W_3, Φ_glued, chart_3, D_term, h_adm_3, h_levels_3,
    by dsimp only [tower_4]; cases T₃ with | terminal _ => simp [Tower.HasLevels] at hl | attach _ _ => rfl,
    hsupp_eq, hint_eq, hW_3_open, hV_eq ▸ hFW_open,
    fun x hx => hK_sub_Weuc (by
      change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 x) ∈ K_tot
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact hx),
    (image_mono hW_3_sub).trans hΦ_glued_Ω, fun _ => rfl,
    hΦ_glued_cd.mono hW_3_sub, fun z hz => hΦ_glued_bij z (hW_3_sub hz),
    ⟨Φ_inv_3, hinv_cd_3, fun _ => rfl⟩,
    fun _ hx => hΦ_glued_eq_body (hK_base_sub_Wbs hx),
    fun x hx => Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hK_base_sub_Wbs hx)) hΦ_glued_eq_body,
    fun t _ hx => hΦ_glued_eq_t t (hst_sub_Wts t hx),
    ?_, ?_, ?_⟩
  · intro j
    rintro _ ⟨x, hx, rfl⟩
    have hxi := fsGraftTerminalDecode_support_sub T₃ stage j hx
    set t := (fsGraftTerminalDecode T₃ stage j).1
    rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hxi))]
    exact mem_iUnion.mpr ⟨t, hΦ_t_int t (mem_image_of_mem _ hxi)⟩
  · intro j
    set dec := fsGraftTerminalDecode T₃ stage j
    have hbdy : tower_4.terminalBoundary j = (C dec.1).stage.surface.outgoingBoundary (dec.2, .second) :=
      fsGraftTerminalDecode_boundary T₃ stage j
    refine ⟨(C dec.1).D_out_diffeo dec.2, hbdy.symm ▸ (C dec.1).D_out_germ dec.2, ?_⟩
    rw [show tower_4.support ∪ L = K_base ∪ ⋃ t', (stage t').interiorSupport from hK_tot_eq,
      disjoint_union_right]
    have hsub_U : D_term j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod dec.1 :=
      (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).trans ((C dec.1).D_out_sub_model dec.2)
    refine ⟨(hU_mod_disj_base dec.1).mono_left hsub_U, disjoint_iUnion_right.mpr fun t' => ?_⟩
    by_cases hteq : dec.1 = t'
    · subst hteq
      exact ((C dec.1).D_out_disj_stage dec.2).mono_right (C dec.1).stage.nostrict
    · exact (hU_mod_pw hteq).mono hsub_U (hst_int_U t')
  · intro j₁ j₂ hne
    have hdec_ne := (fsGraftTerminalDecode_injective T₃ stage).ne hne
    dsimp only [D_term]
    generalize hd₁ : fsGraftTerminalDecode T₃ stage j₁ = d₁ at hdec_ne ⊢
    generalize hd₂ : fsGraftTerminalDecode T₃ stage j₂ = d₂ at hdec_ne ⊢
    rcases d₁ with ⟨t₁, p₁⟩
    rcases d₂ with ⟨t₂, p₂⟩
    by_cases ht : t₁ = t₂
    · subst ht
      exact (C t₁).D_out_pw fun hp => hdec_ne (congrArg (Sigma.mk t₁) hp)
    · exact (hU_mod_pw ht).mono ((C t₁).D_out_sub_model p₁) ((C t₂).D_out_sub_model p₂)

end Level3GraftWithOutlets

/-! ## Section 3 — Unconditional Rerooted 3-Level Tower Charts With Model Outlet Disks & Rooms -/

section RerootedWithOutlets

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- Actual re-rooted 3-level collared tower chart (`SwarmActualRerootedThreeLevel_ST`) simultaneously
bundled with pairwise-disjoint embedded framed model outlet disks `D_o` and separated open model
rooms `U_mod` avoiding `base.tower.support ∪ base.L` — unconditionally closing Gap 1 of Frontier #5! -/
structure SwarmActualRerootedThreeLevelWithOutlets_ST (N₀ N_sep : OG.κ → Set M) (k : OG.κ) where
  base : SwarmActualRerootedThreeLevel_ST N₀ N_sep k
  D_o : base.tower.Terminal → ambientSelfMap
  U_mod : base.tower.Terminal → Set complexTwoSpace
  D_o_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk)
  D_o_germ : ∀ t, SameBoundaryGerm (D_o t) (base.tower.terminalBoundary t).chart
  D_o_avoid : ∀ t, Disjoint (D_o t '' zeroSlice (ball (0 : ℂ) 1)) (base.tower.support ∪ base.L)
  D_o_pair : Pairwise (fun t₁ t₂ =>
    Disjoint (D_o t₁ '' zeroSlice closedUnitDisk) (D_o t₂ '' zeroSlice closedUnitDisk))
  model_open : ∀ t, IsOpen (U_mod t)
  model_avoid : ∀ t, Disjoint (U_mod t) (base.tower.support ∪ base.L)
  model_pair : Pairwise (fun t₁ t₂ => Disjoint (U_mod t₁) (U_mod t₂))
  model_disk : ∀ t, D_o t '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod t

private lemma fs_outerPoint_not_seam {b₀ b₁ : FramedDiskBoundary M OG.obstacleW}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : 1 / 2 < ‖(p.1.1 : Euc2)‖) :
    C.collarMap p ∉ range b₀.map := by
  rintro ⟨q, hq⟩
  have hn := congrArg (fun x : outerCollarAnnulus => ‖(x.1.1 : Euc2)‖)
    (C.isEmbedding.injective ((C.seam_eq q).trans hq))
  change ‖(1 / 2 : ℝ) • q.1.1.1‖ = ‖(p.1.1 : Euc2)‖ at hn
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mem_sphere_zero_iff_norm.mp q.2, mul_one] at hn
  linarith

private lemma fs_oldSeamPoint_of_half {b₀ : FramedDiskBoundary M OG.obstacleW}
    {L : Set M} {b₁ : FramedDiskBoundary M L}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc2)‖ = 1 / 2) :
    C.collarMap p ∈ range b₀.map := by
  let u := (2 : ℝ) • p.1.1.1
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp]; norm_num
  let q : attachingRegion :=
    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, p.1.2), mem_sphere_zero_iff_norm.mpr hu⟩
  have he : oaiSeamPoint q = p := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.1) = p.1.1.1
      rw [smul_smul]; norm_num
    · rfl
  exact ⟨q, ((congrArg C.collarMap he).symm.trans (C.seam_eq q)).symm⟩

set_option maxHeartbeats 0 in
/-- Generic height-2 grope + balanced cap family → actual 3-level chart WITH embedded framed
model outlet disks `D_term` avoiding `T₃.support ∪ swarmIncomingGuard t R`. -/
theorem fs_exists_generic_actual_threeLevel_with_outletDisks
    {b : FramedDiskBoundary M K} {G : SmoothModelHeight2Grope4D b}
    {orient : SmoothOrientation4D M} {Ω Ω_int : Set M}
    (E : SwarmBalancedCapFamily G orient Ω Ω_int)
    (hΩ : IsOpen Ω) (hΩint : IsOpen Ω_int) :
    ∃ (B : BodyStagesChart_ST G Ω) (t R : ℝ)
      (T₃ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W)
      (D_term : T₃.Terminal → ambientSelfMap),
      3 / 4 < t ∧ t < 1 ∧ 0 < R ∧ R ≤ B.R_in ∧
      T₃.Admissible ∧ T₃.HasLevels [.uncapped, .uncapped, .partiallyCapped] ∧
      T₃.attachingBoundary = B.bodyTower.attachingBoundary ∧
      B.bodyTower.support ⊆ T₃.support ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₃.support ∪ swarmIncomingGuard t R ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      (∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
        z ∈ swarmIncomingGuard t R ∧ T₃.attachingBoundary.chart z = z ∧
          Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R) • v))) ∧
      (∀ x ∈ B.bodyTower.support ∪ swarmIncomingGuard t R, Φ =ᶠ[𝓝 x] B.Φ) ∧
      Φ '' (T₃.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_int ∧
      (∀ j : T₃.Terminal, Φ '' (T₃.terminalBoundary j).support ⊆ Ω_int) ∧
      (∀ j : T₃.Terminal,
        DiffeoOn (D_term j) (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm (D_term j) (T₃.terminalBoundary j).chart ∧
        Disjoint (D_term j '' zeroSlice (ball (0 : ℂ) 1)) (T₃.support ∪ swarmIncomingGuard t R)) ∧
      Pairwise (fun j₁ j₂ : T₃.Terminal =>
        Disjoint (D_term j₁ '' zeroSlice closedUnitDisk) (D_term j₂ '' zeroSlice closedUnitDisk)) := by
  classical
  obtain ⟨B, hBodySector⟩ := exists_bodyStagesChart_sector_ST G hΩ E.body_sub
  obtain ⟨t, R, htq, ht, hR, hRle, _, hLW, hLmod, hLroot, hProd⟩ := swarm_body_exists_incoming_guard B
  let L := swarmIncomingGuard t R
  have hLc : IsCompact L := swarmIncomingGuard_compact t R
  obtain ⟨C, hCore, _, hClass⟩ := swarm_generic_stage3_signed_cap_family E B
  have hPairCore : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint
      (closure ((C t₁).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
      ((C t₂).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))) := fun t₁ t₂ hne => by
    let i := B.capIndexEquiv t₂
    let j := B.capIndexEquiv t₁
    have hij : i ≠ j := fun h => hne (B.capIndexEquiv.injective h).symm
    exact (swarm_cap_envelopes_disjoint_closure (E.cap i).disc (E.cap j).disc
      (hClass t₂) (hClass t₁)
      (swarm_capSector_strict_sub_closed G i) (swarm_capSector_strict_sub_closed G j)
      (swarm_capSector_sub_body G i true) (swarm_capSector_sub_body G j true)
      (swarm_capSector_closed_compact G j).isClosed (swarm_capSector_boundary G j)
      (E.frame_pair hij) (E.cap_open_body i) (E.cap_open_body j)
      (swarm_capSector_disjoint_other_closed G i j hij)).symm
  have hBΩ : B.Φ '' B.W ⊆ Ω := by rintro _ ⟨z, hz, rfl⟩; exact B.V_sub_U (B.Φ_mapsTo_V hz)
  have hInt : ∀ j u, ‖u‖ < 1 → (C j).disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int := fun j u hu => by
    rcases hClass j ⟨_, ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩ with h | h
    · exact E.cap_open_int _ h
    · exact E.sector_int _ h
  have hLbody : B.Φ '' L ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier :=
    hLroot.trans (subset_union_left.trans subset_union_left)
  have hClear : ∀ j, Disjoint
      ((C j).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' (B.bodyTower.support ∪ L)) := fun j => by
    rw [image_union]
    exact (disjoint_union_left.mpr
      ⟨(E.cap_open_body _).mono_right (union_subset B.body_image_sub hLbody),
       disjoint_union_right.mpr
         ⟨hBodySector _, (swarm_capSector_disjoint_stage1 G _).mono_right hLroot⟩⟩).mono_left (hClass j)
  let T := B.bodyTower.Terminal
  let K_base := B.bodyTower.support ∪ L
  have hKcompact : IsCompact K_base := B.bodyTower.compact_support.union hLc
  have hKsub : K_base ⊆ B.W := union_subset B.support_sub_W hLW
  let A_mod : T → Set complexTwoSpace := fun t' => B.outletDisk t' '' zeroSlice (ball (0 : ℂ) 1)
  have hA_mod_B : ∀ t', Disjoint (A_mod t') K_base := fun t' =>
    disjoint_union_right.mpr ⟨B.outletDisk_disj_body t', hLmod t'⟩
  have hA_mod_cl : ∀ t', closure (A_mod t') ⊆ B.outletDisk t' '' zeroSlice closedUnitDisk := fun t' =>
    closure_minimal (image_mono (prod_mono ball_subset_closedBall Subset.rfl))
      ((isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
        (B.outletDisk_diffeo t').cont).isClosed
  have hA_mod_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_mod t₁)) (A_mod t₂) := fun t₁ t₂ hne => by
    refine (disjoint_left.mpr ?_).mono_left (hA_mod_cl t₁)
    rintro y ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hy₂
    have hw0 : w = 0 := hw; subst hw0
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with hz1 | hzlt
    · have hatt : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hz1, rfl⟩
      have hmem : B.outletDisk t₁ (z, 0) ∈ (B.bodyTower.terminalBoundary t₁).support := by
        rw [(B.outletDisk_germ t₁).eqOn_attachingCircle hatt]; exact mem_image_of_mem _ hatt
      exact disjoint_left.mp (B.outletDisk_disj_body t₂) hy₂ (B.bodyTower.outlet_subset t₁ hmem)
    · exact disjoint_left.mp (B.outletDisk_pw_disjoint hne)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hzlt, rfl⟩ : (z, (0 : ℂ)) ∈ zeroSlice (ball 0 1))) hy₂
  obtain ⟨Umod, hUmod, hUsub, hUavoid, hUpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKcompact.isClosed A_mod hA_mod_B hA_mod_AA
  have hKMclosed : IsClosed (B.Φ '' K_base) :=
    (hKcompact.image_of_continuousOn (B.Φ_smooth.continuousOn.mono hKsub)).isClosed
  let A_M : T → Set M := fun t' =>
    (C t').disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))
  obtain ⟨Vraw, hVraw, hVrawsub, hVrawavoid, hVrawpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKMclosed A_M hClear hPairCore
  let Vt (t' : T) := Vraw t' ∩ Ω_int
  have hex (t' : T) :
      Nonempty (FsLevel3StageChartWithOutlets (B.bodyTower.terminalBoundary t') B.Φ
        (B.outletDisk t') (Umod t') Ω (Vt t') 1 1) := by
    obtain ⟨stage, W, Φ, D_out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _,
        hDo, hDo_pw⟩ :=
      fs_kinkyDisc_oai_stage_with_outletDisks orient (C t').disc
        (fun u hu => (C t').regular (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        (C t').dp_open (C t').transverse (C t').no_triple (C t').balance hΩ (hCore t')
        ((hVraw t').inter hΩint)
        (fun u hu => ⟨hVrawsub t' ⟨_, ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩, hInt t' u hu⟩)
        (B.bodyTower.terminalBoundary t') B.Φ (C t').germ
        (B.outletDisk t') (B.outletDisk_diffeo t') (B.outletDisk_germ t')
        zero_lt_one zero_lt_one (hUmod t') (hUsub t')
    exact ⟨⟨⟨stage, W, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩,
      D_out, fun p => (hDo p).1, fun p => (hDo p).2.1, fun p => (hDo p).2.2.1,
      fun p => (hDo p).2.2.2.1, hDo_pw⟩⟩
  let S (t' : T) := Classical.choice (hex t')
  obtain ⟨T₃, W, Φ, φ, D_term, ha, hl, hatt, hsupp, hint, hWo, hVo, hWsub, hΩsub, hφ, hcd, hbij,
      hinv, hEq, hGerm, hStages, hTerm, hDspec, hDpw⟩ :=
    fs_level3_controlled_graft_chart_with_outlets B.bodyTower B.bodyTower_admissible B.bodyTower_hasLevels
      B.openW B.Φ B.Φ_smooth B.Φ_bij B.injOn_Φ L hLc hKsub Ω hBΩ
      B.outletDisk Umod Vt hUmod hUavoid hUpair
      (fun t' => (hVraw t').inter hΩint)
      (fun t' => (hVrawavoid t').mono_left inter_subset_left)
      (fun _ _ hne => (hVrawpair hne).mono inter_subset_left inter_subset_left)
      (fun _ => 1) (fun _ => 1) S
  refine ⟨B, t, R, T₃, W, Φ, φ, D_term, htq, ht, hR, hRle, ha, hl, hatt,
    by rw [hsupp]; exact subset_union_left,
    hWo, hVo, hWsub, hΩsub, hφ, hcd, hbij, hinv, ?_, hGerm, ?_,
    fun j => (hTerm j).trans (iUnion_subset fun _ => inter_subset_right), hDspec, hDpw⟩
  · intro u v hu hu1 hv
    obtain ⟨hz, hchart, hΦ⟩ := hProd u v hu hu1 hv
    exact ⟨hz, by rwa [hatt], by rw [hEq (Or.inr hz)]; exact hΦ⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hint] at hx
    obtain ⟨t', ht'⟩ := mem_iUnion.mp (hx.1.resolve_left hx.2)
    rw [hStages t' ((S t').stage.nostrict ht')]
    exact ((S t').interior_room (mem_image_of_mem _ ht')).2

set_option maxHeartbeats 0 in
/-- **FLAGSHIP GAP-1 CLOSURE THEOREM (`fs_exists_actual_rerooted_threeLevel_with_outletDisks`)**:
Unconditionally builds `SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` for EVERY `k : OG.κ`
from the EXACT frozen V2 handoff hypotheses — upgrading `swarm_exists_actual_rerooted_threeLevel`
with pairwise-disjoint embedded framed model outlet disks `D_o` AND separated open model rooms
`U_mod` avoiding `base.tower.support ∪ base.L`! -/
theorem fs_exists_actual_rerooted_threeLevel_with_outletDisks
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) :
    Nonempty (SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k) := by
  classical
  obtain ⟨δ, hδ, hδq, hPunc, b', C₀, hC₀, hCroot, hCN, hb', hFar₀⟩ :=
    swarm_fixedCollar_exists_root_exact Q hGW hN₀_disj k
  obtain ⟨S', hGenus, hCut, hA, hB⟩ := swarm_exists_rerooted_surface_stage Q k hδ hδq hPunc b' hb'
  have hSsub : S'.toThickened.thickening ⊆ (G_W k).stage1.toThickened.thickening :=
    hCut.symm ▸ swarm_rerooted_root_sub Q k (1 / 2 - δ)
  obtain ⟨G', hStage, hBodySub, hBodyEq, e, hBoundary, _hOldCapMap, hSector⟩ :=
    swarm_height2_rebase_root (G_W k) S' hGenus hSsub hA hB
  have hRootClear : Disjoint (S'.toThickened.thickening \ range b'.map)
      (C₀.collarMap '' outerCollarClosedHalf) := by
    rw [hCut]; exact swarm_root_exactCollar_clear_rerooted Q k hδ hδq hPunc C₀ hC₀
  have hUpper := swarm_root_exactCollar_disjoint_upper Q k hδ hδq hPunc C₀ hC₀
  have hBodyClear : Disjoint (G'.toEmbeddedCappedGrope4D.bodyCarrier \ range b'.map)
      (C₀.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]; intro x hx hy; rw [hBodyEq] at hx
    rcases hx.1 with (h | h) | h
    · exact disjoint_left.mp hRootClear ⟨h, hx.2⟩ hy
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hUpper j .first) (image_subset_range _ _ hy) hj
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hUpper j .second) (image_subset_range _ _ hy) hj
  have hOldB : Disjoint G'.toEmbeddedCappedGrope4D.bodyCarrier (range (OG.b_W k).map) := by
    rw [disjoint_left]; rintro x hx ⟨p, rfl⟩
    let q : outerCollarAnnulus := ⟨p.1, by
      change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
    have hq : 1 / 2 < ‖(q.1.1 : Euc2)‖ := by
      change 1 / 2 < ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
    rw [← C₀.outer_eq p] at hx
    exact disjoint_left.mp hBodyClear ⟨hx, fs_outerPoint_not_seam C₀ q hq⟩ ⟨q, hq.le, rfl⟩
  let Ω := interior (N_sep k) ∩ OG.obstacleWExtᶜ
  have hΩ : IsOpen Ω := isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hBodyΩ : G'.toEmbeddedCappedGrope4D.bodyCarrier ⊆ Ω := fun x hx => by
    have hOld := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (hBodySub hx)
    have hn : x ∈ N_sep k := E.N_sep_sup k (hGW k hOld)
    refine ⟨interior_mono (E.N_sep_sup k)
      (hGW_int k ⟨hOld, fun hb => disjoint_left.mp hOldB hx hb⟩), ?_⟩
    rintro (hObs | hCol)
    · exact disjoint_left.mp (E.N_sep_disj k) hn hObs
    · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.mp hCol
      by_cases hkl : k = l
      · subst l
        rcases (show 1 / 2 ≤ ‖(p.1.1 : Euc2)‖ from hp).eq_or_lt with he | hlt
        · exact disjoint_left.mp hOldB hx (fs_oldSeamPoint_of_half (OG.outerCollar k) p he.symm)
        · exact disjoint_left.mp (E.N_sep_outer k k) hn ⟨p, hlt, rfl⟩
      · exact disjoint_left.mp (E.N_sep_other k l hkl) hn ⟨p, rfl⟩
  let Ωi := Ω \ range C₀.collarMap
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hΩi : IsOpen Ωi := hΩ.sdiff (isCompact_range C₀.isEmbedding.continuous).isClosed
  let cap (i : Height2CapIndex G') := (E.cap k (e i)).retagBoundary
    (fun p => (congrArg (fun w : FramedDiskBoundary M OG.obstacleW => w.map p) (hBoundary i)).symm)
  let E' : SwarmBalancedCapFamily G' P.orient Ω Ωi :=
    { cap := cap
      cap_sub := fun i =>
        (swarm_cap_frame_sub_open_union_boundary (cap i).disc).trans
          (union_subset (fun _ hx => ⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩)
            ((height2CapBoundary_subset_body G' i).trans hBodyΩ))
      cap_open_int := fun i _ hx =>
        ⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
         fun hc => disjoint_left.mp (E.cap_open_body k (e i) k) hx (Or.inl (Or.inl (hCroot hc)))⟩
      cap_open_body := fun i => (E.cap_open_body k (e i) k).mono_right hBodySub
      cap_transverse_tripleFree := fun i => E.cap_transverse_tripleFree_ST k (e i)
      cap_balance := fun i => E.cap_balance k (e i)
      frame_pair := fun _ _ hij =>
        hPair (show (⟨k, e _⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k, e _⟩ from
          fun h => hij (e.injective (by simpa using h)))
      body_sub := hBodyΩ
      sector_int := fun i x hx => by
        rw [hSector] at hx
        refine ⟨swarm_capSector_sub_controlled_interior E hGW hGW_int k _ hx, ?_⟩
        have hbranch := swarm_capSector_sub_branch (G_W k) (e i) false hx
        intro hc
        generalize he : e i = a at hbranch
        rcases a with ⟨a, l⟩
        cases a with
        | inl j => exact disjoint_left.mp (hUpper j .first) hc hbranch
        | inr j => exact disjoint_left.mp (hUpper j .second) hc hbranch }
  obtain ⟨B, t, R, T, W, Φ, φ, D_term, htq, ht, hR, _hRle, ha, hl, hatt, _hsub, hWo, hVo, hWL, hVΩ,
      hφ, hcd, hbij, hinv, hProd, hGerm, hInt3, hTerm, hDspec, hDpw⟩ :=
    fs_exists_generic_actual_threeLevel_with_outletDisks E' hΩ hΩi
  have hProdB : ∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
      z ∈ swarmIncomingGuard t R ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G'.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R) • v)) := fun u v hu hu1 hv => by
    obtain ⟨hz, hc, he⟩ := hProd u v hu hu1 hv
    exact ⟨hz, by rwa [hatt] at hc, ((hGerm _ (Or.inr hz)).eq_of_nhds).symm.trans he⟩
  obtain ⟨t', R', ht'q, ht', hR', _hR'le, hGuardSub, hRim, hProd'⟩ :=
    swarm_incoming_guard_shrink_rim B htq ht hR hProdB
  have hS'N : S'.toThickened.thickening ⊆ N₀ k := fun _ hx =>
    hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl (hSsub hx))))
  obtain ⟨b'', C, hCN', hColProd, hFar, hHalves, hOut⟩ :=
    swarm_exists_fullGuard_fixedCollar S' C₀ hS'N hCN (hN₀_disj k) hRootClear ht'q ht' hR'
      (by linarith [B.R_in_lt_quarter])
  let L := swarmIncomingGuard t' R'
  have hLc : IsCompact L := swarmIncomingGuard_compact t' R'
  have hWL' : T.support ∪ L ⊆ W := (union_subset_union Subset.rfl hGuardSub).trans hWL
  have hInj : InjOn Φ W := fun x hx y hy he =>
    congrArg Subtype.val (φ.symm.injective (Subtype.ext
      ((hφ ⟨x, hx⟩).symm.trans (he.trans (hφ ⟨y, hy⟩)))))
  have hP (p : outerCollarAnnulus) (hp : t' / 2 ≤ ‖(p.1.1 : Euc2)‖) (hq : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2) :
      let z := T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      z ∈ L ∧ Φ z = C.collarMap p := by
    let u := (2 : ℝ) • p.1.1.1
    have hu : t' ≤ ‖u‖ := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hu1 : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    obtain ⟨hz, hchart, hEq⟩ := hProd' u p.1.2.1 hu hu1 (mem_closedBall_zero_iff.mp p.1.2.2)
    change (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) ∈ L at hz
    have hchart' : T.attachingBoundary.chart (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) =
        (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) := hatt.symm ▸ hchart
    have hUmap : oaiEuc2Iso u = (2 : ℝ) • oaiEuc2Iso p.1.1.1 := oaiEuc2Iso.map_smul (2 : ℝ) p.1.1.1
    change T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1) ∈ L ∧ _
    rw [← hUmap, hchart']
    exact ⟨hz, by rw [(hGerm _ (Or.inr (hGuardSub hz))).eq_of_nhds, hEq, hStage, hColProd p hp hq]⟩
  have hBaseClear : Disjoint (Φ '' T.interiorSupport) (C.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
    have hxW := hWL' (Or.inl (T.nostrict hx))
    have hC₀mem := hHalves ⟨p, hp, he⟩
    by_cases hxB : x ∈ B.bodyTower.interiorSupport
    · have hGB : Φ x ∈ G'.toEmbeddedCappedGrope4D.bodyCarrier :=
        ((hGerm x (Or.inl (B.bodyTower.nostrict hxB))).eq_of_nhds).symm ▸
          B.body_image_sub (mem_image_of_mem _ (B.bodyTower.nostrict hxB))
      have hbb : Φ x ∈ range b'.map := by
        by_contra hn; exact disjoint_left.mp hBodyClear ⟨hGB, hn⟩ hC₀mem
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 / 2 := by
        rcases (show 1 / 2 ≤ ‖(p.1.1 : Euc2)‖ from hp).eq_or_lt with hh | hh
        · exact hh.symm
        · obtain ⟨q, hq, hEq⟩ := hOut p hh
          exact (fs_outerPoint_not_seam C₀ q hq ((he.symm.trans hEq) ▸ hbb)).elim
      have hPval := hP p (by rw [hp1]; linarith) hp1.le
      let z : complexTwoSpace := ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      have hzNorm : ‖z.1‖ = 1 := by
        change ‖(2 : ℝ) • oaiEuc2Iso p.1.1.1‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          LinearIsometryEquiv.norm_map, hp1]; norm_num
      have hzEq : T.attachingBoundary.chart z = z := by
        have h := (hProd' ((2 : ℝ) • p.1.1.1) p.1.2.1
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp1]; linarith)
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp1]; norm_num)
          (mem_closedBall_zero_iff.mp p.1.2.2)).2.1
        rw [hatt]; rwa [LinearIsometryEquiv.map_smul] at h
      change T.attachingBoundary.chart z ∈ L ∧ Φ (T.attachingBoundary.chart z) = C.collarMap p at hPval
      rw [hzEq] at hPval
      exact hRim z hPval.1 hzNorm ((hInj (hWL' (Or.inr hPval.1)) hxW (hPval.2.trans he)).symm ▸ hxB)
    · exact (hInt3 (mem_image_of_mem _ ⟨hx, hxB⟩)).2 (image_subset_range _ _ hC₀mem)
  -- Separate open model rooms `U_mod` around `D_term j '' zeroSlice (ball 0 1)` avoiding `T.support ∪ L`:
  have hD_avoid_L : ∀ j, Disjoint (D_term j '' zeroSlice (ball (0 : ℂ) 1)) (T.support ∪ L) := fun j =>
    (hDspec j).2.2.mono_right (union_subset_union Subset.rfl hGuardSub)
  let A_term : T.Terminal → Set complexTwoSpace := fun j => D_term j '' zeroSlice (ball (0 : ℂ) 1)
  have hA_cl : ∀ j, closure (A_term j) ⊆ D_term j '' zeroSlice closedUnitDisk := fun j =>
    closure_minimal (image_mono (prod_mono ball_subset_closedBall Subset.rfl))
      ((isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
        (hDspec j).1.cont).isClosed
  obtain ⟨U_mod, hU_open, hU_sub, hU_avoid, hU_pair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 (T.compact_support.union hLc).isClosed
      A_term hD_avoid_L (fun j₁ j₂ hne =>
        (hDpw hne).mono (hA_cl j₁) (image_mono (prod_mono ball_subset_closedBall Subset.rfl)))
  exact ⟨{
    base :=
      { tower := T, admissible := ha, levels := hl, W := W, Φ := Φ, chart := φ,
        openW := hWo, openV := hVo, chart_eq := hφ, smooth := hcd, regular := hbij,
        injective := hInj, invSmooth := hinv, L := L, compactL := hLc,
        base_sub := hWL', image_sub := hVΩ, innerBoundary := b'', collar := C,
        collar_sub := hCN', R := R', R_pos := hR', t₀ := t' / 2, t₀_lt := by linarith,
        product_eq := hP,
        old_inner_far := fun _ hx => by
          obtain ⟨p, hp, he⟩ := hFar₀ hx; exact ⟨p, hp, (hFar p hp.1).trans he⟩,
        base_clear := hBaseClear,
        terminal_sub := fun j => (hTerm j).trans sdiff_subset }
    D_o := D_term
    U_mod := U_mod
    D_o_diffeo := fun j => (hDspec j).1
    D_o_germ := fun j => (hDspec j).2.1
    D_o_avoid := hD_avoid_L
    D_o_pair := hDpw
    model_open := hU_open
    model_avoid := hU_avoid
    model_pair := hU_pair
    model_disk := hU_sub }⟩

end RerootedWithOutlets

#print axioms fs_kinkyDisc_oai_stage_with_outletDisks
#print axioms fs_level3_controlled_graft_chart_with_outlets
#print axioms fs_exists_generic_actual_threeLevel_with_outletDisks
#print axioms fs_exists_actual_rerooted_threeLevel_with_outletDisks

end Poincare4DModern.Core
