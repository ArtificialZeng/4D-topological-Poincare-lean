import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_TeardropStage3_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Shells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Body-Push Engine — Module 5: Unconditional Embedded Framed `.second` Outlet Disks on Rerooted Three-Level Tower Charts (`OAI_SwarmL4BodyPush_RerootedOutlets4D`)

Lifts `l4BodyPush_exists_multiKink_towerStage_with_outletDisks` (Module 4, 0 `sorry`) with **ZERO
new parameters and ZERO extra hypotheses** through:
1. `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets`: local kinky-disc OAI stage attachment
   inside any framed outlet disk `D_o` and open target `U_int_model`, returning embedded framed
   `.second` teardrop outlet disks `D_stage : stage.Outlet → ambientSelfMap` inside `U_int_model`
   via the exact pushforward `D_o ∘ squeezeNormal_A8 s ∘ D₀ i` (reusing `hthick_u` and `s` verbatim,
   since `s * (1/8) ≤ ρ_u / 16 < ρ_u`!).
2. `l4ro_extendTerminalEquiv` & `l4BodyPush_level3_graft_with_outlets`: controlled Level-3 grafting
   exposing `T₄ = T₃.extend child`, lifting per-stage outlet disks `D_stage` into pairwise-disjoint
   base-avoiding model outlet disks `D_out : T₄.Terminal → ambientSelfMap`, together with exact
   double-point site counts and explicit `Disjoint L (stage t).interiorSupport`.
3. `l4BodyPush_exists_generic_threeLevel_with_outlets`: generic 3-level controlled tower chart with
   explicit `D_o`, 3-level decomposition `(r₁, r₂, r₃, g)`, and `2 * sites.ncard = (orderedDPSet4D).ncard`.
4. `SwarmActualRerootedThreeLevelWithOutlets_ST`: packages `T : SwarmActualRerootedThreeLevel_ST`
   with its unconditional embedded framed `.second` outlet disks `D_o`, its 3-level decomposition
   `(r₁, r₂, r₃, g, hT_eq, hL_disj)` ready for `l4BodyPush_twist_rerootedThreeLevel_stage3`, and
   its `IsEmpty T.tower.Terminal` certificate whenever every Stage-2 core cap is embedded!
5. `l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets`,
   `l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks`, and
   `l4BodyPush_twist_preserves_outletDisks` (twisting `T.Φ` via Stage-3 normal gauges preserves
   `T.tower`, `T.L`, `T.collar.collarMap`, `l4CrossBaseCarrier T`, `hT_eq`, `hL_disj`, and `D_o`
   verbatim!).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Terminal Extension Equivalence & Set Helpers -/

section Helpers

private lemma l4ro_disjoint_image_of_injOn {α β : Type*} {f : α → β} {O A B : Set α}
    (hf : InjOn f O) (hA : A ⊆ O) (hB : B ⊆ O) (hdisj : Disjoint A B) :
    Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxA, rfl⟩ ⟨y, hyB, heq⟩
  exact Set.disjoint_left.mp hdisj hxA (hf (hB hyB) (hA hxA) heq ▸ hyB)

/-- Explicit equivalence identifying the terminal indices of a 1-stage graft
`T.extend (fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o)))`
with `Σ t : T.Terminal, (S t).Outlet`. -/
def l4ro_extendTerminalEquiv :
    (T : Tower) → (S : T.Terminal → TowerStage .partiallyCapped) →
      (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal ≃
        Σ t : T.Terminal, (S t).Outlet
  | .terminal _, _ =>
      { toFun := fun ⟨o, _⟩ => ⟨(), o⟩
        invFun := fun ⟨_, o⟩ => ⟨o, ()⟩
        left_inv := fun ⟨_, ()⟩ => rfl
        right_inv := fun ⟨(), _⟩ => rfl }
  | .attach _ kid, S =>
      { toFun := fun ⟨i, j⟩ =>
          let p := l4ro_extendTerminalEquiv (kid i) (fun t => S ⟨i, t⟩) j
          ⟨⟨i, p.1⟩, p.2⟩
        invFun := fun ⟨⟨i, t⟩, o⟩ =>
          ⟨i, (l4ro_extendTerminalEquiv (kid i) (fun s => S ⟨i, s⟩)).symm ⟨t, o⟩⟩
        left_inv := fun ⟨i, j⟩ => by
          dsimp only
          exact Sigma.ext rfl (heq_of_eq ((l4ro_extendTerminalEquiv (kid i) (fun t => S ⟨i, t⟩)).left_inv j))
        right_inv := fun ⟨⟨i, t⟩, o⟩ => by
          let e := l4ro_extendTerminalEquiv (kid i) (fun s => S ⟨i, s⟩)
          have h : e (e.symm ⟨t, o⟩) = ⟨t, o⟩ := e.apply_symm_apply ⟨t, o⟩
          change (⟨⟨i, (e (e.symm ⟨t, o⟩)).1⟩, (e (e.symm ⟨t, o⟩)).2⟩ :
            (t : (Tower.attach _ kid).Terminal) × (S t).Outlet) = ⟨⟨i, t⟩, o⟩
          generalize e (e.symm ⟨t, o⟩) = p at h ⊢
          cases h; rfl }

/-- `l4ro_extendTerminalEquiv` preserves `terminalBoundary` on the nose. -/
lemma l4ro_extendTerminalEquiv_boundary :
    (T : Tower) → (S : T.Terminal → TowerStage .partiallyCapped) →
      (j : (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal) →
      (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).terminalBoundary j =
        (S (l4ro_extendTerminalEquiv T S j).1).outletCircle (l4ro_extendTerminalEquiv T S j).2
  | .terminal _, _, ⟨_, ()⟩ => rfl
  | .attach _ kid, S, ⟨i, j⟩ =>
      l4ro_extendTerminalEquiv_boundary (kid i) (fun t => S ⟨i, t⟩) j

private lemma l4ro_decompose_twoLevel (T₃ : Tower) (hl : T₃.HasLevels [.uncapped, .uncapped]) :
    ∃ (r₁ : TowerStage .uncapped) (r₂ : r₁.Outlet → TowerStage .uncapped)
      (g₂ : ∀ o₁, (r₂ o₁).Outlet → FramedCircle),
      T₃ = Tower.attach r₁ (fun o₁ => Tower.attach (r₂ o₁) (fun o₂ => Tower.terminal (g₂ o₁ o₂))) := by
  cases T₃ with
  | terminal _ => simp [Tower.HasLevels] at hl
  | attach r₁ kid₁ =>
      rcases hl with ⟨rest₁, hhead₁, hkid₁⟩
      cases hhead₁
      have hsub (o₁ : r₁.Outlet) :
          ∃ (r₂ : TowerStage .uncapped) (g₂ : r₂.Outlet → FramedCircle),
            kid₁ o₁ = Tower.attach r₂ (fun o₂ => Tower.terminal (g₂ o₂)) := by
        have h1 := hkid₁ o₁
        cases hk : kid₁ o₁ with
        | terminal _ => rw [hk] at h1; simp [Tower.HasLevels] at h1
        | attach r₂ kid₂ =>
            rw [hk] at h1
            rcases h1 with ⟨rest₂, hhead₂, hkid₂⟩
            cases hhead₂
            have hleaf (o₂ : r₂.Outlet) : ∃ g : FramedCircle, kid₂ o₂ = Tower.terminal g := by
              have h2 := hkid₂ o₂
              cases hk2 : kid₂ o₂ with
              | terminal g => exact ⟨g, rfl⟩
              | attach _ _ => rw [hk2] at h2; simp [Tower.HasLevels] at h2
            choose g₂ hg₂ using hleaf
            exact ⟨r₂, g₂, by congr 1; funext o₂; exact hg₂ o₂⟩
      choose r₂ g₂ hkid using hsub
      exact ⟨r₁, r₂, g₂, by congr 1; funext o₁; exact hkid o₁⟩

private lemma l4ro_stage_outlet_isEmpty_of_sites_ncard_zero
    (r : TowerStage .partiallyCapped) (h0 : r.surface.sites.sites.ncard = 0) :
    IsEmpty r.Outlet := by
  have hem : r.surface.sites.sites = ∅ :=
    (Set.ncard_eq_zero (hs := r.surface.sites.finite)).mp h0
  exact ⟨fun o => Set.notMem_empty _ (Set.mem_of_subset_of_mem (le_of_eq hem) o.1.1.property)⟩

private lemma l4ro_threeLevel_terminal_isEmpty_of_sites_zero
    {T : Tower} {r₁ : TowerStage .uncapped}
    {r₂ : r₁.Outlet → TowerStage .uncapped}
    {r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped}
    {g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle}
    (hT_eq : T = Tower.attach r₁ (fun o₁ =>
      Tower.attach (r₂ o₁) (fun o₂ =>
        Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))))
    (h0 : ∀ o₁ o₂, (r₃ o₁ o₂).surface.sites.sites.ncard = 0) :
    IsEmpty T.Terminal := by
  subst hT_eq
  exact ⟨fun ⟨o₁, o₂, o₃, _⟩ => (l4ro_stage_outlet_isEmpty_of_sites_ncard_zero (r₃ o₁ o₂) (h0 o₁ o₂)).false o₃⟩

private lemma l4ro_orderedDPSet_ncard_zero_of_inj
    {M : Type} [MetricSpace M] {f : Euc2 → M}
    (hinj : Set.InjOn f ClosedD2) :
    (orderedDPSet4D f).ncard = 0 := by
  have hem : orderedDPSet4D f = ∅ := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hu, hv, hne, heq⟩
    exact hne (hinj hu hv heq)
  rw [hem, Set.ncard_empty]

end Helpers

/-! ## Section 2 — Local Kinky-Disc Stage Attachment with Framed `.second` Teardrop Outlet Disks -/

section LocalStageWithOutlets

set_option maxHeartbeats 1600000 in
/-- **Upgraded Local Kinky-Disc Stage Attachment with Embedded Framed `.second` Outlet Disks
(`l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets`)**:
Exact upgrade of `kinkyDisc_oai_stage_in_outletDisk_open_A8` swapping `OAIBridge.exists_multiKink_towerStage`
for `l4BodyPush_exists_multiKink_towerStage_with_outletDisks` and pushing the teardrop outlet disks
`D₀ i` forward via `D_o ∘ squeezeNormal_A8 s ∘ D₀ i` (zero new parameters!). -/
theorem l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets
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
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8))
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
      (D_stage : stage.Outlet → ambientSelfMap),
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
      (∀ i, DiffeoOn (D_stage i) (zeroSlice closedUnitDisk)) ∧
      (∀ i, SameBoundaryGerm (D_stage i) (stage.outletCircle i).chart) ∧
      (∀ i, D_stage i '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_int_model) ∧
      (∀ i, Disjoint (D_stage i '' zeroSlice (ball (0 : ℂ) 1)) stage.support) ∧
      Pairwise (fun i₁ i₂ => Disjoint (D_stage i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_stage i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
  classical
  -- Step 1: Extend `D_o` to a convex open box `B_box = ball 0 (1 + δ_1) ×ˢ ball 0 ε_1`.
  have hK_disk : IsCompact (zeroSlice closedUnitDisk) :=
    isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨O_D, hO_D_open, hK_sub_OD, hOD_emb⟩ := hD_diffeo.embeddingOn.extends_to_open hK_disk
  have hOD_ld_nhd : ∃ O_ld : Set complexTwoSpace,
      IsOpen O_ld ∧ zeroSlice closedUnitDisk ⊆ O_ld ∧ O_ld ⊆ O_D ∧
      (∀ x ∈ O_ld, LocalDiffeoAt D_o x) := by
    let U_ld : Set complexTwoSpace := {x ∈ O_D | LocalDiffeoAt D_o x}
    have hU_open : IsOpen U_ld := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hO_D_open.mem_nhds hx.1, hx.2.near] with y hy hld
      exact ⟨hy, hld⟩
    exact ⟨U_ld, hU_open, fun x hx => ⟨hK_sub_OD hx, hD_diffeo.localDiffeoAt x hx⟩,
      fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨O_ld, hO_ld_open, hK_sub_Old, hOld_sub_OD, hOld_ld⟩ := hOD_ld_nhd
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
  have hB_ld : ∀ x ∈ B_box, LocalDiffeoAt D_o x := fun x hx => hOld_ld x (hB_sub_Old hx)
  have hB_inj : InjOn D_o B_box := hOD_emb.injOn.mono (hB_sub_Old.trans hOld_sub_OD)
  -- Step 2: Run balanced multi-kink model + self-plumbed gluing from `OAI_A8_KinkyLayerChart4D`.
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
  obtain ⟨η_m, F_model, hη_m0, _, hFm_cd, hFm_bij, hFm_orient, hFm_dp_eq, hFm_dp_iff,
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
      hΦ_euc_cd, hΦ_euc_inj, hΦ_euc_bij, hΦ_euc_open, hS1_open_map, hΦ_euc_Ω, _⟩ :=
    exists_glued_selfPlumbed_embedding_4D S_E S_M
      (fun u hu v hv huv heq => (hFm_dp_iff u hu v hv huv).mp heq)
      (fun u hu v hv huv heq => (hdp_iff u hu v hv huv).mp heq)
      hΩ_open hΩ_core'
  -- Step 3: Pull back to `ℂ × ℂ` and invoke `l4BodyPush_exists_multiKink_towerStage_with_outletDisks`!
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
  have hU_in_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_in := by
    intro z hz
    obtain ⟨u, hu_lt, hFu⟩ := hFm_core_surj z (mem_ball_zero_iff.mp hz)
    change complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z) ∈ S_E.F_tilde '' D_in
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu_lt, mem_ball_self hε⟩, rfl⟩, ?_⟩
    rw [S_E.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_E.hδ₀]), hFu]
  let U_sq_src : Set complexTwoSpace :=
    (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : ℂ) (1 / 2)) ∪ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1)
  have hU_sq_open : IsOpen U_sq_src :=
    (isOpen_ball.prod isOpen_ball).union (isOpen_ball.prod isOpen_ball)
  have hU_sq_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_sq_src := by
    intro z hz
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
  have hU_int_pre_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_int_pre := by
    intro z hz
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
  -- Zero-new-parameter observation: `squeezeNormal_A8 s` maps ALL of `ball 0 (7/8) ×ˢ ball 0 (1/2)` into `U_pre_D`!
  have hsq_box_preD : ∀ p : complexTwoSpace, ‖p.1‖ < 7 / 8 → ‖p.2‖ < 1 / 2 →
      squeezeNormal_A8 s p ∈ U_pre_D := fun p h1 h2 => by
    apply hthick_u
    rw [Metric.mem_thickening_iff]
    refine ⟨(p.1, 0), ⟨mem_closedBall_zero_iff.mpr h1.le, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simp [squeezeNormal_A8, hρ_u], ?_⟩
    change dist (squeezeFactor_A8 s p.1 • p.2) 0 < ρ_u
    rw [dist_zero_right, squeezeFactor_A8_eq_s_of_le s h1.le, norm_smul, Real.norm_of_nonneg hs_pos.le]
    nlinarith [norm_nonneg p.2]
  let U_pre_model : Set complexTwoSpace := squeezeNormal_A8 s ⁻¹' U_pre_D
  have hU_pre_model_open : IsOpen U_pre_model :=
    hU_pre_D_open.preimage (contDiff_squeezeNormal_A8 s).continuous
  have hU_pre_model_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_pre_model := by
    intro z hz
    change squeezeNormal_A8 s (OAIBridge.multiKinkCore σ z) ∈ U_pre_D
    by_cases hex : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      exact hsq_box_preD _
        (mem_ball_zero_iff.mp (ball_subset_ball (by norm_num) (OAIBridge.multiKink_disk_subset_half i hfst)))
        (lt_of_lt_of_le hsnd (by linarith [OAIBridge.multiKinkRadius_le_eighth k]))
    · push Not at hex
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
      rw [hpl, show squeezeNormal_A8 s (z, 0) = (z, 0) by simp [squeezeNormal_A8]]
      exact hzero_sub_preD ⟨hz, rfl⟩
  -- Unconditional teardrop-outlet multi-kink stage!
  obtain ⟨stage₀, D₀, hst0_germ, hst0_int, hst0_ncard,
      hD0_diffeo, hD0_germ, hD0_cl_box, hD0_op_box, hD0_disj, hD0_pair⟩ :=
    l4BodyPush_exists_multiKink_towerStage_with_outletDisks σ
      ((hU_int_pre_open.inter hU_sq_open).inter hU_pre_model_open)
      (fun z hz => ⟨⟨hU_int_pre_maps hz, hU_sq_maps hz⟩, hU_pre_model_maps hz⟩)
  -- Collar agreement of `Φ₀` with `f.extMap ∘ complexTwoToEuc4CLE_A8`:
  let η_col : ℝ := min (min S_E.η S_M.η) η_m
  let U_att : Set complexTwoSpace := {p | 1 - η_col < ‖p.1‖ ∧ ‖p.1‖ < 1 + δ ∧ ‖p.2‖ < ε}
  have hU_att_open : IsOpen U_att :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hatt_sub_U : attachingCircle ⊆ U_att := by
    rintro p hp; rw [attachingCircle_iff] at hp
    have hη_col_pos : 0 < η_col := lt_min (lt_min S_E.hη0 S_M.hη0) hη_m0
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
      linarith [hp.1, (min_le_left (min S_E.η S_M.η) η_m).trans (min_le_left S_E.η S_M.η)]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_E.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_left _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_E.outer_eq _ h1 h2 _ h3, ← complexTwoToEuc4CLE_A8_apply]
    rw [hFm_outer p.1 p.2 (by linarith [hp.1, min_le_right (min S_E.η S_M.η) η_m]),
      hsum_zero, mul_zero, rotateNormal_circlePow_zero]
  have hSM_att : ∀ p ∈ U_att, S_M.F_tilde (complexTwoToEuc4CLE_A8 p) = f.extMap (complexTwoToEuc4CLE_A8 p) := fun p hp => by
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_M.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)])
    have h2 : 1 - S_M.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      linarith [hp.1, (min_le_left (min S_E.η S_M.η) η_m).trans (min_le_right S_E.η S_M.η)]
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
  -- Step 4: Squeeze `stage₀` into `(ball 0 1 ×ˢ ball 0 ε_1) ∩ U_pre_D ⊆ B_box`.
  let stage_sq : TowerStage .partiallyCapped := stage₀.map hsq_diffeo
  have hsq_maps_src : MapsTo (squeezeNormal_A8 s) U_sq_src (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1) := by
    rintro p (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
    · refine ⟨ball_subset_ball (by norm_num) hp1, ?_⟩
      rw [mem_ball_zero_iff] at hp1 hp2 ⊢
      change ‖squeezeFactor_A8 s p.1 • p.2‖ < ε_1
      rw [squeezeFactor_A8_eq_s_of_le s hp1.le, norm_smul, Real.norm_of_nonneg hs_pos.le]
      nlinarith [norm_nonneg p.2]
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
    subset_inter (stage₀.map_W hsq_diffeo ▸ image_mono hst0_supp_W₀) hst_sq_supp_B
  let Φ_sq : complexTwoSpace → M := Φ₀ ∘ squeezeNormalInv_A8 s
  have hΦ_sq_att : Φ_sq =ᶠ[𝓝ˢ attachingCircle] (f.extMap ∘ complexTwoToEuc4CLE_A8) := by
    have hop15 : IsOpen {p : complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hsub15 : attachingCircle ⊆ {p : complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} := fun p hp => by
      rw [attachingCircle_iff] at hp; change (15 / 16 : ℝ) < ‖p.1‖; linarith [hp.1]
    filter_upwards [hU_att_open.mem_nhdsSet.mpr hatt_sub_U, hop15.mem_nhdsSet.mpr hsub15] with p hpU hp15
    dsimp only [Φ_sq, Function.comp_apply]
    rw [squeezeNormalInv_A8_eq_id_of_ge s hp15.le, hΦ₀_att p hpU]
  have hΦ_sq_int : Φ_sq '' stage_sq.interiorSupport ⊆ Ω_int := by
    rw [hst_sq_int_eq]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only [Φ_sq, Function.comp_apply]
    rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact (hst0_int hx).1.1.2
  -- Step 5: Push `(stage_sq, W_sq, Φ_sq)` and `D₀` forward by `D_o`!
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
      have hDvz' : D_o (v z) = z := hDvz
      exact (congrArg D_inv hDvz'.symm).trans (hD_inv_left _ hzv)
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
  have hΦ_sq_inj : InjOn Φ_sq W_sq := by
    intro y₁ hy₁ y₂ hy₂ heq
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
  have hsq_inv_bij : ∀ z : complexTwoSpace, Function.Bijective (fderiv ℝ (squeezeNormalInv_A8 s) z) := fun z => by
    have hcd1 := (contDiff_squeezeNormal_A8 s).differentiable (by simp)
    have hcd2 := (contDiff_squeezeNormalInv_A8 hs_pos hs_le1).differentiable (by simp)
    have hLR : (fderiv ℝ (squeezeNormal_A8 s) (squeezeNormalInv_A8 s z)).comp
        (fderiv ℝ (squeezeNormalInv_A8 s) z) = ContinuousLinearMap.id ℝ _ := by
      have hc := ((hcd1 _).hasFDerivAt.comp z (hcd2 z).hasFDerivAt).fderiv
      have heq : squeezeNormal_A8 s ∘ squeezeNormalInv_A8 s = id := funext (squeezeNormalInv_right_A8 hs_pos hs_le1)
      rw [heq, fderiv_id] at hc; exact hc.symm
    have hRL : (fderiv ℝ (squeezeNormalInv_A8 s) (squeezeNormal_A8 s (squeezeNormalInv_A8 s z))).comp
        (fderiv ℝ (squeezeNormal_A8 s) (squeezeNormalInv_A8 s z)) = ContinuousLinearMap.id ℝ _ := by
      have hc := ((hcd2 _).hasFDerivAt.comp (squeezeNormalInv_A8 s z) (hcd1 _).hasFDerivAt).fderiv
      have heq : squeezeNormalInv_A8 s ∘ squeezeNormal_A8 s = id := funext (squeezeNormalInv_left_A8 hs_pos hs_le1)
      rw [heq, fderiv_id] at hc; exact hc.symm
    rw [squeezeNormalInv_right_A8 hs_pos hs_le1] at hRL
    exact ⟨Function.LeftInverse.injective (fun v => congrArg (fun L => L v) hLR),
      Function.RightInverse.surjective (fun v => congrArg (fun L => L v) hRL)⟩
  have hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hΦsq_diff : DifferentiableAt ℝ (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) x := by
      rw [hΦ_eq_on_B x hx.2]
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_sq x)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hΦ_sq_cd.contMDiffAt (hW_sq_open.mem_nhds hx)))).differentiableAt (by simp)
    have hDinv_diff : DifferentiableAt ℝ D_inv (D_o x) :=
      (hD_inv_cd.contDiffAt ((hD_openMap B_box Subset.rfl hB_open).mem_nhds
        (mem_image_of_mem _ hx.2))).differentiableAt (by simp)
    have hDinv_bij : Function.Bijective (fderiv ℝ D_inv (D_o x)) := by
      have hD_diff : DifferentiableAt ℝ D_o x := (hB_ld x hx.2).smoothAt.contDiffAt.differentiableAt (by simp)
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
        rw [hev.fderiv_eq, fderiv_id] at hc; simpa [hD_inv_left x hx.2] using hc.symm
      exact ⟨Function.LeftInverse.injective (fun w => congrArg (fun L => L w) hRL),
        Function.RightInverse.surjective (fun w => congrArg (fun L => L w) hLR)⟩
    have hΦsq_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) x) := by
      let u0 := squeezeNormalInv_A8 s x
      have hu0 : u0 ∈ W₀ := by
        rcases hx.1 with ⟨z, hz, rfl⟩
        change squeezeNormalInv_A8 s (squeezeNormal_A8 s z) ∈ W₀
        rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc)
          (complexTwoToEuc4CLE_A8 u0) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_euc (complexTwoToEuc4CLE_A8 u0))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_euc_cd.contMDiffAt (hW_euc_open.mem_nhds hu0)))).differentiableAt (by simp)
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
  have hΦ_open : ∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U) := by
    intro U hUW hUo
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
  have hΦ_Ω : Φ '' W ⊆ Ω := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hΦ_eq_on_B x hx.2]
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
    have hB_att : attachingCircle ⊆ B_box := fun p hp => by
      rw [attachingCircle_iff] at hp
      exact ⟨mem_ball_zero_iff.mpr (by linarith [hp.1]), by simp [hp.2, hε_1]⟩
    have hU_all : {p : complexTwoSpace |
        p ∈ B_box ∧ D_o p = g.chart p ∧ Φ_sq p = f.extMap (complexTwoToEuc4CLE_A8 p) ∧
        ψ (g.chart p) = f.extMap (complexTwoToEuc4CLE_A8 p)} ∈ 𝓝ˢ attachingCircle :=
      Filter.inter_mem (hB_open.mem_nhdsSet.mpr hB_att)
        (Filter.inter_mem hD_germ (Filter.inter_mem hΦ_sq_att h_collar))
    obtain ⟨U_open, hU_isOpen, hatt_U, hU_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hU_all
    have hVg : g.chart '' U_open ∈ 𝓝ˢ g.support := by
      rw [mem_nhdsSet_iff_forall]
      rintro _ ⟨x, hx, rfl⟩
      exact (g.diffeoOn.localDiffeoAt x hx).image_mem_nhds (hU_isOpen.mem_nhds (hatt_U hx))
    refine Filter.eventually_of_mem hVg ?_
    rintro _ ⟨p, hpU, rfl⟩
    obtain ⟨hpB, hDg, hΦsq, hψp⟩ := hU_sub hpU
    rw [← hDg, hΦ_eq_on_B p hpB, hΦsq, hDg, ← hψp]
  -- Step 6: Push forward the embedded framed `.second` teardrop outlet disks `D₀`!
  let D_stage : stage.Outlet → ambientSelfMap := fun i => D_o ∘ squeezeNormal_A8 s ∘ D₀ i
  have hD0_sq_preD (i : stage.Outlet) {x : complexTwoSpace} (hx : x ∈ zeroSlice closedUnitDisk) :
      squeezeNormal_A8 s (D₀ i x) ∈ U_pre_D := by
    have hbox := hD0_cl_box i (mem_image_of_mem _ hx)
    exact hsq_box_preD _
      (lt_trans (mem_ball_zero_iff.mp hbox.1) (by norm_num))
      (lt_trans (mem_ball_zero_iff.mp hbox.2) (by norm_num))
  have hD_st_diffeo (i : stage.Outlet) : DiffeoOn (D_stage i) (zeroSlice closedUnitDisk) := by
    refine ⟨fun x hx => ?_, fun x hx y hy heq => ?_⟩
    · exact ((hD0_diffeo i).localDiffeoAt x hx).join
        ((hsq_diffeo.localDiffeoAt _).join (hB_ld _ (hD0_sq_preD i hx).1))
    · have h1 := hB_inj (hD0_sq_preD i hx).1 (hD0_sq_preD i hy).1 heq
      exact (hD0_diffeo i).injOn hx hy (hsq_diffeo.bijective.1 h1)
  have hD_st_germ (i : stage.Outlet) : SameBoundaryGerm (D_stage i) (stage.outletCircle i).chart :=
    ((hD0_germ i).fun_comp (squeezeNormal_A8 s)).fun_comp D_o
  have hD_st_model (i : stage.Outlet) : D_stage i '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_int_model := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hD0_sq_preD i ⟨ball_subset_closedBall hx.1, hx.2⟩).2
  have hD_st_disj (i : stage.Outlet) : Disjoint (D_stage i '' zeroSlice (ball (0 : ℂ) 1)) stage.support := by
    rw [towerStageMapOnConvexOpen_A8_support]
    have himg : D_stage i '' zeroSlice (ball (0 : ℂ) 1) =
        D_o '' (squeezeNormal_A8 s '' (D₀ i '' zeroSlice (ball (0 : ℂ) 1))) := by
      simp only [D_stage, image_comp]
    rw [himg]
    refine l4ro_disjoint_image_of_injOn hB_inj ?_ hst_sq_supp_B ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hD0_sq_preD i ⟨ball_subset_closedBall hx.1, hx.2⟩).1
    · rw [stage₀.map_W hsq_diffeo]
      exact Set.disjoint_image_of_injective hsq_diffeo.bijective.1 (hD0_disj i)
  have hD_st_pair : Pairwise (fun i₁ i₂ => Disjoint (D_stage i₁ '' zeroSlice (ball (0 : ℂ) 1))
      (D_stage i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
    intro i₁ i₂ hne
    have himg (i : stage.Outlet) : D_stage i '' zeroSlice (ball (0 : ℂ) 1) =
        D_o '' (squeezeNormal_A8 s '' (D₀ i '' zeroSlice (ball (0 : ℂ) 1))) := by
      simp only [D_stage, image_comp]
    rw [himg i₁, himg i₂]
    refine l4ro_disjoint_image_of_injOn hB_inj ?_ ?_
      (Set.disjoint_image_of_injective hsq_diffeo.bijective.1 (hD0_pair hne))
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hD0_sq_preD i₁ ⟨ball_subset_closedBall hx.1, hx.2⟩).1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hD0_sq_preD i₂ ⟨ball_subset_closedBall hx.1, hx.2⟩).1
  have hstage_germ : SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart :=
    (hst_sq_germ.fun_comp D_o).trans hD_germ
  refine ⟨stage, W, Φ, D_stage, hW_open,
    towerStageMapOnConvexOpen_A8_support .. ▸ image_mono hst_sq_supp_W,
    towerStageMapOnConvexOpen_A8_interiorSupport .. ▸
      image_mono (hst_sq_int.trans (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _)))),
    by rw [towerStageMapOnConvexOpen_A8_interiorSupport]; rintro _ ⟨x, hx, rfl⟩; exact (hst_sq_preD hx).2,
    image_mono (inter_subset_right.trans
      (prod_mono (ball_subset_ball (by linarith [min_le_left δ_box (ρ_D / 2)]))
        (ball_subset_ball (min_le_left _ _)))),
    hΦ_cd, hΦ_inj, hΦ_bij, hΦ_open, hΦ_Ω, hΦ_int, hΦ_collar, hstage_germ,
    hstage_germ.framedCircle_image_eq, ?_,
    hD_st_diffeo, hD_st_germ, hD_st_model, hD_st_disj, hD_st_pair⟩
  change 2 * stage₀.surface.sites.sites.ncard = _
  rw [hst0_ncard, h2k_card]
  rfl

end LocalStageWithOutlets

/-! ## Section 3 — Controlled Level-3 Graft Exposing `T₄ = T₃.extend child` and Outlet Disks -/

section Level3GraftWithOutlets

private theorem l4ro_graft_terminal_in_stage (T : Tower)
    (S : T.Terminal → TowerStage .partiallyCapped)
    (j : (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal) :
    ∃ t : T.Terminal,
      ((T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).terminalBoundary j).support ⊆
        (S t).interiorSupport := by
  let e := l4ro_extendTerminalEquiv T S
  refine ⟨(e j).1, ?_⟩
  rw [l4ro_extendTerminalEquiv_boundary T S j]
  exact (S (e j).1).tips (e j).2

set_option maxHeartbeats 3000000 in
/-- Exact upgrade of `exists_swarm_level3_controlled_graft_chart_ST` fixing `T₄ := T₃.extend child`
definitionally, so `l4ro_extendTerminalEquiv` lifts per-stage `.second` outlet disks `D_st` straight
into `D_out : T₄.Terminal → ambientSelfMap` and exposes `r₃ o₁ o₂` with `Disjoint L (r₃ o₁ o₂).interiorSupport`. -/
theorem l4BodyPush_level3_graft_with_outlets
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
    (C : ∀ t, SwarmLevel4StageChart (T₃.terminalBoundary t) ψ (D_o t)
      (U_mod t) Ω (V_t t) (δ t) (ε t))
    (D_st : ∀ t, (C t).stage.Outlet → ambientSelfMap)
    (hDst_diffeo : ∀ t i, DiffeoOn (D_st t i) (zeroSlice closedUnitDisk))
    (hDst_germ : ∀ t i, SameBoundaryGerm (D_st t i) ((C t).stage.outletCircle i).chart)
    (hDst_model : ∀ t i, D_st t i '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod t)
    (hDst_disj : ∀ t i, Disjoint (D_st t i '' zeroSlice (ball (0 : ℂ) 1)) (C t).stage.support)
    (hDst_pair : ∀ t, Pairwise (fun i₁ i₂ =>
      Disjoint (D_st t i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_st t i₂ '' zeroSlice (ball (0 : ℂ) 1)))) :
    let T₄ : Tower := T₃.extend fun t =>
      Tower.attach (C t).stage (fun o => Tower.terminal ((C t).stage.outletCircle o))
    ∃ (W : Set complexTwoSpace) (Φ : complexTwoSpace → M) (φ : (Φ '' W) ≃ₜ W)
      (D_out : T₄.Terminal → ambientSelfMap),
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
      (∀ j : T₄.Terminal, DiffeoOn (D_out j) (zeroSlice closedUnitDisk)) ∧
      (∀ j : T₄.Terminal, SameBoundaryGerm (D_out j) (T₄.terminalBoundary j).chart) ∧
      (∀ j : T₄.Terminal, Disjoint (D_out j '' zeroSlice (ball (0 : ℂ) 1)) (T₄.support ∪ L)) ∧
      Pairwise (fun j₁ j₂ => Disjoint (D_out j₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_out j₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
  classical
  intro T₄
  let T := T₃.Terminal
  let K_base := T₃.support ∪ L
  let stage (t : T) := (C t).stage
  let W_t (t : T) := (C t).W
  let Φ_t (t : T) := (C t).Φ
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
    refine ⟨ha, hchild_adm, fun t => (C t).model_germ, ?_, ?_⟩
    · intro t; rw [hchild_int t]
      exact (hU_mod_disj_base t).mono (C t).interior_model subset_union_left
    · intro t₁ t₂ hne; rw [hchild_int t₁, hchild_int t₂]
      exact (hU_mod_pw hne).mono (C t₁).interior_model (C t₂).interior_model
  have h_adm_3 : T₄.Admissible := hdisjExt.admissible_graft
  have h_levels_3 : T₄.HasLevels [.uncapped, .uncapped, .partiallyCapped] :=
    Tower.depth_graft hl hchild_levels
  have hsupp_eq : T₄.support = T₃.support ∪ ⋃ t, (stage t).interiorSupport := by
    dsimp only [T₄]; rw [hdisjExt.compatible.W_extend]; simp_rw [hchild_int]; rfl
  have hint_eq : T₄.interiorSupport = T₃.interiorSupport ∪ ⋃ t, (stage t).interiorSupport := by
    dsimp only [T₄]; rw [hdisjExt.interiorSupport_extend]; simp_rw [hchild_int]; rfl
  -- Glue `ψ` and `Φ_t` cleanly on `W_glued`:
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
    have hEq_nhd : {x | x ∈ W₀ ∧ x ∈ W_t t ∧ Φ_t t x = ψ x} ∈ 𝓝ˢ (T₃.terminalBoundary t).support :=
      Filter.inter_mem
        (hW₀.mem_nhdsSet.mpr ((T₃.outlet_subset t).trans (subset_union_left.trans hBase)))
        (Filter.inter_mem
          ((C t).open_W.mem_nhdsSet.mpr
            (((C t).model_germ.framedCircle_image_eq.symm ▸ (stage t).inlet_subset).trans (C t).support_subset))
          (C t).manifold_germ)
    obtain ⟨O_t, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hK_int_comp : IsCompact ((stage t).support \ O_t) :=
      (hchild_supp t ▸ (child t).compact_support).diff hO_open
    have hK_int_sub_int : (stage t).support \ O_t ⊆ (stage t).interiorSupport := by
      rintro x ⟨hx_s, hx_nO⟩
      rw [(stage t).interiorSupport_eq]
      exact ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ((C t).model_germ.framedCircle_image_eq ▸ hx_b))⟩
    let U_ti : Set complexTwoSpace := (W_t t ∩ U_mod t) ∩ (W_t t ∩ (Φ_t t ⁻¹' V_t t))
    have hU_ti_open : IsOpen U_ti :=
      ((C t).open_W.inter (hU_mod_open t)).inter
        ((C t).smooth.continuousOn.isOpen_inter_preimage (C t).open_W (hV_open t))
    have hK_int_sub_Uti : (stage t).support \ O_t ⊆ U_ti := fun x hx =>
      let hx_int := hK_int_sub_int hx
      ⟨⟨(C t).support_subset hx.1, (C t).interior_model hx_int⟩,
       ⟨(C t).support_subset hx.1, (C t).interior_room (mem_image_of_mem _ hx_int)⟩⟩
    obtain ⟨W_ti, hW_ti_open, hK_sub_Wti, hcl_Wti⟩ :=
      exists_open_closure_subset_of_compact_A8 hK_int_comp hU_ti_open hK_int_sub_Uti
    refine ⟨O_t, W_ti, hO_open, hW_ti_open, hg_sub_O,
      fun _ hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩, fun _ hx => (hO_prop hx).2.2,
      hK_sub_Wti, fun _ hx => (hcl_Wti (subset_closure hx)).1.1,
      hcl_Wti.trans (fun _ h => h.1.2),
      image_subset_iff.mpr fun _ hx => (hcl_Wti (subset_closure hx)).2.2⟩
  choose O_t W_ti hO_open hWti_open _ hO_sub hO_eq hKint_sub hWti_sub_Wt hcl_Wti hWti_img using hex_patch
  let W_body_s : Set complexTwoSpace := W₀ \ ⋃ t : T, closure (W_ti t)
  have hW_body_s_open : IsOpen W_body_s := hW₀.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hK_base_sub_Wbs : K_base ⊆ W_body_s := fun x hx =>
    ⟨hBase hx, fun hmem => by
      obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
      exact disjoint_left.mp (hU_mod_disj_base t) (hcl_Wti t ht) hx⟩
  let O_t' (t : T) : Set complexTwoSpace := O_t t \ ⋃ t' : {t' : T // t' ≠ t}, closure (W_ti t'.1)
  have hO'_open (t : T) : IsOpen (O_t' t) :=
    (hO_open t).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_t_s (t : T) : Set complexTwoSpace := O_t' t ∪ W_ti t
  have hWt_s_open (t : T) : IsOpen (W_t_s t) := (hO'_open t).union (hWti_open t)
  have hWt_s_sub_Wt (t : T) : W_t_s t ⊆ W_t t :=
    union_subset (sdiff_subset.trans ((hO_sub t).trans inter_subset_right)) (hWti_sub_Wt t)
  have hst_sub_Wts (t : T) : (stage t).support ⊆ W_t_s t := fun x hx => by
    by_cases hxO : x ∈ O_t t
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨t', hne⟩, ht'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_mod t' := hcl_Wti t' ht'
      by_cases hxb : x ∈ (stage t).surface.attachingBoundary.support
      · rw [(C t).model_germ.framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hU_mod_disj_base t') hxU' (Or.inl (T₃.outlet_subset t hxb))
      · exact disjoint_left.mp (hU_mod_pw hne) hxU'
          ((C t).interior_model ((stage t).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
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
  have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
    intro x hx
    rcases hx with hxb | hxt
    · exact ((hψcd.contMDiffAt (hW₀.mem_nhds hxb.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun _ hy => hΦ_glued_eq_body hy)).contMDiffWithinAt
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      exact (((C t).smooth.contMDiffAt ((C t).open_W.mem_nhds (hWt_s_sub_Wt t hxt))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hxt) fun _ hy => hΦ_glued_eq_t t hy)).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
    intro z hz
    rcases hz with hzb | hzt
    · have hev : Φ_glued =ᶠ[𝓝 z] ψ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦ_glued_eq_body hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (ψ z))).fderiv_eq]; exact hψbij z hzb.1
    · obtain ⟨t, hzt⟩ := mem_iUnion.mp hzt
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hzt) fun _ hy => hΦ_glued_eq_t t hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ_t t z))).fderiv_eq]
      exact (C t).regular z (hWt_s_sub_Wt t hzt)
  have hΦ_glued_Ω : Φ_glued '' W_glued ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxt
    · rw [hΦ_glued_eq_body hxb]; exact hψΩ (mem_image_of_mem _ hxb.1)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      rw [hΦ_glued_eq_t t hxt]; exact (C t).room (mem_image_of_mem _ (hWt_s_sub_Wt t hxt))
  let K_tot : Set complexTwoSpace := T₄.support ∪ L
  have hK_tot_eq : K_tot = K_base ∪ ⋃ t : T, (stage t).interiorSupport := by
    dsimp only [K_tot, K_base]; rw [hsupp_eq]; exact union_right_comm _ _ _
  have hK_tot_sub : K_tot ⊆ W_glued := by
    rw [hK_tot_eq]
    exact union_subset (hK_base_sub_Wbs.trans subset_union_left)
      (iUnion_subset fun t => (((stage t).nostrict).trans (hst_sub_Wts t)).trans
        ((subset_iUnion W_t_s t).trans subset_union_right))
  have hK_tot_inj : InjOn Φ_glued K_tot := by
    intro x hx y hy hEq
    rw [hK_tot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_base) : Φ_glued z ∈ ψ '' K_base := by
      rw [hΦ_glued_eq_body (hK_base_sub_Wbs hz)]; exact mem_image_of_mem _ hz
    have hcap_mem (t : T) (z : complexTwoSpace) (hz : z ∈ (stage t).interiorSupport) :
        Φ_glued z ∈ V_t t := by
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hz))]
      exact (C t).interior_room (mem_image_of_mem _ hz)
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
        exact (C t₁).injective ((C t₁).support_subset ((stage t₁).nostrict hxt₁))
          ((C t₁).support_subset ((stage t₁).nostrict hyt₂)) hEq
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
    rw [heq]; exact (T₄.compact_support.union hLc).image complexTwoToEuc4CLE_A8.continuous
  have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := by
    intro z hz
    have hdiff := (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz)))).differentiableAt (by simp)
    have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
    rw [hfn, (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv]
    exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
  obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, _, hFW_open, hinv_cd, hinv_left, _⟩ :=
    exists_open_diffeo_of_compact_injOn
      (hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous) hK_euc_comp
      (preimage_mono hK_tot_sub)
      (hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn fun _ h => h)
      hF_euc_bij (fun _ hx _ hy hEq => complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq))
  let W_3 : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW_3_open : IsOpen W_3 := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW_3_sub_glued : W_3 ⊆ W_glued := fun _ hx => by simpa [U_euc] using hWeuc_sub_U hx
  have hK_tot_sub_W3 : K_tot ⊆ W_3 := fun _ hx => hK_sub_Weuc (by simpa [K_euc] using hx)
  let Φ_inv_3 : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inv_left : ∀ z ∈ W_3, Φ_inv_3 (Φ_glued z) = z := fun z hz => by
    dsimp only [Φ_inv_3, Function.comp_apply]
    have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
    simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W_3, Φ_glued (Φ_inv_3 y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
  have hV_3_eq : Φ_glued '' W_3 = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_3] using hz, rfl⟩
  have hinv_cd_3 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_3 (Φ_glued '' W_3) := by
    rw [hV_3_eq]
    exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  have hV_3_open : IsOpen (Φ_glued '' W_3) := hV_3_eq ▸ hFW_open
  let chart_3 : (Φ_glued '' W_3) ≃ₜ W_3 :=
    { toFun := fun y => ⟨Φ_inv_3 y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rwa [← hEq, hΦ_inv_left x hx]⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
      continuous_toFun := (hinv_cd_3.continuousOn.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk
        (fun y => by rcases y.2 with ⟨x, hx, hEq⟩; change Φ_inv_3 y.1 ∈ W_3; rwa [← hEq, hΦ_inv_left x hx])
      continuous_invFun := ((hΦ_glued_cd.mono hW_3_sub_glued).continuousOn.comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk (fun z => mem_image_of_mem Φ_glued z.2) }
  -- Lift per-stage teardrop outlet disks `D_st` via `l4ro_extendTerminalEquiv`!
  let e := l4ro_extendTerminalEquiv T₃ stage
  let D_out : T₄.Terminal → ambientSelfMap := fun j => D_st (e j).1 (e j).2
  have hDout_diffeo (j : T₄.Terminal) : DiffeoOn (D_out j) (zeroSlice closedUnitDisk) :=
    hDst_diffeo (e j).1 (e j).2
  have hDout_germ (j : T₄.Terminal) : SameBoundaryGerm (D_out j) (T₄.terminalBoundary j).chart := by
    rw [l4ro_extendTerminalEquiv_boundary T₃ stage j]
    exact hDst_germ (e j).1 (e j).2
  have hDout_avoid (j : T₄.Terminal) :
      Disjoint (D_out j '' zeroSlice (ball (0 : ℂ) 1)) (T₄.support ∪ L) := by
    change Disjoint (D_st (e j).1 (e j).2 '' zeroSlice (ball (0 : ℂ) 1)) K_tot
    rw [hK_tot_eq, disjoint_union_right]
    refine ⟨(hU_mod_disj_base (e j).1).mono_left (hDst_model (e j).1 (e j).2),
      disjoint_iUnion_right.mpr fun t' => ?_⟩
    by_cases hteq : t' = (e j).1
    · subst hteq; exact (hDst_disj (e j).1 (e j).2).mono_right (stage (e j).1).nostrict
    · exact (hU_mod_pw (Ne.symm hteq)).mono (hDst_model (e j).1 (e j).2) (C t').interior_model
  have hDout_pair : Pairwise (fun j₁ j₂ =>
      Disjoint (D_out j₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_out j₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
    intro j₁ j₂ hne
    by_cases hteq : (e j₁).1 = (e j₂).1
    · have h12 : (e j₁) ≠ (e j₂) := fun h => hne (e.injective h)
      have hheq : ¬ HEq (e j₁).2 (e j₂).2 := fun hh => h12 (Sigma.ext hteq hh)
      rcases e1 : e j₁ with ⟨t₁, i₁⟩
      rcases e2 : e j₂ with ⟨t₂, i₂⟩
      rw [e1, e2] at hteq hheq
      dsimp only at hteq hheq
      subst hteq
      have hine : i₁ ≠ i₂ := fun h => hheq (heq_of_eq h)
      change Disjoint (D_st (e j₁).1 (e j₁).2 '' zeroSlice (ball (0 : ℂ) 1))
        (D_st (e j₂).1 (e j₂).2 '' zeroSlice (ball (0 : ℂ) 1))
      rw [e1, e2]
      exact hDst_pair t₁ hine
    · exact (hU_mod_pw hteq).mono (hDst_model (e j₁).1 (e j₁).2) (hDst_model (e j₂).1 (e j₂).2)
  have hatt_3 : T₄.attachingBoundary = T₃.attachingBoundary := by
    have hgen : ∀ (Tb : Tower) (hlb : Tb.HasLevels [.uncapped, .uncapped])
        (ch : Tb.Terminal → Tower), (Tb.extend ch).attachingBoundary = Tb.attachingBoundary := by
      intro Tb hlb ch
      cases Tb with
      | terminal _ => simp [Tower.HasLevels] at hlb
      | attach _ _ => rfl
    exact hgen T₃ hl child
  refine ⟨W_3, Φ_glued, chart_3, D_out, h_adm_3, h_levels_3, hatt_3, hsupp_eq, hint_eq,
    hW_3_open, hV_3_open, hK_tot_sub_W3, (image_mono hW_3_sub_glued).trans hΦ_glued_Ω,
    fun _ => rfl, hΦ_glued_cd.mono hW_3_sub_glued, fun z hz => hΦ_glued_bij z (hW_3_sub_glued hz),
    ⟨Φ_inv_3, hinv_cd_3, fun _ => rfl⟩,
    fun _ hx => hΦ_glued_eq_body (hK_base_sub_Wbs hx),
    fun x hx => Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hK_base_sub_Wbs hx))
      fun _ hy => hΦ_glued_eq_body hy,
    fun t _ hx => hΦ_glued_eq_t t (hst_sub_Wts t hx), ?_,
    hDout_diffeo, hDout_germ, hDout_avoid, hDout_pair⟩
  · intro j
    obtain ⟨t, ht⟩ := l4ro_graft_terminal_in_stage T₃ stage j
    rintro _ ⟨x, hx, rfl⟩
    have hxi := ht hx
    rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hxi))]
    exact mem_iUnion.mpr ⟨t, (C t).interior_room (mem_image_of_mem _ hxi)⟩

end Level3GraftWithOutlets

/-! ## Section 4 — Generic & Actual Rerooted Three-Level Tower Charts with Outlet Disks -/

section GenericAndRerootedOutlets

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Generic 3-level controlled tower chart returning explicit embedded framed `.second` outlet
disks `D_o`, explicit 3-level decomposition `(r₁, r₂, r₃, g)` with `Disjoint L (r₃ o₁ o₂).interiorSupport`,
and `IsEmpty T₃.Terminal` whenever every Stage-2 cap `E.cap i` has an injective core on `ClosedD2`. -/
theorem l4BodyPush_exists_generic_threeLevel_with_outlets
    {K : Set M} {b : FramedDiskBoundary M K} {G : SmoothModelHeight2Grope4D b}
    {orient : SmoothOrientation4D M} {Ω Ω_int : Set M}
    (E : SwarmBalancedCapFamily G orient Ω Ω_int)
    (hΩ : IsOpen Ω) (hΩint : IsOpen Ω_int) :
    ∃ (B : BodyStagesChart_ST G Ω) (t R : ℝ)
      (T₃ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W)
      (D_o : T₃.Terminal → ambientSelfMap)
      (r₁ : TowerStage .uncapped)
      (r₂ : r₁.Outlet → TowerStage .uncapped)
      (r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped)
      (g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle),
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
      (∀ j : T₃.Terminal, DiffeoOn (D_o j) (zeroSlice closedUnitDisk)) ∧
      (∀ j : T₃.Terminal, SameBoundaryGerm (D_o j) (T₃.terminalBoundary j).chart) ∧
      (∀ j : T₃.Terminal, Disjoint (D_o j '' zeroSlice (ball (0 : ℂ) 1)) (T₃.support ∪ swarmIncomingGuard t R)) ∧
      Pairwise (fun j₁ j₂ => Disjoint (D_o j₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_o j₂ '' zeroSlice (ball (0 : ℂ) 1))) ∧
      T₃ = Tower.attach r₁ (fun o₁ => Tower.attach (r₂ o₁) (fun o₂ =>
        Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))) ∧
      (∀ o₁ o₂, Disjoint (swarmIncomingGuard t R) (r₃ o₁ o₂).interiorSupport) ∧
      ((∀ i : Height2CapIndex G, Set.InjOn (discCoreMap4D (E.cap i).disc) ClosedD2) →
        IsEmpty T₃.Terminal) := by
  classical
  obtain ⟨B, hBodySector⟩ := exists_bodyStagesChart_sector_ST G hΩ E.body_sub
  obtain ⟨t, R, htq, ht, hR, hRle, _, hLW, hLmod, hLroot, hProd⟩ := swarm_body_exists_incoming_guard B
  let L := swarmIncomingGuard t R
  have hLc : IsCompact L := swarmIncomingGuard_compact t R
  obtain ⟨C, hCore, hCard, hClass⟩ := swarm_generic_stage3_signed_cap_family E B
  have hPairCore : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint
      (closure ((C t₁).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
      ((C t₂).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))) := by
    intro t₁ t₂ hne
    have hij : B.capIndexEquiv t₂ ≠ B.capIndexEquiv t₁ :=
      fun h => hne (B.capIndexEquiv.injective h).symm
    exact (swarm_cap_envelopes_disjoint_closure (E.cap _).disc (E.cap _).disc
      (hClass t₂) (hClass t₁)
      (swarm_capSector_strict_sub_closed G _) (swarm_capSector_strict_sub_closed G _)
      (swarm_capSector_sub_body G _ true) (swarm_capSector_sub_body G _ true)
      (swarm_capSector_closed_compact G _).isClosed (swarm_capSector_boundary G _)
      (E.frame_pair hij) (E.cap_open_body _) (E.cap_open_body _)
      (swarm_capSector_disjoint_other_closed G _ _ hij)).symm
  have hBΩ : B.Φ '' B.W ⊆ Ω := by rintro _ ⟨z, hz, rfl⟩; exact B.V_sub_U (B.Φ_mapsTo_V hz)
  have hInt : ∀ j u, ‖u‖ < 1 → (C j).disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int := by
    intro j u hu
    rcases hClass j ⟨_, ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩ with h | h
    · exact E.cap_open_int _ h
    · exact E.sector_int _ h
  have hLbody : B.Φ '' L ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier :=
    hLroot.trans (subset_union_left.trans subset_union_left)
  have hClear : ∀ j, Disjoint
      ((C j).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' (B.bodyTower.support ∪ L)) := by
    intro j; rw [image_union]
    apply Disjoint.mono_left (hClass j)
    refine disjoint_union_left.mpr ⟨(E.cap_open_body _).mono_right (union_subset B.body_image_sub hLbody),
      disjoint_union_right.mpr ⟨hBodySector _, (swarm_capSector_disjoint_stage1 G _).mono_right hLroot⟩⟩
  let K_base := B.bodyTower.support ∪ L
  have hKcompact : IsCompact K_base := B.bodyTower.compact_support.union hLc
  have hKsub : K_base ⊆ B.W := union_subset B.support_sub_W hLW
  let A_mod : B.bodyTower.Terminal → Set complexTwoSpace :=
    fun s => B.outletDisk s '' zeroSlice (ball (0 : ℂ) 1)
  have hA_mod_B : ∀ s, Disjoint (A_mod s) K_base := fun s =>
    disjoint_union_right.mpr ⟨B.outletDisk_disj_body s, hLmod s⟩
  have hA_mod_AA : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (closure (A_mod s₁)) (A_mod s₂) := by
    intro s₁ s₂ hne
    have hcl : closure (A_mod s₁) ⊆ B.outletDisk s₁ '' zeroSlice closedUnitDisk :=
      closure_minimal (image_mono (prod_mono ball_subset_closedBall Subset.rfl))
        ((isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
          (B.outletDisk_diffeo s₁).cont).isClosed
    refine (disjoint_left.mpr ?_).mono_left hcl
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hy₂
    have hw0 : w = 0 := hw; subst hw0
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with hz1 | hzlt
    · have hatt : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hz1, rfl⟩
      have hmem : B.outletDisk s₁ (z, 0) ∈ (B.bodyTower.terminalBoundary s₁).support := by
        rw [(B.outletDisk_germ s₁).eqOn_attachingCircle hatt]; exact mem_image_of_mem _ hatt
      exact disjoint_left.mp (B.outletDisk_disj_body s₂) hy₂ (B.bodyTower.outlet_subset s₁ hmem)
    · exact disjoint_left.mp (B.outletDisk_pw_disjoint hne)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hzlt, rfl⟩ : (z, (0 : ℂ)) ∈ zeroSlice (ball 0 1))) hy₂
  obtain ⟨Umod, hUmod, hUsub, hUavoid, hUpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKcompact.isClosed A_mod hA_mod_B hA_mod_AA
  have hKMclosed : IsClosed (B.Φ '' K_base) :=
    (hKcompact.image_of_continuousOn (B.Φ_smooth.continuousOn.mono hKsub)).isClosed
  let A_M : B.bodyTower.Terminal → Set M :=
    fun s => (C s).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))
  obtain ⟨Vraw, hVraw, hVrawsub, hVrawavoid, hVrawpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKMclosed A_M hClear hPairCore
  let Vt (s : B.bodyTower.Terminal) := Vraw s ∩ Ω_int
  have hVopen (s : B.bodyTower.Terminal) : IsOpen (Vt s) := (hVraw s).inter hΩint
  have hVcore (s : B.bodyTower.Terminal) (u : Euc2) (hu : ‖u‖ < 1) :
      (C s).disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Vt s :=
    ⟨hVrawsub s ⟨_, ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩, hInt s u hu⟩
  have hex (s : B.bodyTower.Terminal) :
      ∃ (S : SwarmLevel4StageChart (B.bodyTower.terminalBoundary s) B.Φ
          (B.outletDisk s) (Umod s) Ω (Vt s) 1 1)
        (D_st : S.stage.Outlet → ambientSelfMap),
        2 * S.stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D (C s).disc)).ncard ∧
        (∀ i, DiffeoOn (D_st i) (zeroSlice closedUnitDisk)) ∧
        (∀ i, SameBoundaryGerm (D_st i) (S.stage.outletCircle i).chart) ∧
        (∀ i, D_st i '' zeroSlice (ball (0 : ℂ) 1) ⊆ Umod s) ∧
        (∀ i, Disjoint (D_st i '' zeroSlice (ball (0 : ℂ) 1)) S.stage.support) ∧
        Pairwise (fun i₁ i₂ => Disjoint (D_st i₁ '' zeroSlice (ball (0 : ℂ) 1))
          (D_st i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
    obtain ⟨stage, W, Φ, D_st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        hnc, hd1, hd2, hd3, hd4, hd5⟩ :=
      l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets orient (C s).disc
        (fun u hu => (C s).regular (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        (C s).dp_open (C s).transverse (C s).no_triple (C s).balance hΩ (hCore s)
        (hVopen s) (hVcore s) (B.bodyTower.terminalBoundary s) B.Φ (C s).germ
        (B.outletDisk s) (B.outletDisk_diffeo s) (B.outletDisk_germ s)
        zero_lt_one zero_lt_one (hUmod s) (hUsub s)
    exact ⟨⟨stage, W, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩,
      D_st, hnc, hd1, hd2, hd3, hd4, hd5⟩
  choose S D_st hS_nc hDst1 hDst2 hDst3 hDst4 hDst5 using hex
  let child : B.bodyTower.Terminal → Tower := fun s =>
    Tower.attach (S s).stage (fun o => Tower.terminal ((S s).stage.outletCircle o))
  let T₃ : Tower := B.bodyTower.extend child
  obtain ⟨W, Φ, φ, D_out, ha, hl, hat, hsupp, hint, hWo, hVo, hWsub, hΩsub, hφ, hcd, hbij, hinv,
      hEq, hGerm, hStages, hTerm, hDo1, hDo2, hDo3, hDo4⟩ :=
    l4BodyPush_level3_graft_with_outlets B.bodyTower B.bodyTower_admissible B.bodyTower_hasLevels
      B.openW B.Φ B.Φ_smooth B.Φ_bij B.injOn_Φ L hLc hKsub Ω hBΩ
      B.outletDisk Umod Vt hUmod hUavoid hUpair hVopen
      (fun s => (hVrawavoid s).mono_left inter_subset_left)
      (fun _ _ hne => (hVrawpair hne).mono inter_subset_left inter_subset_left)
      (fun _ => 1) (fun _ => 1) S D_st hDst1 hDst2 hDst3 hDst4 hDst5
  -- Decompose `B.bodyTower` (2 levels) to read off exact `r₁, r₂, r₃, g` and `hL_disj`!
  obtain ⟨r₁, r₂, g₂, hB_eq⟩ := l4ro_decompose_twoLevel B.bodyTower B.bodyTower_hasLevels
  let idxOf (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) : B.bodyTower.Terminal :=
    hB_eq.symm ▸ (⟨o₁, ⟨o₂, ()⟩⟩ : (Tower.attach r₁ (fun a => Tower.attach (r₂ a) (fun b => Tower.terminal (g₂ a b)))).Terminal)
  let r₃ (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) : TowerStage .partiallyCapped := (S (idxOf o₁ o₂)).stage
  let g (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) (o₃ : (r₃ o₁ o₂).Outlet) : FramedCircle :=
    (r₃ o₁ o₂).outletCircle o₃
  have hT₃_eq : T₃ = Tower.attach r₁ (fun o₁ => Tower.attach (r₂ o₁) (fun o₂ =>
      Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))) := by
    have hgen : ∀ (Tb : Tower) (h : Tb = Tower.attach r₁ (fun o₁ =>
          Tower.attach (r₂ o₁) (fun o₂ => Tower.terminal (g₂ o₁ o₂))))
        (ch : Tb.Terminal → Tower),
        Tb.extend ch = Tower.attach r₁ (fun o₁ => Tower.attach (r₂ o₁) (fun o₂ =>
          ch (h.symm ▸ (⟨o₁, ⟨o₂, ()⟩⟩ : (Tower.attach r₁ (fun a =>
            Tower.attach (r₂ a) (fun b => Tower.terminal (g₂ a b)))).Terminal)))) := by
      rintro _ rfl _; rfl
    exact hgen B.bodyTower hB_eq child
  have hL_disj : ∀ o₁ o₂, Disjoint L (r₃ o₁ o₂).interiorSupport := fun o₁ o₂ =>
    ((hUavoid (idxOf o₁ o₂)).mono (S (idxOf o₁ o₂)).interior_model subset_union_right).symm
  have hempty : (∀ i : Height2CapIndex G, Set.InjOn (discCoreMap4D (E.cap i).disc) ClosedD2) →
      IsEmpty T₃.Terminal := fun hinj =>
    l4ro_threeLevel_terminal_isEmpty_of_sites_zero hT₃_eq fun o₁ o₂ => by
      have h1 := hS_nc (idxOf o₁ o₂)
      have h2 := hCard (idxOf o₁ o₂)
      have h3 := l4ro_orderedDPSet_ncard_zero_of_inj (hinj (B.capIndexEquiv (idxOf o₁ o₂)))
      rw [h3] at h2; rw [h2] at h1; dsimp only [r₃]; omega
  refine ⟨B, t, R, T₃, W, Φ, φ, D_out, r₁, r₂, r₃, g,
    htq, ht, hR, hRle, ha, hl, hat, by rw [hsupp]; exact subset_union_left,
    hWo, hVo, hWsub, hΩsub, hφ, hcd, hbij, hinv, ?_, hGerm, ?_, ?_,
    hDo1, hDo2, hDo3, hDo4, hT₃_eq, hL_disj, hempty⟩
  · intro u v hu hu1 hv
    obtain ⟨hz, hchart, hΦ⟩ := hProd u v hu hu1 hv
    exact ⟨hz, by rwa [hat], by rw [hEq (Or.inr hz)]; exact hΦ⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hint] at hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hx.1.resolve_left hx.2)
    rw [hStages s ((S s).stage.nostrict hs)]
    exact ((S s).interior_room (mem_image_of_mem _ hs)).2
  · intro j; exact (hTerm j).trans (iUnion_subset fun _ => inter_subset_right)

variable {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {N_sep : OG.κ → Set M}

/-- **Actual Rerooted Three-Level Tower Chart Bundled with Unconditional Embedded Framed `.second`
Outlet Disks & Stage-3 Decomposition (`SwarmActualRerootedThreeLevelWithOutlets_ST`)**:
Extends `SwarmActualRerootedThreeLevel_ST N₀ N_sep k` with:
- embedded framed `.second` teardrop outlet disks `D_o : T.tower.Terminal → ambientSelfMap`
  avoiding `T.tower.support ∪ T.L` and pairwise disjoint on open disks,
- explicit 3-level decomposition `(r₁, r₂, r₃, g, hT_eq, hL_disj)` ready for
  `l4BodyPush_twist_rerootedThreeLevel_stage3`! -/
structure SwarmActualRerootedThreeLevelWithOutlets_ST
    (N₀ N_sep : OG.κ → Set M) (k : OG.κ) where
  T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k
  D_o : T.tower.Terminal → ambientSelfMap
  D_diffeo : ∀ j, DiffeoOn (D_o j) (zeroSlice closedUnitDisk)
  D_germ : ∀ j, SameBoundaryGerm (D_o j) (T.tower.terminalBoundary j).chart
  D_avoid : ∀ j, Disjoint (D_o j '' zeroSlice (ball (0 : ℂ) 1)) (T.tower.support ∪ T.L)
  D_pair : Pairwise fun j₁ j₂ =>
    Disjoint (D_o j₁ '' zeroSlice (ball (0 : ℂ) 1))
      (D_o j₂ '' zeroSlice (ball (0 : ℂ) 1))
  r₁ : TowerStage .uncapped
  r₂ : r₁.Outlet → TowerStage .uncapped
  r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped
  g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle
  hT_eq : T.tower = Tower.attach r₁ (fun o₁ =>
    Tower.attach (r₂ o₁) (fun o₂ =>
      Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃))))
  hL_disj : ∀ o₁ o₂, Disjoint T.L (r₃ o₁ o₂).interiorSupport

private theorem l4ro_outerPoint_not_seam {b₀ b₁ : FramedDiskBoundary M OG.obstacleW}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : 1 / 2 < ‖(p.1.1 : Euc2)‖) :
    C.collarMap p ∉ range b₀.map := by
  rintro ⟨q, hq⟩
  have h := C.isEmbedding.injective ((C.seam_eq q).trans hq)
  have hn := congrArg (fun x : outerCollarAnnulus => ‖(x.1.1 : Euc2)‖) h
  change ‖((oaiSeamPoint q).1.1 : Euc2)‖ = ‖(p.1.1 : Euc2)‖ at hn
  rw [oaiSeamPoint_norm q] at hn; linarith

private lemma l4ro_oldSeamPoint_of_half {b₀ : FramedDiskBoundary M OG.obstacleW}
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
  have hs : C.collarMap (oaiSeamPoint q) = b₀.map q := C.seam_eq q
  exact ⟨q, (he ▸ hs).symm⟩

set_option maxHeartbeats 2400000 in
/-- **Single-Index Actual Rerooted Three-Level Chart in Open Room `U` with Unconditional Embedded
Framed `.second` Outlet Disks (`l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets`)**. -/
theorem l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) {U : Set M} (hUo : IsOpen U)
    (hBodyU : (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆ U)
    (hCapU : ∀ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing ⊆ U) :
    ∃ W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k,
      W.T.Φ '' W.T.W ⊆ U ∧
      range W.T.collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening ∧
      l4CrossBaseCarrier W.T ⊆ U ∧
      ((∀ i : Height2CapIndex (G_W k), Set.InjOn (discCoreMap4D (E.cap k i).disc) ClosedD2) →
        IsEmpty W.T.tower.Terminal) := by
  classical
  obtain ⟨δ, hδ, hδq, hPunc, b', C₀, hC₀, hCroot, _, hb', hFar₀⟩ :=
    swarm_fixedCollar_exists_root_exact Q hGW hN₀_disj k
  obtain ⟨S', hGenus, hCut, hA, hB⟩ := swarm_exists_rerooted_surface_stage Q k hδ hδq hPunc b' hb'
  have hSsub : S'.toThickened.thickening ⊆ (G_W k).stage1.toThickened.thickening :=
    hCut.symm ▸ swarm_rerooted_root_sub Q k (1 / 2 - δ)
  obtain ⟨G', hStage, hBodySub, hBodyEq, e, hBoundary, _, hSector⟩ :=
    swarm_height2_rebase_root (G_W k) S' hGenus hSsub hA hB
  have hRootClear : Disjoint (S'.toThickened.thickening \ range b'.map)
      (C₀.collarMap '' outerCollarClosedHalf) :=
    hCut ▸ swarm_root_exactCollar_clear_rerooted Q k hδ hδq hPunc C₀ hC₀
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
    exact disjoint_left.mp hBodyClear ⟨hx, l4ro_outerPoint_not_seam C₀ q hq⟩ ⟨q, hq.le, rfl⟩
  let Ω := (interior (N_sep k) ∩ OG.obstacleWExtᶜ) ∩ U
  have hΩ : IsOpen Ω := (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).inter hUo
  have hBodyΩ : G'.toEmbeddedCappedGrope4D.bodyCarrier ⊆ Ω := by
    intro x hx
    have hOld := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (hBodySub hx)
    have hn : x ∈ N_sep k := E.N_sep_sup k (hGW k hOld)
    refine ⟨⟨interior_mono (E.N_sep_sup k) (hGW_int k ⟨hOld, fun hb => disjoint_left.mp hOldB hx hb⟩), ?_⟩,
      hBodyU (hBodySub hx)⟩
    rintro (hObs | hCol)
    · exact disjoint_left.mp (E.N_sep_disj k) hn hObs
    · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.mp hCol
      by_cases hkl : k = l
      · subst l
        have hp_le : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := hp
        rcases hp_le.eq_or_lt with he | hlt
        · exact disjoint_left.mp hOldB hx (l4ro_oldSeamPoint_of_half (OG.outerCollar k) p he.symm)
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
      cap_sub := fun i => (swarm_cap_frame_sub_open_union_boundary (cap i).disc).trans
        (union_subset
          (fun _ hx => ⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
            hCapU (e i) (image_subset_range _ _ hx)⟩)
          ((height2CapBoundary_subset_body G' i).trans hBodyΩ))
      cap_open_int := fun i _ hx =>
        ⟨⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
          hCapU (e i) (image_subset_range _ _ hx)⟩,
         fun hc => disjoint_left.mp (E.cap_open_body k (e i) k) hx (Or.inl (Or.inl (hCroot hc)))⟩
      cap_open_body := fun i => (E.cap_open_body k (e i) k).mono_right hBodySub
      cap_transverse_tripleFree := fun i => E.cap_transverse_tripleFree_ST k (e i)
      cap_balance := fun i => E.cap_balance k (e i)
      frame_pair := fun i j hij =>
        hPair (show (⟨k, e i⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k, e j⟩ from
          fun h => hij (e.injective (by simpa using h)))
      body_sub := hBodyΩ
      sector_int := fun i x hx => by
        rw [hSector] at hx
        refine ⟨⟨swarm_capSector_sub_controlled_interior E hGW hGW_int k _ hx,
            hBodyU (swarm_capSector_sub_body (G_W k) (e i) false hx)⟩, fun hc => ?_⟩
        have hbranch := swarm_capSector_sub_branch (G_W k) (e i) false hx
        generalize e i = a at hbranch
        rcases a with ⟨a, l⟩
        cases a with
        | inl j => exact disjoint_left.mp (hUpper j .first) hc hbranch
        | inr j => exact disjoint_left.mp (hUpper j .second) hc hbranch }
  obtain ⟨B, t, R, T, W, Φ, φ, D_o, r₁, r₂, r₃, g,
      htq, ht, hR, _, ha, hl, hatt, _, hWo, hVo, hWL, hVΩ, hφ, hcd, hbij, hinv,
      hProd, hGerm, hInt3, hTerm, hDo1, hDo2, hDo3, hDo4, hT_eq, hL_disj, hempty⟩ :=
    l4BodyPush_exists_generic_threeLevel_with_outlets E' hΩ hΩi
  have hProdB : ∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
      z ∈ swarmIncomingGuard t R ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G'.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R) • v)) := fun u v hu hu1 hv => by
    obtain ⟨hz, hc, he⟩ := hProd u v hu hu1 hv
    exact ⟨hz, hatt ▸ hc, ((hGerm _ (Or.inr hz)).eq_of_nhds).symm.trans he⟩
  obtain ⟨t', R', ht'q, ht', hR', _, hGuardSub, hRim, hProd'⟩ :=
    swarm_incoming_guard_shrink_rim B htq ht hR hProdB
  have hRootN : (G_W k).stage1.toThickened.thickening ⊆ N₀ k := fun _ hx =>
    hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hx)))
  obtain ⟨b'', C, hCRoot', hColProd, hFar, hHalves, hOut⟩ :=
    swarm_exists_fullGuard_fixedCollar S' C₀ hSsub hCroot ((hN₀_disj k).mono_left hRootN)
      hRootClear ht'q ht' hR' (by linarith [B.R_in_lt_quarter])
  let L := swarmIncomingGuard t' R'
  have hWL' : T.support ∪ L ⊆ W := (union_subset_union Subset.rfl hGuardSub).trans hWL
  have hInj : InjOn Φ W := fun x hx y hy he =>
    congrArg Subtype.val (φ.symm.injective (Subtype.ext ((hφ ⟨x, hx⟩).symm.trans (he.trans (hφ ⟨y, hy⟩)))))
  have hP (p : outerCollarAnnulus) (hp : t' / 2 ≤ ‖(p.1.1 : Euc2)‖) (hq : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2) :
      let z := T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      z ∈ L ∧ Φ z = C.collarMap p := by
    let u := (2 : ℝ) • p.1.1.1
    have hu : t' ≤ ‖u‖ := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hu1 : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    obtain ⟨hz, hchart, hEq⟩ := hProd' u p.1.2.1 hu hu1 (mem_closedBall_zero_iff.mp p.1.2.2)
    have hUmap : oaiEuc2Iso u = (2 : ℝ) • oaiEuc2Iso p.1.1.1 := oaiEuc2Iso.map_smul (2 : ℝ) p.1.1.1
    change T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1) ∈ L ∧ _
    rw [← hUmap, hatt, hchart]
    exact ⟨hz, by rw [(hGerm _ (Or.inr (hGuardSub hz))).eq_of_nhds, hEq, hStage, hColProd p hp hq]⟩
  have hBaseClear : Disjoint (Φ '' T.interiorSupport) (C.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
    have hC₀mem : Φ x ∈ C₀.collarMap '' outerCollarClosedHalf := hHalves ⟨p, hp, he⟩
    by_cases hxB : x ∈ B.bodyTower.interiorSupport
    · have hGB : Φ x ∈ G'.toEmbeddedCappedGrope4D.bodyCarrier :=
        ((hGerm x (Or.inl (B.bodyTower.nostrict hxB))).eq_of_nhds).symm ▸
          B.body_image_sub (mem_image_of_mem _ (B.bodyTower.nostrict hxB))
      have hbb : Φ x ∈ range b'.map := by
        by_contra hn; exact disjoint_left.mp hBodyClear ⟨hGB, hn⟩ hC₀mem
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 / 2 := by
        have hp_le : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := hp
        rcases hp_le.eq_or_lt with hh | hh
        · exact hh.symm
        · obtain ⟨q, hq, hEq⟩ := hOut p hh
          exact (l4ro_outerPoint_not_seam C₀ q hq ((he.symm.trans hEq) ▸ hbb)).elim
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
        rw [hatt]; rw [LinearIsometryEquiv.map_smul] at h; exact h
      change T.attachingBoundary.chart z ∈ L ∧ Φ (T.attachingBoundary.chart z) = C.collarMap p at hPval
      rw [hzEq] at hPval
      have hzx := hInj (hWL' (Or.inr hPval.1)) (hWL' (Or.inl (T.nostrict hx))) (hPval.2.trans he)
      exact hRim z hPval.1 hzNorm (hzx.symm ▸ hxB)
    · exact (hInt3 (mem_image_of_mem _ ⟨hx, hxB⟩)).2 (image_subset_range _ _ hC₀mem)
  let T_out : SwarmActualRerootedThreeLevel_ST N₀ N_sep k :=
    { tower := T, admissible := ha, levels := hl, W := W, Φ := Φ, chart := φ,
      openW := hWo, openV := hVo, chart_eq := hφ, smooth := hcd, regular := hbij,
      injective := hInj, invSmooth := hinv, L := L, compactL := swarmIncomingGuard_compact t' R',
      base_sub := hWL', image_sub := hVΩ.trans inter_subset_left, innerBoundary := b'', collar := C,
      collar_sub := hCRoot'.trans hRootN, R := R', R_pos := hR', t₀ := t' / 2, t₀_lt := by linarith,
      product_eq := hP,
      old_inner_far := fun x hx => by
        obtain ⟨p, hp, he⟩ := hFar₀ hx; exact ⟨p, hp, (hFar p hp.1).trans he⟩,
      base_clear := hBaseClear,
      terminal_sub := fun j => (hTerm j).trans (sdiff_subset.trans inter_subset_left) }
  let W_out : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k :=
    { T := T_out, D_o := D_o, D_diffeo := hDo1, D_germ := hDo2,
      D_avoid := fun j => (hDo3 j).mono_right (union_subset_union Subset.rfl hGuardSub),
      D_pair := hDo4, r₁ := r₁, r₂ := r₂, r₃ := r₃, g := g, hT_eq := hT_eq,
      hL_disj := fun o₁ o₂ => (hL_disj o₁ o₂).mono_left hGuardSub }
  have hΦW_U : T_out.Φ '' T_out.W ⊆ U := hVΩ.trans inter_subset_right
  refine ⟨W_out, hΦW_U, hCRoot',
    union_subset ((image_mono hWL').trans hΦW_U) (fun _ hx => hBodyU (Or.inl (Or.inl (hCRoot' hx)))),
    fun hinj => hempty fun i => hinj (e i)⟩

/-- **Unconditional Single-Index Rerooted Three-Level Chart with Embedded Framed `.second` Outlet
Disks (`l4BodyPush_exists_actual_rerooted_threeLevel_with_outletDisks`)**. -/
theorem l4BodyPush_exists_actual_rerooted_threeLevel_with_outletDisks
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) :
    ∃ W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k,
      range W.T.collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening ∧
      ((∀ i : Height2CapIndex (G_W k), Set.InjOn (discCoreMap4D (E.cap k i).disc) ClosedD2) →
        IsEmpty W.T.tower.Terminal) := by
  obtain ⟨W, _, hCol, _, hem⟩ :=
    l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets
      E hGW hGW_int hN₀_disj hPair k isOpen_univ (subset_univ _) (fun _ => subset_univ _)
  exact ⟨W, hCol, hem⟩

/-- **Flagship Unconditional Global Pairwise-Disjoint Rerooted Three-Level Charts with Embedded
Framed `.second` Outlet Disks (`l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks`)**:
Upgrades `l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel` with ZERO extra hypotheses so EVERY
rerooted 3-level chart `W k` carries explicit embedded framed `.second` teardrop outlet disks `D_o`,
an explicit 3-level decomposition `(r₁, r₂, r₃, g, hT_eq, hL_disj)` ready for Stage-3 parent gauge
twisting, and an `IsEmpty (W k).T.tower.Terminal` certificate whenever every Stage-2 core cap
`E.cap k i` is embedded! -/
theorem l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing))) :
    ∃ (W : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (U_base : OG.κ → Set M),
      (∀ k, IsOpen (U_base k)) ∧
      (∀ k, (W k).T.Φ '' (W k).T.W ⊆ U_base k) ∧
      (∀ k, range (W k).T.collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening) ∧
      (∀ k, l4CrossBaseCarrier (W k).T ⊆ U_base k) ∧
      Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
      Pairwise (fun k l => Disjoint (l4CrossBaseCarrier (W k).T) (l4CrossBaseCarrier (W l).T)) ∧
      (∀ k, l4CrossBaseCarrier (W k).T ⊆ N_sep k) ∧
      (∀ k, (∀ i : Height2CapIndex (G_W k), Set.InjOn (discCoreMap4D (E.cap k i).disc) ClosedD2) →
        IsEmpty (W k).T.tower.Terminal) := by
  classical
  let K₃ (k : OG.κ) : Set M :=
    (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ∪
      ⋃ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing
  have hK₃_cpt (k : OG.κ) : IsCompact (K₃ k) := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (G_W k).isCompact_bodyCarrier_v2.union
      (isCompact_iUnion fun i => isCompact_range (E.cap k i).disc.framing.continuous)
  have hK₃_sub (k : OG.κ) : K₃ k ⊆ N_sep k :=
    union_subset
      ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans ((hGW k).trans (E.N_sep_sup k)))
      (iUnion_subset fun i => E.cap_sub k i)
  have hK₃_pw : Pairwise (fun k l => Disjoint (K₃ k) (K₃ l)) := fun k l hkl =>
    Disjoint.union_left
      (Disjoint.union_right (hBody_pw hkl)
        (disjoint_iUnion_right.mpr fun j => (E.cap_foreign_body l j k hkl.symm).symm))
      (Disjoint.union_right
        (disjoint_iUnion_left.mpr fun i => E.cap_foreign_body k i l hkl)
        (disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>
          hPair (show (⟨k, i⟩ : Σ m, Height2CapIndex (G_W m)) ≠ ⟨l, j⟩ from
            fun h => hkl (congrArg Sigma.fst h))))
  obtain ⟨U_base, hUo, hK₃U, _, hUpw⟩ :=
    sepLocallyFinite_disjointOpen K₃ (fun _ => univ) hK₃_cpt (E.N_sep_lf.subset hK₃_sub) hK₃_pw
      (fun _ => isOpen_univ) (fun _ => subset_univ _)
  choose W hΦU hColRoot hBaseU hEmpty using fun k =>
    l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets
      E hGW hGW_int hN₀_disj hPair k (hUo k)
      (subset_union_left.trans (hK₃U k))
      (fun i => (subset_iUnion (fun j => range (E.cap k j).disc.framing) i).trans
        (subset_union_right.trans (hK₃U k)))
  exact ⟨W, U_base, hUo, hΦU, hColRoot, hBaseU, hUpw,
    fun _ _ hkl => (hUpw hkl).mono (hBaseU _) (hBaseU _),
    fun k => l4CrossBaseCarrier_subset_N_sep (E.N_sep_sup k) (W k).T, hEmpty⟩

/-! ## Section 5 — Stage-3 Parent Normal-Gauge Twist Preserves Outlet Disks & Base Carrier -/

private def l4ro_retagOutlets
    {k : OG.κ} (W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    (T' : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (hTw : T'.tower = W.T.tower) (hL : T'.L = W.T.L) :
    SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k :=
  { T := T'
    D_o := fun j => W.D_o (hTw ▸ j)
    D_diffeo := fun j => W.D_diffeo (hTw ▸ j)
    D_germ := fun j => by
      have h : ∀ (A B : Tower) (e : A = B) (x : A.Terminal),
          A.terminalBoundary x = B.terminalBoundary (e ▸ x) := by rintro _ _ rfl _; rfl
      rw [h T'.tower W.T.tower hTw j]
      exact W.D_germ (hTw ▸ j)
    D_avoid := fun j => by
      have h : ∀ (A : Tower) (e : A = W.T.tower) (x : A.Terminal),
          Disjoint (W.D_o (e ▸ x) '' zeroSlice (ball (0 : ℂ) 1)) (A.support ∪ W.T.L) := by
        rintro _ rfl x; exact W.D_avoid x
      rw [hL]; exact h T'.tower hTw j
    D_pair := fun j₁ j₂ hne => W.D_pair (fun h => hne (by
      have hinj : ∀ (A B : Tower) (e : A = B) (x y : A.Terminal),
          (e ▸ x : B.Terminal) = (e ▸ y : B.Terminal) → x = y := by rintro _ _ rfl _ _ hp; exact hp
      exact hinj T'.tower W.T.tower hTw j₁ j₂ h))
    r₁ := W.r₁, r₂ := W.r₂, r₃ := W.r₃, g := W.g
    hT_eq := hTw.trans W.hT_eq
    hL_disj := fun o₁ o₂ => hL.symm ▸ W.hL_disj o₁ o₂ }

/-- **Stage-3 Parent Normal-Gauge Twist Preserving Model Outlet Disks (`l4BodyPush_twist_preserves_outletDisks`)**:
Applies `l4BodyPush_twist_rerootedThreeLevel_stage3` to any `W : SwarmActualRerootedThreeLevelWithOutlets_ST`
with an arbitrary Stage-3 integer twist vector `m` (fixing base spheres and `.first` generating circles),
producing `W_tw` with IDENTICAL `tower`, `L`, `innerBoundary`, `collar.collarMap`, `l4CrossBaseCarrier`,
3-level decomposition `(r₁, r₂, r₃, g)`, and embedded framed `.second` outlet disks `D_o`! -/
theorem l4BodyPush_twist_preserves_outletDisks
    {k : OG.κ} (W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    (h : ∀ o₁ o₂, (W.r₃ o₁ o₂).surface.sites.ambientSurface → unitCircle)
    (hsm : ∀ o₁ o₂ v, SmoothAt (h o₁ o₂) v)
    (hbase : ∀ o₁ o₂, ∀ v ∈ (W.r₃ o₁ o₂).surface.sites.sphereChartSource,
      h o₁ o₂ =ᶠ[𝓝 ((W.r₃ o₁ o₂).surface.sites.sphereInclusion v)] (fun _ => 1))
    (hfirst : ∀ o₁ o₂, ∀ p ∈ (W.r₃ o₁ o₂).surface.sites.sites, ∀ x,
      h o₁ o₂ =ᶠ[𝓝 ((W.r₃ o₁ o₂).surface.sites.generatingCircle p .first x)] (fun _ => 1)) :
    ∃ W_tw : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k,
      W_tw.T.tower = W.T.tower ∧
      W_tw.T.L = W.T.L ∧
      W_tw.T.innerBoundary = W.T.innerBoundary ∧
      W_tw.T.collar.collarMap = W.T.collar.collarMap ∧
      W_tw.T.W ⊆ W.T.W ∧
      W_tw.T.Φ '' W_tw.T.W ⊆ W.T.Φ '' W.T.W ∧
      EqOn W_tw.T.Φ W.T.Φ (W.T.tower.support ∪ W.T.L) ∧
      W_tw.T.Φ =ᶠ[𝓝ˢ W.T.L] W.T.Φ ∧
      l4CrossBaseCarrier W_tw.T = l4CrossBaseCarrier W.T ∧
      (∀ (o₁ : W.r₁.Outlet) (o₂ : (W.r₂ o₁).Outlet)
        (hh : Continuous (h o₁ o₂)) (p : (W.r₃ o₁ o₂).surface.sites.sites),
        (W_tw.T.Φ ∘ ((W.r₃ o₁ o₂).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (W.T.Φ ∘ (W.r₃ o₁ o₂).surface.chart ∘ swarmNormalGauge (h o₁ o₂) hh ∘
            (W.r₃ o₁ o₂).surface.sites.outletChart p.1 .second 1)) := by
  obtain ⟨T_tw, hTw, hL, hIb, hCol, hWsub, hΦsub, hEqOn, hGermL, hOut⟩ :=
    l4BodyPush_twist_rerootedThreeLevel_stage3 W.T W.r₁ W.r₂ W.r₃ W.g W.hT_eq W.hL_disj
      h hsm hbase hfirst
  have hBaseEq : l4CrossBaseCarrier T_tw = l4CrossBaseCarrier W.T := by
    unfold l4CrossBaseCarrier
    rw [hTw, hL, hCol, hEqOn.image_eq]
  exact ⟨l4ro_retagOutlets W T_tw hTw hL,
    hTw, hL, hIb, hCol, hWsub, hΦsub, hEqOn, hGermL, hBaseEq, hOut⟩

end GenericAndRerootedOutlets

#print axioms l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets
#print axioms l4BodyPush_level3_graft_with_outlets
#print axioms l4BodyPush_exists_generic_threeLevel_with_outlets
#print axioms l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets
#print axioms l4BodyPush_exists_actual_rerooted_threeLevel_with_outletDisks
#print axioms l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks
#print axioms l4BodyPush_twist_preserves_outletDisks

end Poincare4DModern.Core
