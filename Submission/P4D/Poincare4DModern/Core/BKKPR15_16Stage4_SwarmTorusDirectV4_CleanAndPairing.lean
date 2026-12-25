import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_Discharge
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Direct V4 Torus Assembly — Module 1: Clean-Whitney Closure, Global Puncture Pairing & Model-Quarter Hit Localization (`SwarmTorusDirectV4_CleanAndPairing`)

Provides the direct foundation for `SwarmTorusDirectV4_*` wiring `P1APreparedStage3Output_v4` +
`SwarmCliffordModelLiftEq` directly into AGY #18 (`swarm_guide_stage2_and_pieceControl`,
`swarm_guide_stage2_of_embedded_subcaps`) and AGY #26 (`swarm_v4_discharge_hGeom_of_dualObstacleAll`):

1. **Unconditional Dual-Obstacle Puncture Clearance (`DualCoreOwnWhitney`)**:
   - Proves `G.coreFull ∩ Set.range (Qv.Q.S.whitney k).core = {Qv.Q.q k}` unconditionally for ANY
     `Qv : P1APreparedStage3Output_v4` and `G : SwarmV4PreparedDualGerm Qv k ε_O`.
   - Proves that EVERY chosen puncture disc `(Qv.Q.S.whitney k).core '' closedBall (C k).u j (δ k).1 j`
     avoids the globally closed dual obstacle `swarmV4DualObstacleAll G_germ`, yielding a positive
     normal thinning radius `ρ_p > 0` keeping the full 4D puncture ball disjoint from
     `swarmV4DualObstacleAll G_germ`.
2. **Unconditional Clean-Whitney Full Closure (`CleanWhitneyClosure`)**:
   - Proves `swarm_directV4_torus_of_cleanWhitney`: for ANY `Qv` + `hLift` with embedded pairwise-disjoint
     Whitney cores (`∀ k, Qv.Q.whitneyBad k = ∅`) — with NO embeddedness assumption on `Qv.capSmooth` —
     inhabits the EXACT existential conclusion of `P1AStage4TorusAttachments_v4_canon` by wiring
     `SwarmTorusLocalFill4D` directly through AGY #18's `SwarmTorusStage1NeckHandoff` +
     `swarm_guide_stage2_of_embedded_subcaps` + `swarm_guide_stage2_and_pieceControl` and AGY #26's
     `swarm_v4_discharge_hGeom_of_dualObstacleAll`!
3. **Unconditional Global Puncture Pairing (`GlobalPuncturePairing`)**:
   - For ANY `Qv : P1APreparedStage3Output_v4` (arbitrary Whitney self- and cross-intersections),
     partitions ALL punctures `Σ k, Fin (C k).g` into `isKept` (dummy + one side of each double-point
     pair) and `isTubed` (other side, with unique kept partner `partner a ≠ a` and FINITE target fiber
     per label `l`).
4. **Unconditional Model-Quarter Transverse Hit Localization (`ModelWhitneyQuarterHit`)**:
   - Proves `Qv.Q.q l ∈ interior (Qv.swarmClosedTorusCarrier l)` via `swarmLiftParTorus` at `α = 0`.
   - Proves via `Qv.Q.body_transverse l`, `Qv.body_own_whitney_model l`, and the inverse function
     theorem that `(Qv.Q.S.whitney l).core` maps a neighborhood of `x_l` diffeomorphically onto an open
     ball around `(1, 1)` in `ModelWhitneyQuarter`, so for every sufficiently small `α > 0`,
     `(Qv.Q.S.whitney l).core` hits `(swarmLiftParTorus Qv hLift l sgn α ρ).torusMap` transversely at
     its exact puncture center `torusThickMap torusBaseE0 torusBaseE0 0` at a unique parameter
     `z_l(α) ∈ ball 0 (1/2)` distinct from `x_l` and all `(C l).u j`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Prepared Thin-Map Helpers & Dual-Obstacle Puncture Clearance -/

section DualCoreOwnWhitney

private lemma directV4_preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private lemma directV4_preparedThinMap_injective {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (preparedThinMap ρ a) := by
  have h0 : Function.Injective (affDisc4D (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from
      affDisc4D_leftInv _ (by norm_num)).injective
  have h1 : Function.Injective (thinNormalMap4D ρ (2 * a)) :=
    (show Function.LeftInverse (thinNormalInv4D ρ (2 * a)) (thinNormalMap4D ρ (2 * a)) from
      thinNormalMap4D_leftInv hρ hρ').injective
  have h2 : Function.Injective (affDisc4DInv (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from
      affDisc4D_rightInv _ (by norm_num)).injective
  exact h2.comp (h1.comp h0)

private lemma directV4_preparedThinMap_bijective_fderiv {ρ a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
  have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
  have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a)
    (by linarith) (by linarith)).differentiable (by simp)
  have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
  unfold preparedThinMap
  rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
  exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
    ((thinNormalMap4D_bijective_fderiv hρ hρ' (by linarith) (by linarith) _).comp
      (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))

private lemma directV4_preparedThinMap_eq_const_rho {ρ a : ℝ}
    (ha' : a < 1 / 2) {x v : Euc 2} (hx : ‖x‖ ≤ a) :
    preparedThinMap ρ a (euc2ProdToEuc4 (x, v)) = euc2ProdToEuc4 (x, ρ • v) := by
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]

private lemma directV4_norm_euc2ProdToEuc4_right_zero (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius} {ε_O : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Unconditional Straightened-Dual Own-Whitney Intersection**:
For EVERY `Qv : P1APreparedStage3Output_v4 η P` and EVERY `G : SwarmV4PreparedDualGerm Qv k ε_O`,
the straightened contraction core `G.coreFull` meets `Set.range (Qv.Q.S.whitney k).core` ONLY at
the single private hit `{Qv.Q.q k}`! -/
theorem swarm_directV4_coreFull_inter_own_whitney
    {Qv : P1APreparedStage3Output_v4 η P} {k : Qv.Q.S.κ}
    (G : SwarmV4PreparedDualGerm Qv k ε_O) :
    G.coreFull ∩ Set.range (Qv.Q.S.whitney k).core = {Qv.Q.q k} := by
  ext y; constructor
  · rintro ⟨⟨_, ⟨q, rfl⟩, rfl⟩, ⟨w, hw⟩⟩
    by_cases hq : q.1 ∈ G.L.patch₀ '' ball (0 : Euc 2) G.L.r_patch
    · rcases hq with ⟨u, hu, huEq⟩
      have hu_cb : u ∈ closedBall (0 : Euc 2) G.L.r_patch := ball_subset_closedBall hu
      have hcore := G.L.hpatch₀_core u hu_cb
      have hq_ext : G.D.sphere.extMap (G.L.patch₀ u, 0) = G.D.sphere.core q := by
        rw [huEq]
        exact G.D.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩
      rw [hq_ext] at hcore
      have hΦ_eq : G.L.Φ (euc2ProdToEuc4 (0, u)) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1, u)) := by
        rw [G.L.hΦ_eq]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hcore, hΦ_eq] at hw ⊢
      have hU : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1, u)) ∈ G.U := by
        rw [← hΦ_eq]
        exact G.L.hΦ_U _ (mem_ball_zero_iff.mpr (by
          rw [norm_euc2ProdToEuc4_left_zero]
          exact (mem_ball_zero_iff.mp hu).trans G.L.r_patch_lt_R_chart))
      have hw_near : ‖(w : Euc 2) - G.x.1‖ < G.r_loc := by
        by_contra hfar
        push Not at hfar
        exact Set.disjoint_left.mp (G.hClosedBall_far_core.mono_left ball_subset_closedBall)
          hU (hw ▸ ⟨w, hfar, rfl⟩)
      have h1_ball : euc2ProdToEuc4 (G.x.1, u) ∈ ball (euc2ProdToEuc4 (G.x.1, 0)) G.r_inj := by
        rw [mem_ball, dist_eq_norm]
        have hsub : euc2ProdToEuc4 (G.x.1, u) - euc2ProdToEuc4 (G.x.1, 0) =
            euc2ProdToEuc4 (0, u) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub, norm_euc2ProdToEuc4_left_zero]
        have hlt : ‖u‖ < G.r_inj / 4 := (mem_ball_zero_iff.mp hu).trans G.r_patch_lt_r_loc
        linarith [G.hr_inj_pos]
      have h2_ball : euc2ProdToEuc4 (w.1, 0) ∈ ball (euc2ProdToEuc4 (G.x.1, 0)) G.r_inj := by
        rw [mem_ball, dist_eq_norm]
        have hsub : euc2ProdToEuc4 (w.1, (0 : Euc 2)) - euc2ProdToEuc4 (G.x.1, 0) =
            euc2ProdToEuc4 (w.1 - G.x.1, 0) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub, directV4_norm_euc2ProdToEuc4_right_zero]
        have hlt : ‖w.1 - G.x.1‖ < G.r_inj / 4 := hw_near
        linarith [G.hr_inj_pos]
      have hEq_ext : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (w.1, 0)) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1, u)) := by
        calc (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (w.1, 0))
            = (Qv.Q.S.whitney k).core w := (Qv.Q.S.whitney k).extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)
          _ = (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1, u)) := hw
      have hpt := G.hW_inj h2_ball h1_ball hEq_ext
      have hu0 : u = 0 := by
        have h := congrArg euc4SndCLM hpt
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (w.1, 0))).2 =
          (euc4ToEuc2Prod (euc2ProdToEuc4 (G.x.1, u))).2 at h
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h
        exact h.symm
      rw [mem_singleton_iff, hu0]
      exact ((Qv.Q.S.whitney k).extMap_eq (G.x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans G.hx_eq
    · exfalso
      exact Set.disjoint_left.mp G.coreOffPatch_disjoint_own_whitney_core
        ⟨G.D.sphere.core q, ⟨q, hq, rfl⟩, rfl⟩ ⟨w, hw⟩
  · rintro rfl
    exact ⟨G.hit_mem_coreFull, ⟨G.x, G.hx_eq⟩⟩

/-- **Unconditional Puncture-Disc Clearance from `swarmV4DualObstacleAll`**:
For EVERY `Qv`, EVERY prepared dual germ family `G_germ`, EVERY puncture radius choice `δ`, and
EVERY `(k, j)`, the 2D core of the puncture disc `{x | ‖x - (C k).u j‖ ≤ (δ k).1 j}` is 100%
disjoint from the closed global dual obstacle `swarmV4DualObstacleAll G_germ`! -/
theorem swarm_directV4_puncture_core_disjoint_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    (δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes)
    (k : Qv.Q.S.κ) (j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) :
    Disjoint
      ((Qv.Q.S.whitney k).core '' {x : ClosedD2 |
        ‖(x : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖ ≤ (δ k).1 j})
      (swarmV4DualObstacleAll G_germ) := by
  let C := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hmk : m = k
  · subst hmk
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hDual
    have hmem : (Qv.Q.S.whitney m).core x ∈ (G_germ m).coreFull ∩ Set.range (Qv.Q.S.whitney m).core :=
      ⟨hDual, ⟨x, rfl⟩⟩
    rw [swarm_directV4_coreFull_inter_own_whitney (G_germ m), mem_singleton_iff] at hmem
    have hclr : C.radiusMax j < ‖(x : Euc 2) - C.u j‖ := C.private_hit_clear x hmem j
    have hle : (δ m).1 j ≤ C.radiusMax j := ((δ m).2 j).2
    linarith [show ‖(x : Euc 2) - C.u j‖ ≤ (δ m).1 j from hx]
  · exact ((G_germ m).coreFull_disjoint_foreign_whitney_core k hmk).symm.mono_left
      (Set.image_subset_range _ _)

/-- Positive normal thinning radius keeping a 4D puncture ball disjoint from `swarmV4DualObstacleAll`. -/
theorem swarm_directV4_puncture_ball_avoids_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    (δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes)
    (k : Qv.Q.S.κ) (j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g)
    {a : ℝ} (ha_gt : ‖(Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖ + (δ k).1 j < a)
    (ha_lt : a < 1 / 2) :
    ∃ ρ_p : ℝ, 0 < ρ_p ∧ ρ_p ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_p →
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) ''
            (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖ ≤ (δ k).1 j}))
          (swarmV4DualObstacleAll G_germ) := by
  let C := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let A : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - C.u j‖ ≤ (δ k).1 j}
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hA_cpt : IsCompact A :=
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
  obtain ⟨ρ_p, hρ0, hρ1, hDisj⟩ := swarm_v4_normal_thinning_avoids_closed hA_cpt
    (Qv.Q.S.whitney k).framing.continuous
    (isClosed_swarmV4DualObstacleAll G_germ)
    (swarm_directV4_puncture_core_disjoint_dualObstacleAll G_germ δ k j)
  refine ⟨ρ_p, hρ0, hρ1, fun ρ hρ_pos hρ_le => hDisj.mono_left ?_⟩
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hp_norm : ‖(p.1 : Euc 2)‖ ≤ a := by
    have htri := norm_add_le (C.u j) ((p.1 : Euc 2) - C.u j)
    rw [add_sub_cancel] at htri
    linarith [show ‖(p.1 : Euc 2) - C.u j‖ ≤ (δ k).1 j from hp]
  let v' : ClosedD2 := ⟨ρ • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    exact (mul_le_of_le_one_right hρ_pos.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le.trans hρ1)⟩
  refine ⟨(p.1, v'), ⟨hp, ?_⟩, ?_⟩
  · change ‖ρ • p.2.1‖ ≤ ρ_p
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
    exact (mul_le_of_le_one_right hρ_pos.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ_le
  · change (Qv.Q.S.whitney k).framing (p.1, v') =
      (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1)))
    rw [directV4_preparedThinMap_eq_const_rho ha_lt hp_norm]
    exact ((Qv.Q.S.whitney k).extMap_eq (p.1, v')).symm

end DualCoreOwnWhitney

/-! ## Section 2: Unconditional Clean-Whitney Full Closure (`∀ k, Qv.Q.whitneyBad k = ∅`) -/

section CleanWhitneyClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private lemma directV4_bijective_fderiv_eventually
    {g : Euc4 → Euc4} {x₀ : Euc4}
    (hg : ContDiffAt ℝ ∞ g x₀) (hbij : Function.Bijective (fderiv ℝ g x₀)) :
    {z : Euc4 | Function.Bijective (fderiv ℝ g z)} ∈ 𝓝 x₀ := by
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ g x₀)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let Lc : Euc4 →L[ℝ] Euc4 := L.toContinuousLinearMap
  let Lsc : Euc4 →L[ℝ] Euc4 := L.symm.toContinuousLinearMap
  let ε : ℝ := (‖Lsc‖ + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith [norm_nonneg Lsc])
  have hpre := (hg.continuousAt_fderiv (by simp)).preimage_mem_nhds
    (Metric.ball_mem_nhds (fderiv ℝ g x₀) hε)
  refine Filter.mem_of_superset hpre fun z hz => ?_
  have hdist : ‖Lc - fderiv ℝ g z‖ < ε := by
    change fderiv ℝ g z ∈ Metric.ball (fderiv ℝ g x₀) ε at hz
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
    exact hz
  have hinj : Function.Injective (fderiv ℝ g z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hlv : Lsc ((Lc - fderiv ℝ g z) v) = v := by
      change L.symm (L v - fderiv ℝ g z v) = v
      rw [hv, sub_zero, L.symm_apply_apply]
    have hle1 : ‖v‖ ≤ ‖Lsc‖ * ‖(Lc - fderiv ℝ g z) v‖ := by
      conv_lhs => rw [← hlv]
      exact ContinuousLinearMap.le_opNorm Lsc _
    have hle2 : ‖(Lc - fderiv ℝ g z) v‖ ≤ ‖Lc - fderiv ℝ g z‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hden : 0 < ‖Lsc‖ + 1 := by linarith [norm_nonneg Lsc]
    have hprod : ‖Lsc‖ * ‖Lc - fderiv ℝ g z‖ < 1 := by
      have h1 : ‖Lsc‖ * ε < 1 := by
        dsimp only [ε]
        rw [mul_inv_lt_iff₀ hden]; linarith
      calc ‖Lsc‖ * ‖Lc - fderiv ℝ g z‖ ≤ ‖Lsc‖ * ε :=
            mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
        _ < 1 := h1
    have hle3 : ‖v‖ ≤ (‖Lsc‖ * ‖Lc - fderiv ℝ g z‖) * ‖v‖ := by
      nlinarith [norm_nonneg Lsc]
    nlinarith
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma directV4_eqRec_heq {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

/-- When `Qv.Q.whitneyBad k = ∅`, for ANY transition threshold `a ∈ (Qv.Q.bandStart k, 1/2)` there
is a positive thinning radius `ρ_inj ∈ (0, 1]` such that for EVERY `ρ ∈ (0, ρ_inj]` there exists an
open neighborhood `V ⊇ Set.range handleToEuc4` on which `(whitney k).extMap ∘ preparedThinMap ρ a`
is `C^∞`, everywhere regular, and globally injective! -/
theorem swarm_directV4_clean_handle_inj_and_regular
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    (hClean : Qv.Q.whitneyBad k = ∅)
    {a : ℝ} (ha_lo : Qv.Q.bandStart k < a) (ha_hi : a < 1 / 2) :
    ∃ ρ_inj : ℝ, 0 < ρ_inj ∧ ρ_inj ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_inj →
        let F := (Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a
        ∃ V : Set Euc4,
          IsOpen V ∧ Set.range handleToEuc4 ⊆ V ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V ∧
          (∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
          Set.InjOn F V := by
  classical
  let W := Qv.Q.S.whitney k
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Compactness gives `ρ_inj > 0` making `W.extMap ∘ preparedThinMap ρ a` injective on `range handleToEuc4`!
  let Bad : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1 ≠ pq.2 ∧ W.framing pq.1 = W.framing pq.2}
  have hBad_closed : IsClosed Bad := swarm_isClosed_offdiag_coincidences W.framing W.locally_injective
  let A : Set StandardHandle := {p : StandardHandle | (p.2 : Euc 2) = 0 ∨ Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖}
  have hA_cpt : IsCompact A :=
    ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)).isCompact
  have hAA_sub : A ×ˢ A ⊆ Badᶜ := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨hne, hEq⟩
    by_cases hzero : (p.2 : Euc 2) = 0 ∧ (q.2 : Euc 2) = 0
    · have hp1_ne : p.1 ≠ q.1 := fun h1 => hne (Prod.ext h1 (Subtype.ext (hzero.1.trans hzero.2.symm)))
      have hp_eq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero.1)
      have hq_eq : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero.2)
      rw [hp_eq, hq_eq] at hEq
      have hbad : p.1 ∈ Qv.Q.whitneyBad k := ⟨k, q.1, fun h => hp1_ne (congrArg Prod.snd h), hEq⟩
      rw [hClean] at hbad; exact hbad
    · push Not at hzero
      have hnz : (p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0 := by
        by_cases hp0 : (p.2 : Euc 2) = 0
        · exact Or.inr (hzero hp0)
        · exact Or.inl hp0
      exact hne (Qv.Q.band_regular_injective k p q hp hq hnz hEq)
  obtain ⟨U_A, V_A, hUA_open, hVA_open, hA_U, hA_V, hUV_sub⟩ :=
    generalized_tube_lemma hA_cpt hA_cpt hBad_closed.isOpen_compl hAA_sub
  obtain ⟨r_inj, hr_inj_pos, hr_inj_sub⟩ :=
    hA_cpt.exists_thickening_subset_open (hUA_open.inter hVA_open) (subset_inter hA_U hA_V)
  let ρ_inj : ℝ := min 1 (r_inj / 2)
  have hρ_inj_pos : 0 < ρ_inj := lt_min zero_lt_one (half_pos hr_inj_pos)
  refine ⟨ρ_inj, hρ_inj_pos, min_le_left _ _, fun ρ hρ0 hρ_le => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ_le.trans (min_le_left _ _)
  let F : Euc4 → M := W.extMap ∘ preparedThinMap ρ a
  have ha_pos : 0 < a := (Qv.Q.bandStart_pos k).trans ha_lo
  have hT_cd : ContDiff ℝ ∞ (preparedThinMap ρ a) := directV4_preparedThinMap_smooth ha_pos ha_hi
  have hT_bij : ∀ z, Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) :=
    directV4_preparedThinMap_bijective_fderiv hρ0 hρ1 ha_pos ha_hi
  have hF_cd_all : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F :=
    W.contMDiff_extMap.comp hT_cd.contMDiff
  -- Regular open neighborhood of `Set.range handleToEuc4` for `W.extMap`:
  have hReg_W (p : StandardHandle) :
      ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 p ∈ U ∧
        ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    have hcont := (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap (handleToEuc4 p)))
        (mem_chart_source Euc4 (W.extMap (handleToEuc4 p)))).comp (handleToEuc4 p)
        W.contMDiff_extMap.contMDiffAt))
    have hsrc : (W.extMap ⁻¹' (chartAt Euc4 (W.extMap (handleToEuc4 p))).source) ∈ 𝓝 (handleToEuc4 p) :=
      W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        ((chartAt Euc4 (W.extMap (handleToEuc4 p))).open_source.mem_nhds
          (mem_chart_source Euc4 (W.extMap (handleToEuc4 p))))
    have hU₀_mem : {z : Euc4 | Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) z)} ∈
        𝓝 (handleToEuc4 p) :=
      directV4_bijective_fderiv_eventually hcont (Qv.Q.S.whitney_bij_fderiv k p)
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hsrc hU₀_mem)
    refine ⟨U, hU_open, hpU, fun z hz => ?_⟩
    have hz_src : W.extMap z ∈ (chartAt Euc4 (W.extMap (handleToEuc4 p))).source := (hU_sub hz).1
    have hz_bij := (hU_sub hz).2
    let e₀ := chartAt Euc4 (W.extMap (handleToEuc4 p))
    let e₁ := chartAt Euc4 (W.extMap z)
    have htr_cd : ContDiffAt ℝ ∞ (e₁ ∘ e₀.symm) (e₀ (W.extMap z)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap z))).contMDiffAt
          (e₁.open_source.mem_nhds (by rw [e₀.left_inv hz_src]; exact mem_chart_source Euc4 (W.extMap z)))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap (handleToEuc4 p)))).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source hz_src))))
    have hinv_cd : ContDiffAt ℝ ∞ (e₀ ∘ e₁.symm) (e₁ (W.extMap z)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap (handleToEuc4 p)))).contMDiffAt
          (e₀.open_source.mem_nhds (by rwa [e₁.left_inv (mem_chart_source Euc4 (W.extMap z))]))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap z))).contMDiffAt
            (e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source Euc4 (W.extMap z))))))
    have hev_tr : (e₀ ∘ e₁.symm) ∘ (e₁ ∘ e₀.symm) =ᶠ[𝓝 (e₀ (W.extMap z))] id := by
      have h1 : e₀.symm ⁻¹' e₁.source ∈ 𝓝 (e₀ (W.extMap z)) :=
        (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds (e₀.map_source hz_src))).preimage_mem_nhds
          (e₁.open_source.mem_nhds (by rw [e₀.left_inv hz_src]; exact mem_chart_source Euc4 (W.extMap z)))
      have h2 : e₀.target ∈ 𝓝 (e₀ (W.extMap z)) := e₀.open_target.mem_nhds (e₀.map_source hz_src)
      filter_upwards [h1, h2] with w hw1 hw2
      simp only [Function.comp_apply, id_eq]
      rw [e₁.left_inv hw1, e₀.right_inv hw2]
    have htr_bij : Function.Bijective (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ (W.extMap z))) := by
      have hcomp : (fderiv ℝ (e₀ ∘ e₁.symm) (e₁ (W.extMap z))).comp
          (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ (W.extMap z))) = ContinuousLinearMap.id ℝ Euc4 := by
        have hval : (e₁ ∘ e₀.symm) (e₀ (W.extMap z)) = e₁ (W.extMap z) := by
          simp [Function.comp_apply, e₀.left_inv hz_src]
        rw [← hval, ← fderiv_comp _ (by rw [hval]; exact hinv_cd.differentiableAt (by simp))
          (htr_cd.differentiableAt (by simp)), hev_tr.fderiv_eq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ (W.extMap z))) := fun v₁ v₂ hv => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, ← h2, hv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev_W : (e₁ ∘ W.extMap) =ᶠ[𝓝 z] ((e₁ ∘ e₀.symm) ∘ (e₀ ∘ W.extMap)) := by
      filter_upwards [W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e₀.open_source.mem_nhds hz_src)] with w hw
      simp only [Function.comp_apply, e₀.left_inv hw]
    have hW_e0_cd : ContDiffAt ℝ ∞ (e₀ ∘ W.extMap) z :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap (handleToEuc4 p)))).contMDiffAt
          (e₀.open_source.mem_nhds hz_src) |>.comp z W.contMDiff_extMap.contMDiffAt)
    rw [hev_W.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp))
      (hW_e0_cd.differentiableAt (by simp))]
    exact htr_bij.comp hz_bij
  choose UW hUW_open hUW_mem hUW_bij using hReg_W
  let U_regW : Set Euc4 := ⋃ p : StandardHandle, UW p
  have hUregW_open : IsOpen U_regW := isOpen_iUnion hUW_open
  have hUregW_bij : ∀ z ∈ U_regW,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨p, hp⟩
    exact hUW_bij p z hp
  let U_regF : Set Euc4 := preparedThinMap ρ a ⁻¹' U_regW
  have hUregF_open : IsOpen U_regF := hUregW_open.preimage hT_cd.continuous
  have hHandle_UregF : Set.range handleToEuc4 ⊆ U_regF := by
    rintro _ ⟨p, rfl⟩
    let c : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    have hc0 : 0 ≤ c := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
    have hc1 : c ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨c • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
      exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp p.2.2)).trans hc1⟩)
    have hEq : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q :=
      preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
    change preparedThinMap ρ a (handleToEuc4 p) ∈ U_regW
    rw [hEq]; exact mem_iUnion.mpr ⟨q, hUW_mem q⟩
  have hUregF_bij : ∀ z ∈ U_regF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    have hWe_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (W.extMap (preparedThinMap ρ a z)) ∘ W.extMap)
        (preparedThinMap ρ a z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (W.extMap (preparedThinMap ρ a z)))
          (mem_chart_source Euc4 (W.extMap (preparedThinMap ρ a z)))).comp _ W.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (W.extMap (preparedThinMap ρ a z)) ∘ W.extMap) ∘ preparedThinMap ρ a) z)
    rw [fderiv_comp z (hWe_cd.differentiableAt (by simp)) (hT_cd.differentiable (by simp) z)]
    exact (hUregW_bij _ hz).comp (hT_bij z)
  have hF_inj_handle : Set.InjOn F (Set.range handleToEuc4) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hEq
    let mp (s : StandardHandle) : StandardHandle :=
      (s.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) • s.2.1, by
        have hc0 : 0 ≤ thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) :=
          hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
        have hc1 : thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) ≤ 1 :=
          (thinNormalScale_bounds hρ1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
        exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp s.2.2)).trans hc1⟩)
    have hmp_eq (s : StandardHandle) : F (handleToEuc4 s) = W.framing (mp s) := by
      change W.extMap (preparedThinMap ρ a (handleToEuc4 s)) = W.framing (mp s)
      rw [show preparedThinMap ρ a (handleToEuc4 s) = handleToEuc4 (mp s) from
        preparedThinMap_product_eq_v3 ρ a s.1.1 s.2.1]
      exact W.extMap_eq (mp s)
    have hmp_mem (s : StandardHandle) : mp s ∈ U_A ∩ V_A := by
      apply hr_inj_sub
      by_cases hs : Qv.Q.bandStart k ≤ ‖(s.1 : Euc 2)‖
      · exact Metric.self_subset_thickening hr_inj_pos _ (Or.inr hs)
      · push Not at hs
        have hs_lt : ‖(s.1 : Euc 2)‖ < a := hs.trans ha_lo
        have hsc : thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) = ρ :=
          thinNormalScale_eq_rho (by linarith) (by linarith)
        rw [Metric.mem_thickening_iff]
        refine ⟨(s.1, ⟨0, mem_closedBall_self zero_le_one⟩), Or.inl rfl, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_zero_right]
        change ‖thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) • s.2.1‖ < r_inj
        rw [hsc, norm_smul, Real.norm_of_nonneg hρ0.le]
        have hlt : ρ < r_inj := hρ_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_inj_pos))
        exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp s.2.2)).trans_lt hlt
    have hEq' : W.framing (mp p) = W.framing (mp q) := by rw [← hmp_eq p, ← hmp_eq q, hEq]
    have hmp_pq : mp p = mp q := by
      by_contra hne
      exact hUV_sub (show (mp p, mp q) ∈ U_A ×ˢ V_A from ⟨(hmp_mem p).1, (hmp_mem q).2⟩) ⟨hne, hEq'⟩
    have hT_eq : preparedThinMap ρ a (handleToEuc4 p) = preparedThinMap ρ a (handleToEuc4 q) := by
      have h1 : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 (mp p) :=
        preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
      have h2 : preparedThinMap ρ a (handleToEuc4 q) = handleToEuc4 (mp q) :=
        preparedThinMap_product_eq_v3 ρ a q.1.1 q.2.1
      rw [h1, h2, hmp_pq]
    exact directV4_preparedThinMap_injective hρ0 hρ1 hT_eq
  have hKh_cpt : IsCompact (Set.range handleToEuc4) :=
    isCompact_range isEmbedding_handleToEuc4.continuous
  obtain ⟨V, _, hV_open, hKh_V, hV_U, hV_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUregF_open hKh_cpt hHandle_UregF
      hF_cd_all.contMDiffOn hUregF_bij hF_inj_handle
  exact ⟨V, hV_open, hKh_V, hF_cd_all.contMDiffOn, fun z hz => hUregF_bij z (hV_U hz), hV_inj⟩

/-- **Unconditional Stage-1 Neck Handoff (All `.localFill`) for Clean Whitney Discs**:
When `∀ k, Qv.Q.whitneyBad k = ∅`, unconditionally builds `G_germ` (AGY #26) AND
`S1 : SwarmTorusStage1NeckHandoff Qv hLift` (AGY #18) with EVERY puncture realized as `.localFill`
and EVERY Stage-1 torus & local-fill open ball avoiding `swarmV4DualObstacleAll G_germ`! -/
theorem swarm_directV4_stage1NeckHandoff_of_cleanWhitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (hClean : ∀ k : Qv.Q.S.κ, Qv.Q.whitneyBad k = ∅) :
    ∃ (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4TwoRoundDualGerm Qv k)
      (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k, (S1.ρ k).1 ≤ (G_germ k).ρ_bound) ∧
      (∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (swarmV4DualObstacleExcept G_germ k)) ∧
      (∀ l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (swarmV4DualObstacleAll G_germ)) ∧
      (∀ l j, Disjoint (S1.branchEnvA l j) (swarmV4DualObstacleAll G_germ) ∧
        Disjoint (S1.branchEnvB l j) (swarmV4DualObstacleAll G_germ)) ∧
      (∀ k j, match S1.kind k j with | .localFill .. => True | .parallelTorus .. => False) := by
  classical
  let η₂ := stage4TwoRoundEta_v4 η_fill
  let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let δ (k : Qv.Q.S.κ) : (C k).Sizes := ⟨(C k).radiusMax, fun j => ⟨(C k).radiusMax_pos j, le_rfl⟩⟩
  obtain ⟨G_germ⟩ := exists_swarmV4PreparedDualGerm Qv hLift
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  -- Step 1: Build pairwise-disjoint controlled compact neighborhoods `N_full k` of the FULL Whitney
  -- skeletons `range (whitney k).core ∪ (whitney k).framing '' {1/2 ≤ ‖p.1‖}`!
  let Band (k : Qv.Q.S.κ) : Set M :=
    (Qv.Q.S.whitney k).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  let Skel (k : Qv.Q.S.κ) : Set M := Set.range (Qv.Q.S.whitney k).core ∪ Band k
  have hSkel_cpt (k : Qv.Q.S.κ) : IsCompact (Skel k) :=
    (isCompact_range (Qv.Q.S.whitney k).core.continuous).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (Qv.Q.S.whitney k).framing.continuous)
  have hSkel_sub_fr (k : Qv.Q.S.κ) : Skel k ⊆ Set.range (Qv.Q.S.whitney k).framing :=
    union_subset (Qv.Q.S.whitney k).range_core_subset (Set.image_subset_range _ _)
  have hSkel_clear (k : Qv.Q.S.κ) : Disjoint (Skel k) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (Qv.Q.S.whitney k).disjoint_K.mono_left (hSkel_sub_fr k)
  have hSkel_pw : Pairwise (Disjoint on Skel) := by
    intro k l hkl
    have hCC : Disjoint (Set.range (Qv.Q.S.whitney k).core) (Set.range (Qv.Q.S.whitney l).core) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hEq⟩
      have hbad : x ∈ Qv.Q.whitneyBad k := ⟨l, y, fun h => hkl (congrArg Prod.fst h), hEq.symm⟩
      rw [hClean k] at hbad; exact hbad
    have hCB : Disjoint (Set.range (Qv.Q.S.whitney k).core) (Band l) :=
      (Qv.Q.foreign_core_clear k l hkl).mono_right (Qv.Q.protected_band_subset_collar l)
    have hBC : Disjoint (Band k) (Set.range (Qv.Q.S.whitney l).core) :=
      ((Qv.Q.foreign_core_clear l k hkl.symm).mono_right (Qv.Q.protected_band_subset_collar k)).symm
    have hBB : Disjoint (Band k) (Band l) :=
      (Qv.Q.S.outerCollar_pw hkl).mono (Qv.Q.protected_band_subset_collar k)
        (Qv.Q.protected_band_subset_collar l)
    exact (hCC.union_right hCB).union_left (hBC.union_right hBB)
  have hSkel_lf : LocallyFinite Skel := Qv.Q.S.whitney_lf.subset hSkel_sub_fr
  have hPiece_le_chain (t : HalfLine) :
      stage4PieceRadius_A3 η₂ t ≤ chainControlRadius (stage4LoopFillRadius_A3 η₂) 3 (by omega) t := by
    rw [stage4PieceRadius_eq_div_A3]
    unfold stage4LoopFillRadius_A3 stage4CapSepRadius_A3
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η₂)]
    have hpos := (stage4GropeTargetRadius_A3 η₂).pos t
    norm_num; linarith
  have hSkel_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (chainControlRadius (stage4LoopFillRadius_A3 η₂) 3 (by omega)) (Skel k) :=
    (hasControlDiameter_mono_radius hPiece_le_chain (Qv.Q.S.whitney_small k)).mono (hSkel_sub_fr k)
  obtain ⟨N_full, hNf_cpt, hSkel_int, hNf_clear, hNf_pw, hNf_lf, hNf_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r Qv.Q.S.isClosed_obstacleW
      hSkel_cpt hSkel_clear hSkel_pw hSkel_lf hSkel_small
  -- Step 2: For each `k`, choose `a' k ∈ (max bandStart (max_j (‖u_j‖ + δ_j)), 1/2)` and `ρ k`
  -- putting the ENTIRE handle image inside `interior (N_full k)` and avoiding `swarmV4DualObstacleExcept`,
  -- keeping full-handle injectivity, AND keeping every puncture ball disjoint from `swarmV4DualObstacleAll`!
  have hMaxPunc (k : Qv.Q.S.κ) :
      ∃ a₀ : ℝ, Qv.Q.bandStart k ≤ a₀ ∧ a₀ < 1 / 2 ∧
        ∀ j : Fin (C k).g, ‖(C k).u j‖ + (δ k).1 j < a₀ := by
    let s : Finset (Fin (C k).g) := Finset.univ
    have hne : s.Nonempty := ⟨⟨0, (C k).hg⟩, Finset.mem_univ _⟩
    let M_p : ℝ := s.sup' hne fun j => ‖(C k).u j‖ + (δ k).1 j
    have hMp_lt : M_p < 1 / 2 := by
      rw [Finset.sup'_lt_iff]
      intro j _
      exact (C k).size_half (δ k) j
    let a₀ : ℝ := max (Qv.Q.bandStart k) ((M_p + 1 / 2) / 2)
    refine ⟨a₀, le_max_left _ _, max_lt (Qv.Q.bandStart_lt_half k) (by linarith), fun j => ?_⟩
    have hle : ‖(C k).u j‖ + (δ k).1 j ≤ M_p := Finset.le_sup' (fun j => ‖(C k).u j‖ + (δ k).1 j) (Finset.mem_univ j)
    exact (by linarith : ‖(C k).u j‖ + (δ k).1 j < (M_p + 1 / 2) / 2).trans_le (le_max_right _ _)
  choose a₀ ha₀_ge ha₀_lt ha₀_punc using hMaxPunc
  have hBandThin (k : Qv.Q.S.κ) :
      ∃ (a' ρ_nb : ℝ), a₀ k < a' ∧ a' < 1 / 2 ∧ 0 < ρ_nb ∧ ρ_nb ≤ 1 ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_nb →
          ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a') '' Set.range handleToEuc4 ⊆ interior (N_full k) ∧
          Disjoint (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a') '' Set.range handleToEuc4)
            (swarmV4DualObstacleExcept G_germ k) := by
    let Z : Set M := (interior (N_full k))ᶜ ∪ swarmV4DualObstacleExcept G_germ k
    have hZ_cl : IsClosed Z := isOpen_interior.isClosed_compl.union (isClosed_swarmV4DualObstacleExcept G_germ k)
    have hCore_Z : Disjoint (Set.range (Qv.Q.S.whitney k).core) Z :=
      Disjoint.union_right
        (Set.disjoint_compl_right_iff_subset.mpr (subset_union_left.trans (hSkel_int k)))
        (swarmV4DualObstacleExcept_disjoint_whitney_core G_germ k)
    have hBand_Z : Disjoint (Band k) Z :=
      Disjoint.union_right
        (Set.disjoint_compl_right_iff_subset.mpr (subset_union_right.trans (hSkel_int k)))
        (swarmV4DualObstacleExcept_disjoint_protected_band G_germ k)
    obtain ⟨a', ρ_nb, ha', ha'_lt, hρ0, hρ1, hAvoid⟩ :=
      swarmHGeom_exists_band_and_thin_avoiding_closed Qv.Q k hZ_cl hCore_Z hBand_Z (ha₀_lt k)
    refine ⟨a', ρ_nb, ha', ha'_lt, hρ0, hρ1, fun ρ hρ hle => ?_⟩
    have hD := hAvoid a' le_rfl ha'_lt ρ hρ hle
    exact ⟨Set.disjoint_compl_right_iff_subset.mp (hD.mono_right subset_union_left),
      hD.mono_right subset_union_right⟩
  choose a' ρ_nb ha'_gt ha'_lt hρnb_pos hρnb_le hNbDual using hBandThin
  have hPuncDual (k : Qv.Q.S.κ) :
      ∃ ρ_all : ℝ, 0 < ρ_all ∧ ρ_all ≤ 1 ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_all → ∀ j : Fin (C k).g,
          Disjoint
            (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) ''
              (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j}))
            (swarmV4DualObstacleAll G_germ) := by
    have hEach (j : Fin (C k).g) :=
      swarm_directV4_puncture_ball_avoids_dualObstacleAll G_germ δ k j
        ((ha₀_punc k j).trans (ha'_gt k)) (ha'_lt k)
    choose ρ_j hρj0 hρj1 hρjD using hEach
    let s : Finset (Fin (C k).g) := Finset.univ
    have hne : s.Nonempty := ⟨⟨0, (C k).hg⟩, Finset.mem_univ _⟩
    let ρ_all : ℝ := s.inf' hne ρ_j
    have hpos : 0 < ρ_all := (Finset.lt_inf'_iff hne).mpr fun j _ => hρj0 j
    have hle1 : ρ_all ≤ 1 := (Finset.inf'_le ρ_j (Finset.mem_univ ⟨0, (C k).hg⟩)).trans (hρj1 _)
    refine ⟨ρ_all, hpos, hle1, fun ρ hρ hle j => hρjD j ρ hρ (hle.trans (Finset.inf'_le ρ_j (Finset.mem_univ j)))⟩
  choose ρ_punc hρp_pos hρp_le hPuncAvoid using hPuncDual
  have hInjStep (k : Qv.Q.S.κ) :=
    swarm_directV4_clean_handle_inj_and_regular Qv k (hClean k)
      ((ha₀_ge k).trans_lt (ha'_gt k)) (ha'_lt k)
  choose ρ_inj hρi_pos hρi_le hInjOpen using hInjStep
  let R (k : Qv.Q.S.κ) : ℝ := min (min (ρ_nb k) (G_germ k).ρ_bound) (min (ρ_punc k) (ρ_inj k))
  have hR_pos (k : Qv.Q.S.κ) : 0 < R k :=
    lt_min (lt_min (hρnb_pos k) (G_germ k).hρ_bound_pos) (lt_min (hρp_pos k) (hρi_pos k))
  let base' (k : Qv.Q.S.κ) :=
    (C k).baseFamilyBoundedAt_v3 (δ k) (a' k) ((ha₀_ge k).trans (ha'_gt k).le) (ha'_lt k)
      (R k) (hR_pos k)
  let B : P1ASeparatedBaseFamilies_piece Qv.Q C δ := {
    a := a'
    a_room := fun k => ⟨(ha₀_ge k).trans_lt (ha'_gt k), ha'_lt k⟩
    base := fun k => (base' k).1
    N := N_full
    N_compact := hNf_cpt
    N_separated := hNf_pw
    N_lf := hNf_lf
    N_clear := hNf_clear
    N_small := hNf_small
    base_sub := fun k ρ => by
      have hρ_nb : ρ.1 ≤ ρ_nb k :=
        (((ρ.2.2.trans (base' k).2).trans (min_le_left _ _)).trans (min_le_left _ _))
      exact (Set.image_mono (Set.image_subset_range _ _)).trans (hNbDual k ρ.1 ρ.2.1 hρ_nb).1 }
  let ρ (k : Qv.Q.S.κ) : (B.base k).Thinning := ⟨(B.base k).ρmax, (B.base k).ρmax_pos, le_rfl⟩
  have hρ_nb_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_nb k :=
    ((base' k).2.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ_bound_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ (G_germ k).ρ_bound :=
    ((base' k).2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ_punc_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_punc k :=
    ((base' k).2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_inj_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_inj k :=
    ((base' k).2.trans (min_le_right _ _)).trans (min_le_right _ _)
  -- Step 3: Build `V k` and `SwarmLocalPunctureFill` for every `(k, j)`!
  choose V hV_open hKh_V hF_cd hF_bij hV_inj using fun k => hInjOpen k (ρ k).1 (ρ k).2.1 (hρ_inj_k k)
  have hFull_sub_N (k : Qv.Q.S.κ) :
      (B.base k).F (ρ k) '' Set.range handleToEuc4 ⊆ interior (N_full k) :=
    (hNbDual k (ρ k).1 (ρ k).2.1 (hρ_nb_k k)).1
  have hFull_K (k : Qv.Q.S.κ) :
      Disjoint ((B.base k).F (ρ k) '' Set.range handleToEuc4) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (hNf_clear k).mono_left ((hFull_sub_N k).trans interior_subset)
  have hFill (k : Qv.Q.S.κ) (j : Fin (C k).g) :
      Nonempty (SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F') ((B.base k).F (ρ k))
        (V k) ((C k).u j) ((δ k).1 j) ((C k).size_pos (δ k) j) ((C k).size_in (δ k) j)) :=
    exists_swarm_local_puncture_fill (hV_open k) (hF_cd k) (hF_bij k) (hV_inj k)
      ((C k).size_pos (δ k) j) ((C k).size_in (δ k) j)
      ((Set.image_subset_range _ _).trans (hKh_V k))
      ((hFull_K k).mono_left (Set.image_mono (Set.image_subset_range _ _)))
  let L (k : Qv.Q.S.κ) (j : Fin (C k).g) := Classical.choice (hFill k j)
  have hBall_pw (k : Qv.Q.S.κ) : Pairwise fun i j : Fin (C k).g =>
      Disjoint
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u i‖ ≤ (δ k).1 i}))
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j})) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hpq : p = q := isEmbedding_handleToEuc4.injective
      ((hV_inj k) (hKh_V k ⟨q, rfl⟩) (hKh_V k ⟨p, rfl⟩) hEq).symm
    subst hpq
    have hgap := (C k).size_gap (δ k) hij
    have htri := norm_sub_le ((C k).u i - (p.1 : Euc 2)) ((C k).u j - (p.1 : Euc 2))
    rw [show ((C k).u i - (p.1 : Euc 2)) - ((C k).u j - (p.1 : Euc 2)) = (C k).u i - (C k).u j by abel,
      norm_sub_rev ((C k).u i) (p.1 : Euc 2), norm_sub_rev ((C k).u j) (p.1 : Euc 2)] at htri
    linarith [show ‖(p.1 : Euc 2) - (C k).u i‖ ≤ (δ k).1 i from hp,
      show ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j from hq]
  -- Assemble `t k : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))`:
  let t (k : Qv.Q.S.κ) : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)) := {
    torusMap := fun j => (L k j).torusMap
    torusOpenDom := fun j => (L k j).torusOpenDom
    htor_open := fun j => (L k j).htor_open
    htor_cd := fun j => (L k j).htor_cd
    htor_bij := fun j => (L k j).htor_bij
    htor_dom := fun j => (L k j).htor_dom
    htor_inj := fun j => (L k j).htor_inj
    htor_pw := fun i j hij => (hBall_pw k hij).mono (L k i).htor_sub (L k j).htor_sub
    htor_K := fun j => (L k j).htor_K
    seamParam := fun j => (L k j).seamParam
    hseam_glue := fun j => (L k j).hseam_glue
    hbase_inter_torus := fun j => by
      have hsub : handleToEuc4 '' {p : StandardHandle | ∀ l, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖} ⊆
          V k ∩ {z : Euc4 | (δ k).1 j ≤ ‖(euc4ToEuc2Prod z).1 - (C k).u j‖} := by
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨hKh_V k ⟨p, rfl⟩, ?_⟩
        change (δ k).1 j ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - (C k).u j‖
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp j
      refine subset_antisymm ?_ ?_
      · exact (Set.inter_subset_inter_left _ (Set.image_mono hsub)).trans (L k j).hinter_local.subset
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hmem_other : ∀ l : Fin (C k).g, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖ := fun l => by
          by_cases hlj : l = j
          · subst hlj; exact hp.ge
          · have hgap := (C k).size_gap (δ k) hlj
            have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
            rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
              norm_sub_rev ((C k).u j) ((C k).u l)] at htri
            linarith [show ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hp]
        refine ⟨⟨handleToEuc4 p, ⟨p, hmem_other, rfl⟩, rfl⟩, ?_⟩
        have hmem : (B.base k).F (ρ k) (handleToEuc4 p) ∈
            (B.base k).F (ρ k) '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (C k).u j‖ = (δ k).1 j}) :=
          ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
        rw [← (L k j).hinter_local] at hmem
        exact hmem.2
    hseam_open := fun j p hp hpv => by
      obtain ⟨W, hW_open, hpW, hW_sub⟩ := (L k j).hseam_open_local p hp hpv
      have hp_norm : ‖(p.1 : Euc 2)‖ < 1 := by
        have htri := norm_add_le ((C k).u j) ((p.1 : Euc 2) - (C k).u j)
        rw [add_sub_cancel] at htri
        linarith [(C k).size_in (δ k) j, show ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hp]
      have hp_other : ∀ l : Fin (C k).g, l ≠ j → (δ k).1 l < ‖(p.1 : Euc 2) - (C k).u l‖ := fun l hlj => by
        have hgap := (C k).size_gap (δ k) hlj
        have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
        rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
          norm_sub_rev ((C k).u j) ((C k).u l)] at htri
        linarith [show ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hp]
      let Ugood : Set Euc4 :=
        V k ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
          ∀ l : Fin (C k).g, l ≠ j → (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (C k).u l‖}
      have hUgood_open : IsOpen Ugood := by
        have hEq : Ugood = V k ∩ ({z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩
            ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
              ⋂ l : {l : Fin (C k).g // l ≠ j}, {z : Euc4 | (δ k).1 l.1 < ‖euc4FstCLM z - (C k).u l.1‖})) := by
          ext z; simp [Ugood, euc4FstCLM, euc4SndCLM]
        rw [hEq]
        exact (hV_open k).inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_iInter_of_finite fun l =>
              isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))
      have hp_Ugood : handleToEuc4 p ∈ Ugood := by
        refine ⟨hKh_V k ⟨p, rfl⟩, ?_, ?_, fun l hlj => ?_⟩
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_norm
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hpv
        · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_other l hlj
      have hFUgood_open : IsOpen ((B.base k).F (ρ k) '' Ugood) :=
        isOpen_image_of_contMDiffOn_bijective_fderiv (hV_open k) (hF_cd k) (hF_bij k) hUgood_open
          inter_subset_left
      refine ⟨W ∩ ((B.base k).F (ρ k) '' Ugood), hW_open.inter hFUgood_open,
        ⟨hpW, ⟨handleToEuc4 p, hp_Ugood, rfl⟩⟩, ?_⟩
      rintro y ⟨hyW, ⟨z, hzGood, rfl⟩⟩
      rcases hW_sub hyW with (⟨z', ⟨hz'V, hz'gt, hz'v⟩, hEq⟩ | hyTor) | hySeam
      · have hzz : z' = z := (hV_inj k) hz'V hzGood.1 hEq
        subst hzz
        left; left
        let q : StandardHandle :=
          (⟨(euc4ToEuc2Prod z').1, mem_closedBall_zero_iff.mpr hzGood.2.1.le⟩,
           ⟨(euc4ToEuc2Prod z').2, mem_closedBall_zero_iff.mpr hzGood.2.2.1.le⟩)
        refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzGood.2.1,
          mem_ball_zero_iff.mpr hzGood.2.2.1⟩, fun l => ?_⟩, rfl⟩,
          congrArg ((B.base k).F (ρ k)) (euc2ProdToEuc4_euc4ToEuc2Prod z')⟩
        by_cases hlj : l = j
        · subst hlj; exact hz'gt
        · exact hzGood.2.2.2 l hlj
      · left; right; exact hyTor
      · right; exact hySeam }
  -- Step 4: Assemble `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (all `.localFill`)!
  have hTor_sub_N (k : Qv.Q.S.κ) (j : Fin (C k).g) :
      (t k).torusMap j '' modelPuncturedTorus4D ⊆ N_full k :=
    ((L k j).htor_sub.trans (Set.image_mono (Set.image_subset_range _ _))).trans
      ((hFull_sub_N k).trans interior_subset)
  have hLocBall_sub_N (k : Qv.Q.S.κ) (j : Fin (C k).g) :
      (B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (C k).u j‖ < (δ k).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆ N_full k :=
    (Set.image_mono (Set.image_subset_range _ _)).trans ((hFull_sub_N k).trans interior_subset)
  have hPunc_lt_one (k : Qv.Q.S.κ) (j : Fin (C k).g) (p : StandardHandle)
      (hp : ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j) : ‖(p.1 : Euc 2)‖ < 1 := by
    have htri := norm_add_le ((C k).u j) ((p.1 : Euc 2) - (C k).u j)
    rw [add_sub_cancel] at htri
    linarith [(C k).size_in (δ k) j]
  let kind (k : Qv.Q.S.κ) (j : Fin (C k).g) :
      SwarmStage1PunctureKind Qv (C k) (δ k) ((B.base k).F (ρ k)) (t k) j :=
    .localFill (V k) (L k j) rfl
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        have hpq : p = q := isEmbedding_handleToEuc4.injective
          ((hV_inj k) (hKh_V k ⟨q, rfl⟩) (hKh_V k ⟨p, rfl⟩) hEq).symm
        subst hpq; linarith [hp.1, hq j])
      (fun l hlj => (hBall_pw k hlj.symm).mono
        (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))) (L k l).htor_sub)
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hCol
        exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p (hPunc_lt_one k j p hp.1.le) hCol)
      (fun m hmk => by
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hCol
        exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).2 m hmk.symm p hCol)
      ((hNf_small k).mono (hLocBall_sub_N k j))
  let S1 : SwarmTorusStage1NeckHandoff Qv hLift := {
    δ := δ
    B := B
    ρ := ρ
    t := t
    torus_disj_foreign_base := fun k l hkl =>
      (hNf_pw hkl).mono (iUnion_subset (hTor_sub_N k)) (B.swarmRetainedBase_sub ρ l)
    torus_pw_cross := fun k l hkl =>
      (hNf_pw hkl).mono (iUnion_subset (hTor_sub_N k)) (iUnion_subset (hTor_sub_N l))
    torus_own_collar := fun k j => by
      refine Set.disjoint_left.mpr ?_
      rintro y hy hCol
      rcases (L k j).htor_sub hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p (hPunc_lt_one k j p hp) hCol
    torus_foreign_collar := fun k l hkl j => by
      refine Set.disjoint_left.mpr ?_
      rintro y hy hCol
      rcases (L k j).htor_sub hy with ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).2 l hkl p hCol
    torus_small := fun k j => (hNf_small k).mono (hTor_sub_N k j)
    kind := kind
    localFill_pw := fun k₁ j₁ k₂ j₂ hne => by
      dsimp only [kind]
      by_cases hk : k₁ = k₂
      · subst hk
        have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
        exact (hBall_pw k₁ hj).mono
          (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le)))
          (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le)))
      · exact (hNf_pw hk).mono (hLocBall_sub_N k₁ j₁) (hLocBall_sub_N k₂ j₂)
    localFill_disj_foreign_stage1 := fun k l hkl j => by
      dsimp only [kind]
      exact (hNf_pw hkl).mono (hLocBall_sub_N k j)
        (union_subset (B.swarmRetainedBase_sub ρ l) (iUnion_subset (hTor_sub_N l))) }
  refine ⟨G_germ, S1, hρ_bound_k, fun k => ?_, fun l j => ?_, fun l j => ?_, fun k j => trivial⟩
  · exact (hNbDual k (ρ k).1 (ρ k).2.1 (hρ_nb_k k)).2.mono_left (Set.image_mono (Set.image_subset_range _ _))
  · exact (hPuncAvoid l (ρ l).1 (ρ l).2.1 (hρ_punc_k l) j).mono_left (L l j).htor_sub
  · have hsub : (B.base l).F (ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (C l).u j‖ < (δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
        (B.base l).F (ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (C l).u j‖ ≤ (δ l).1 j}) :=
      Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
    exact ⟨(hPuncAvoid l (ρ l).1 (ρ l).2.1 (hρ_punc_k l) j).mono_left hsub,
      (hPuncAvoid l (ρ l).1 (ρ l).2.1 (hρ_punc_k l) j).mono_left hsub⟩

/-- **Unconditional Clean-Whitney Full Closure of `P1AStage4TorusAttachments_v4_canon`**:
For ANY `Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P` +
`hLift : SwarmCliffordModelLiftEq Qv` whose Whitney cores are embedded and pairwise disjoint
(`∀ k, Qv.Q.whitneyBad k = ∅`), inhabits the **EXACT** existential conclusion of
`P1AStage4TorusAttachments_v4_canon` (with ZERO embeddedness hypotheses on `Qv.capSmooth`!) by wiring
directly into AGY #18 (`swarm_guide_stage2_of_embedded_subcaps` + `swarm_guide_stage2_and_pieceControl`)
and AGY #26 (`swarm_v4_discharge_hGeom_of_dualObstacleAll`)! -/
theorem swarm_directV4_torus_of_cleanWhitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (hClean : ∀ k : Qv.Q.S.κ, Qv.Q.whitneyBad k = ∅) :
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ)
      (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
        Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  obtain ⟨G_germ, S1, hThin, hBase, hTorDual, hEnvDual, hAllLocal⟩ :=
    swarm_directV4_stage1NeckHandoff_of_cleanWhitney Qv hLift hClean
  obtain ⟨S2, hG_eq, hSubA, hSubB⟩ := swarm_guide_stage2_of_embedded_subcaps S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill)
    (fun k j => by
      have h := hAllLocal k j
      cases hk : S1.kind k j <;> simp [hk] at h ⊢)
    (fun k j m => by
      have h := hAllLocal k j
      cases hk : S1.kind k j <;> simp [hk] at h ⊢)
    (fun k₁ j₁ k₂ j₂ => by
      have h1 := hAllLocal k₁ j₁
      have h2 := hAllLocal k₂ j₂
      cases hk1 : S1.kind k₁ j₁ <;> cases hk2 : S1.kind k₂ j₂ <;> simp [hk1, hk2] at h1 h2 ⊢)
    (fun k₁ j₁ k₂ j₂ => by
      have h1 := hAllLocal k₁ j₁
      have h2 := hAllLocal k₂ j₂
      cases hk1 : S1.kind k₁ j₁ <;> cases hk2 : S1.kind k₂ j₂ <;> simp [hk1, hk2] at h1 h2 ⊢)
  obtain ⟨A, hA_eq, hB_eq, _, _, ⟨hPieces⟩, hTight⟩ := swarm_guide_stage2_and_pieceControl S1 S2
  have hFresh := swarm_v4_discharge_hGeom_of_dualObstacleAll Qv G_germ S1.B S1.ρ S1.t A hPieces
    hThin hBase hTorDual
    (fun l j => by rw [hA_eq]; exact (hEnvDual l (j.cast (hG_eq l))).1.mono_left (hSubA l j))
    (fun l j => by rw [hB_eq]; exact (hEnvDual l (j.cast (hG_eq l))).2.mono_left (hSubB l j))
    (fun k => by
      simp only [SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
      exact (hTight k).mono (stage4_grope_carrier_subset_body_union_openCaps _))
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

end CleanWhitneyClosure

/-! ## Section 3: Unconditional Global Puncture Pairing & Kept/Tubed Partition -/

section GlobalPuncturePairing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The closed-disc point `ClosedD2` corresponding to puncture `(k, j)`. -/
def swarmDirectV4PuncPt
    (Qv : P1APreparedStage3Output_v4 η P)
    (a : Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) : ClosedD2 :=
  ⟨(Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral a.1).u a.2, by
    rw [mem_closedBall_zero_iff]
    have h1 := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral a.1).half a.2
    have h2 := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral a.1).radiusMax_pos a.2
    linarith⟩

/-- Complete global puncture partition for ANY `Qv : P1APreparedStage3Output_v4 η P` (arbitrary
Whitney self- and cross-intersections): classifies every puncture into `isKept` (dummy or kept side
of a double-point pair) vs `isTubed` (other side, with unique kept partner and finite target fiber
per label `l`). -/
structure SwarmDirectV4PuncturePlan (Qv : P1APreparedStage3Output_v4 η P) where
  isBad : (Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) → Prop
  isKept : (Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) → Prop
  isTubed : (Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) → Prop
  partition : ∀ a, (isKept a ∨ isTubed a) ∧ ¬ (isKept a ∧ isTubed a)
  tubed_isBad : ∀ a, isTubed a → isBad a
  partner : ∀ a, isBad a → (Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g)
  partner_isBad : ∀ a (ha : isBad a), isBad (partner a ha)
  partner_ne : ∀ a (ha : isBad a), partner a ha ≠ a
  partner_invol : ∀ a (ha : isBad a), partner (partner a ha) (partner_isBad a ha) = a
  partner_hit : ∀ a (ha : isBad a),
    (Qv.Q.S.whitney a.1).core (swarmDirectV4PuncPt Qv a) =
      (Qv.Q.S.whitney (partner a ha).1).core (swarmDirectV4PuncPt Qv (partner a ha))
  partner_unique : ∀ a (ha : isBad a) (l : Qv.Q.S.κ) (y : ClosedD2),
    (a.1, swarmDirectV4PuncPt Qv a) ≠ (l, y) →
    (Qv.Q.S.whitney a.1).core (swarmDirectV4PuncPt Qv a) = (Qv.Q.S.whitney l).core y →
    (l, y) = ((partner a ha).1, swarmDirectV4PuncPt Qv (partner a ha))
  tubed_partner_kept : ∀ a (ha : isTubed a), isKept (partner a (tubed_isBad a ha))
  kept_partner_tubed : ∀ a (ha : isBad a), isKept a → isTubed (partner a ha)
  not_isBad_unique : ∀ a, ¬ isBad a → ∀ (l : Qv.Q.S.κ) (y : ClosedD2),
    (Qv.Q.S.whitney a.1).core (swarmDirectV4PuncPt Qv a) = (Qv.Q.S.whitney l).core y →
    (l, y) = (a.1, swarmDirectV4PuncPt Qv a)

/-- For every target label `l`, only finitely many tubed punctures target `l` (injecting into `Fin (C l).g`)! -/
theorem SwarmDirectV4PuncturePlan.tubed_fiber_finite
    {Qv : P1APreparedStage3Output_v4 η P} (plan : SwarmDirectV4PuncturePlan Qv)
    (l : Qv.Q.S.κ) :
    {a : Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g |
      ∃ ha : plan.isTubed a, (plan.partner a (plan.tubed_isBad a ha)).1 = l}.Finite := by
  classical
  let S := {a : Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g |
      ∃ ha : plan.isTubed a, (plan.partner a (plan.tubed_isBad a ha)).1 = l}
  let f : S → Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g := fun x =>
    let ha : plan.isTubed x.1 := x.2.choose
    let hl : (plan.partner x.1 (plan.tubed_isBad x.1 ha)).1 = l := x.2.choose_spec
    hl ▸ (plan.partner x.1 (plan.tubed_isBad x.1 ha)).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hax : plan.isTubed x.1 := x.2.choose
    have hlx : (plan.partner x.1 (plan.tubed_isBad x.1 hax)).1 = l := x.2.choose_spec
    have hay : plan.isTubed y.1 := y.2.choose
    have hly : (plan.partner y.1 (plan.tubed_isBad y.1 hay)).1 = l := y.2.choose_spec
    have hpeq : plan.partner x.1 (plan.tubed_isBad x.1 hax) =
        plan.partner y.1 (plan.tubed_isBad y.1 hay) := by
      refine Sigma.ext (hlx.trans hly.symm) ?_
      have h1 : HEq (hlx ▸ (plan.partner x.1 (plan.tubed_isBad x.1 hax)).2 :
          Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g)
          (plan.partner x.1 (plan.tubed_isBad x.1 hax)).2 :=
        directV4_eqRec_heq (P := fun m => Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral m).g) hlx _
      have h2 : HEq (hly ▸ (plan.partner y.1 (plan.tubed_isBad y.1 hay)).2 :
          Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g)
          (plan.partner y.1 (plan.tubed_isBad y.1 hay)).2 :=
        directV4_eqRec_heq (P := fun m => Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral m).g) hly _
      exact h1.symm.trans ((heq_of_eq hxy).trans h2)
    apply Subtype.ext
    have hix := plan.partner_invol x.1 (plan.tubed_isBad x.1 hax)
    have hiy := plan.partner_invol y.1 (plan.tubed_isBad y.1 hay)
    rw [← hix, ← hiy]
    have hsub : (⟨plan.partner x.1 (plan.tubed_isBad x.1 hax),
        plan.partner_isBad x.1 (plan.tubed_isBad x.1 hax)⟩ : {q // plan.isBad q}) =
        ⟨plan.partner y.1 (plan.tubed_isBad y.1 hay),
        plan.partner_isBad y.1 (plan.tubed_isBad y.1 hay)⟩ := Subtype.ext hpeq
    exact congrArg (fun p : {q // plan.isBad q} => plan.partner p.1 p.2) hsub
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

/-- **Unconditional Existence of `SwarmDirectV4PuncturePlan`** for ANY `Qv : P1APreparedStage3Output_v4 η P`! -/
theorem exists_swarmDirectV4PuncturePlan
    (Qv : P1APreparedStage3Output_v4 η P) :
    Nonempty (SwarmDirectV4PuncturePlan Qv) := by
  classical
  let Idx := Σ k : Qv.Q.S.κ, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g
  let isBad : Idx → Prop := fun a => swarmDirectV4PuncPt Qv a ∈ Qv.Q.whitneyBad a.1
  have hu_inj (k : Qv.Q.S.κ) : Function.Injective (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u := by
    intro i j hij
    by_contra hne
    have hgap := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).gap hne
    have hpi := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax_pos i
    have hpj := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax_pos j
    have hij' : (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u i =
        (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j := hij
    simp only [hij', sub_self, norm_zero] at hgap
    linarith
  have hPartnerEx (a : Idx) (ha : isBad a) :
      ∃ b : Idx, b ≠ a ∧
        (Qv.Q.S.whitney a.1).core (swarmDirectV4PuncPt Qv a) =
          (Qv.Q.S.whitney b.1).core (swarmDirectV4PuncPt Qv b) := by
    rcases ha with ⟨l, y, hne, hEq⟩
    have hy_bad : y ∈ Qv.Q.whitneyBad l :=
      ⟨a.1, swarmDirectV4PuncPt Qv a, fun h => hne h.symm, hEq.symm⟩
    obtain ⟨j', hj'⟩ := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).hits y hy_bad
    have hy_eq : swarmDirectV4PuncPt Qv ⟨l, j'⟩ = y := Subtype.ext hj'
    refine ⟨⟨l, j'⟩, ?_, by rwa [hy_eq]⟩
    intro hba
    apply hne
    have hl : l = a.1 := congrArg Sigma.fst hba
    subst hl
    have hj : j' = a.2 := eq_of_heq (Sigma.mk.inj hba).2
    subst hj
    exact Prod.ext rfl (by simpa using hy_eq)
  let partner (a : Idx) (ha : isBad a) : Idx := Classical.choose (hPartnerEx a ha)
  have hP_ne (a : Idx) (ha : isBad a) : partner a ha ≠ a := (Classical.choose_spec (hPartnerEx a ha)).1
  have hP_hit (a : Idx) (ha : isBad a) :
      (Qv.Q.S.whitney a.1).core (swarmDirectV4PuncPt Qv a) =
        (Qv.Q.S.whitney (partner a ha).1).core (swarmDirectV4PuncPt Qv (partner a ha)) :=
    (Classical.choose_spec (hPartnerEx a ha)).2
  have hPt_ne (a b : Idx) (hab : a ≠ b) :
      (a.1, swarmDirectV4PuncPt Qv a) ≠ (b.1, swarmDirectV4PuncPt Qv b) := by
    intro h
    have hk : a.1 = b.1 := congrArg Prod.fst h
    cases a with | mk k₁ j₁ =>
    cases b with | mk k₂ j₂ =>
    dsimp only at hk; subst hk
    have hu : (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k₁).u j₁ =
        (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k₁).u j₂ :=
      congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) h
    exact hab (congrArg (Sigma.mk k₁) (hu_inj k₁ hu))
  have hP_bad (a : Idx) (ha : isBad a) : isBad (partner a ha) :=
    ⟨a.1, swarmDirectV4PuncPt Qv a, hPt_ne (partner a ha) a (hP_ne a ha), (hP_hit a ha).symm⟩
  have hP_uniq (a : Idx) (ha : isBad a) (l : Qv.Q.S.κ) (y : ClosedD2)
      (hne : (a.1, swarmDirectV4PuncPt Qv a) ≠ (l, y))
      (hEq : (Qv.Q.S.whitney a.1).core (swarmDirectV4PuncPt Qv a) = (Qv.Q.S.whitney l).core y) :
      (l, y) = ((partner a ha).1, swarmDirectV4PuncPt Qv (partner a ha)) := by
    by_contra hne2
    exact Qv.crossGeneric_v4.2 a.1 (partner a ha).1 l
      (swarmDirectV4PuncPt Qv a) (swarmDirectV4PuncPt Qv (partner a ha)) y
      (hPt_ne a (partner a ha) (hP_ne a ha).symm) hne (fun h => hne2 h.symm)
      (hP_hit a ha) hEq
  have hP_invol (a : Idx) (ha : isBad a) : partner (partner a ha) (hP_bad a ha) = a := by
    have h1 := hP_uniq (partner a ha) (hP_bad a ha) a.1 (swarmDirectV4PuncPt Qv a)
      (hPt_ne (partner a ha) a (hP_ne a ha)) (hP_hit a ha).symm
    by_contra hne
    exact hPt_ne a (partner (partner a ha) (hP_bad a ha)) (Ne.symm hne) h1
  let isKept : Idx → Prop := fun a =>
    if ha : isBad a then WellOrderingRel a (partner a ha) else True
  let isTubed : Idx → Prop := fun a => ¬ isKept a
  refine ⟨{
    isBad := isBad
    isKept := isKept
    isTubed := isTubed
    partition := fun a => ⟨em (isKept a), fun ⟨h1, h2⟩ => h2 h1⟩
    tubed_isBad := fun a ha => by
      by_contra hnb
      exact ha (by simp only [isKept, dite_eq_right hnb])
    partner := partner
    partner_isBad := hP_bad
    partner_ne := hP_ne
    partner_invol := hP_invol
    partner_hit := hP_hit
    partner_unique := hP_uniq
    tubed_partner_kept := fun a ha => by
      have hbad : isBad a := by
        by_contra hnb; exact ha (by simp only [isKept, dite_eq_right hnb])
      have hnot : ¬ WellOrderingRel a (partner a hbad) := by
        simpa only [isTubed, isKept, dite_eq_left hbad] using ha
      simp only [isKept, dite_eq_left (hP_bad a hbad), hP_invol a hbad]
      rcases (@trichotomous Idx WellOrderingRel _ a (partner a hbad)) with hlt | heq | hgt
      · exact (hnot hlt).elim
      · exact ((hP_ne a hbad) heq.symm).elim
      · exact hgt
    kept_partner_tubed := fun a ha hkept => by
      have hlt : WellOrderingRel a (partner a ha) := by
        simpa only [isKept, dite_eq_left ha] using hkept
      intro hk2
      have hgt : WellOrderingRel (partner a ha) a := by
        simpa only [isKept, dite_eq_left (hP_bad a ha), hP_invol a ha] using hk2
      exact (@asymm Idx WellOrderingRel _ _ _ hlt hgt)
    not_isBad_unique := fun a hnb l y hEq => by
      by_contra hne
      exact hnb ⟨l, y, fun h => hne h.symm, hEq⟩ }⟩

end GlobalPuncturePairing

/-! ## Section 4: Exact Model-Quarter Transverse Hit Localization for `swarmLiftParTorus` -/

section ModelWhitneyQuarterHit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Unconditional proof that `Qv.Q.q l` lies in `interior (Qv.swarmClosedTorusCarrier l)`,
using `swarmLiftParTorus` at `α = 0`! -/
theorem swarm_directV4_q_mem_interior_closedTorusCarrier
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv) (l : Qv.Q.S.κ) :
    Qv.Q.q l ∈ interior (Qv.swarmClosedTorusCarrier l) := by
  let T0 := swarmLiftParTorus Qv hLift l false
    (by norm_num : |(0 : ℝ)| ≤ 1 / 16)
    (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num : (1 / 64 : ℝ) ≤ 1 / 32)
  let U0 : Set Euc4 := torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvV z‖ < 1}
  have hU0_open : IsOpen U0 :=
    (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.norm).isOpen_inter_preimage
      isOpen_torusThickOpenDom (isOpen_lt continuous_id continuous_const)
  have hU0_sub_full : U0 ⊆ swarmFullThickTorus4D := by
    intro z ⟨hzDom, hzv⟩
    have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hzDom.1]
    have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hzDom.2.2.1]
    have hθ : ‖torusThickInvTheta z‖ = 1 := by
      unfold torusThickInvTheta
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
    have hφ : ‖torusThickInvPhi z‖ = 1 := by
      unfold torusThickInvPhi
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
    have hrec : z = torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) := by
      unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
      have hc1 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) = ‖(euc4ToEuc2Prod z).1‖ := by ring
      have hc2 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) = ‖(euc4ToEuc2Prod z).2‖ := by ring
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, hc2,
        smul_smul, mul_inv_cancel₀ hn1.ne', mul_inv_cancel₀ hn2.ne', one_smul]
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    exact ⟨torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z, hθ, hφ, hzv.le, hrec⟩
  have hOpen_img : IsOpen (T0.torusMap '' U0) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv T0.htor_open T0.htor_cd T0.htor_bij hU0_open
      (hU0_sub_full.trans T0.htor_dom_full)
  have hImg_sub : T0.torusMap '' U0 ⊆ Qv.swarmClosedTorusCarrier l :=
    (Set.image_mono hU0_sub_full).trans T0.subset_body_union_puncture
  have hz0_U0 : torusThickMap torusBaseE0 torusBaseE0 0 ∈ U0 := by
    obtain ⟨_, _, h3, hdom⟩ := torusThickInv_leftInverse_open (v := (0 : Euc 2))
      norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)
    refine ⟨hdom, ?_⟩
    change ‖torusThickInvV (torusThickMap torusBaseE0 torusBaseE0 0)‖ < 1
    rw [h3, norm_zero]; norm_num
  have hq_eq : T0.torusMap (torusThickMap torusBaseE0 torusBaseE0 0) = Qv.Q.q l := by
    rw [T0.puncture_center_eq]
    obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l
    rw [hq_cl]
    congr 1; ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
  exact mem_interior.mpr ⟨T0.torusMap '' U0, hImg_sub, hOpen_img,
    ⟨torusThickMap torusBaseE0 torusBaseE0 0, hz0_U0, hq_eq⟩⟩

/-- Linear projection `Euc4 →L[ℝ] Euc 2` extracting coordinates `(0, 2)` (the `ModelWhitneyQuarter` plane). -/
def directV4Proj02 : Euc4 →L[ℝ] Euc 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight euc2E0 +
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight euc2E1

private lemma directV4Proj02_apply (z : Euc4) :
    directV4Proj02 z = WithLp.toLp 2 ![z 0, z 2] := by
  ext i; fin_cases i <;> simp [directV4Proj02, euc2E0, euc2E1]

/-- **Exact Model-Quarter Local Diffeomorphism & Transverse Parallel-Torus Hits**:
For EVERY `Qv`, `hLift`, and `l : Qv.Q.S.κ`, there exists `α_max ∈ (0, 1/200]` such that for EVERY
`α ∈ (0, α_max]`, there is a unique parameter `z_l(α) ∈ ClosedD2` near `x_l` (`‖z_l(α)‖ < bandStart l`,
avoiding `x_l` and all `(C l).u j`, and injective in `α`) whose Whitney core point equals the exact
puncture center of `swarmLiftParTorus Qv hLift l sgn α ρ`! -/
theorem swarm_directV4_whitney_hits_parTorus
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv) (l : Qv.Q.S.κ) :
    let C_punc := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l
    ∃ (x_l : ClosedD2) (α_max : ℝ) (z_of : ℝ → ClosedD2),
      (Qv.Q.S.whitney l).core x_l = Qv.Q.q l ∧
      0 < ‖(x_l : Euc 2)‖ ∧ ‖(x_l : Euc 2)‖ < Qv.Q.bandStart l ∧
      0 < α_max ∧ α_max ≤ 1 / 200 ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α_max,
        ‖(z_of α : Euc 2)‖ < Qv.Q.bandStart l ∧
        z_of α ≠ x_l ∧
        (∀ j : Fin C_punc.g, C_punc.radiusMax j < ‖(z_of α : Euc 2) - C_punc.u j‖) ∧
        (Qv.Q.S.whitney l).core (z_of α) =
          (Qv.Q.cornerChart l).chart.scaledEmbed
            (WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0])) ∧
      Set.InjOn z_of (Set.Ioc (0 : ℝ) α_max) := by
  classical
  let C_punc := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l
  let W := Qv.Q.S.whitney l
  let ch := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * ch.scale < ch.radius := (Qv.Q.cornerChart l).scale_four
  obtain ⟨x_l, hx_eq, hx_pos, hx_band, hx_uniq⟩ := Qv.Q.private_hit_room l
  obtain ⟨x_tr, hx_tr_eq, hq_cl, htr_cl⟩ := Qv.Q.body_transverse l
  have hx_eq_tr : x_tr = x_l := by
    have h := hx_uniq l x_tr hx_tr_eq
    exact congrArg Prod.snd h
  subst x_tr
  -- Scaled chart coordinates `ψ : Euc 2 → Euc 4` of `discCoreMap4D W`:
  let toScaled : Euc4 → Euc4 := fun w => ch.scale⁻¹ • (w - ch.center)
  have htoScaled_cd : ContDiff ℝ ∞ toScaled :=
    (contDiff_id.sub contDiff_const).const_smul ch.scale⁻¹
  let ψ : Euc 2 → Euc4 := fun u => toScaled (ch.e (discCoreMap4D W u))
  have hq_mem_src : Qv.Q.q l ∈ ch.e.source := by
    rw [hq_cl]
    have hc_mem : ch.scaledAffine (DiffTop.cliffordParam 1 (0, 0)) ∈ Metric.closedBall ch.center ch.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      have hle4 : ‖DiffTop.cliffordParam 1 (0, 0)‖ ≤ 4 := by
        nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      nlinarith [ch.scale_pos]
    exact ch.e.map_target (ch.closedBall_subset_target hc_mem)
  have hCore_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) :=
    W.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hCore_xl : discCoreMap4D W x_l.1 = Qv.Q.q l := by
    change W.extMap (euc2ProdToEuc4 (x_l.1, 0)) = Qv.Q.q l
    exact (W.extMap_eq (x_l, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hx_eq
  have hψ_cd : ContDiffAt ℝ ∞ ψ x_l.1 :=
    htoScaled_cd.contDiffAt.comp x_l.1
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
          (ch.e.open_source.mem_nhds (hCore_xl ▸ hq_mem_src))).comp x_l.1 hCore_cd.contMDiffAt))
  -- On a small open ball around `x_l.1`, `discCoreMap4D W u` stays inside `interior (swarmClosedTorusCarrier l)`,
  -- hence `ψ u ∈ ModelWhitneyQuarter` (so `(ψ u) 1 = 0` and `(ψ u) 3 = 0`)!
  have hInt_mem : Qv.Q.q l ∈ interior (Qv.swarmClosedTorusCarrier l) :=
    swarm_directV4_q_mem_interior_closedTorusCarrier Qv hLift l
  have hPunc_gap (j : Fin C_punc.g) : C_punc.radiusMax j < ‖(x_l : Euc 2) - C_punc.u j‖ :=
    C_punc.private_hit_clear x_l hx_eq j
  let U_good : Set (Euc 2) :=
    ball (0 : Euc 2) (Qv.Q.bandStart l) ∩
      (discCoreMap4D W ⁻¹' (interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source)) ∩
      ⋂ j : Fin C_punc.g, {u : Euc 2 | C_punc.radiusMax j < ‖u - C_punc.u j‖}
  have hUgood_open : IsOpen U_good :=
    (Metric.isOpen_ball.inter ((isOpen_interior.inter ch.e.open_source).preimage hCore_cd.continuous)).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have hxl_Ugood : x_l.1 ∈ U_good :=
    ⟨⟨mem_ball_zero_iff.mpr hx_band, by
        change discCoreMap4D W x_l.1 ∈ interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source
        rw [hCore_xl]; exact ⟨hInt_mem, hq_mem_src⟩⟩,
      mem_iInter.mpr hPunc_gap⟩
  have hψ_on_Ugood : ∀ u ∈ U_good,
      ψ u ∈ DiffTop.ModelWhitneyQuarter ∧ ψ u ∈ Metric.closedBall (0 : Euc4) 4 ∧
      ch.scaledEmbed (ψ u) = discCoreMap4D W u := by
    intro u hu
    have hu_band : ‖u‖ < 1 := (mem_ball_zero_iff.mp hu.1.1).trans ((Qv.Q.bandStart_lt_half l).trans (by norm_num))
    let u_d : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_band.le⟩
    have hcore_u : W.core u_d = discCoreMap4D W u :=
      (W.extMap_eq (u_d, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hmem_bp : discCoreMap4D W u ∈ Set.range W.core ∩ Qv.swarmClosedTorusCarrier l :=
      ⟨⟨u_d, hcore_u⟩, interior_subset hu.1.2.1⟩
    rcases Qv.body_own_whitney_model l hmem_bp with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
    have hw_tgt : ch.scaledAffine w ∈ ch.e.target := by
      apply ch.closedBall_subset_target
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
      have hw4' : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.mp hw4
      nlinarith [ch.scale_pos]
    have hψ_eq_w : ψ u = w := by
      dsimp only [ψ, toScaled]
      rw [← hEq, SmoothChart4D.scaledEmbed, ch.e.right_inv hw_tgt, SmoothChart4D.scaledAffine,
        add_sub_cancel_left, inv_smul_smul₀ ch.scale_pos.ne']
    rw [hψ_eq_w]
    exact ⟨hwQ, hw4, hEq⟩
  -- Define `π := directV4Proj02 ∘ ψ : Euc 2 → Euc 2` and show `fderiv ℝ π x_l.1` is bijective!
  let π : Euc 2 → Euc 2 := fun u => directV4Proj02 (ψ u)
  have hπ_cd : ContDiffAt ℝ ∞ π x_l.1 := directV4Proj02.contDiff.contDiffAt.comp x_l.1 hψ_cd
  have hψ_xl : ψ x_l.1 = DiffTop.cliffordParam 1 (0, 0) := by
    have h1 := (hψ_on_Ugood x_l.1 hxl_Ugood).2.2
    rw [hCore_xl, hq_cl] at h1
    have hc4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    exact ch.scaledEmbed_injOn hR4.le (hψ_on_Ugood x_l.1 hxl_Ugood).2.1 hc4 h1
  have hπ_xl : π x_l.1 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    dsimp only [π]; rw [hψ_xl, directV4Proj02_apply]
    ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
  -- Compute `fderiv ℝ π x_l.1` bijectivity from `htr_cl`!
  have hπ_bij : Function.Bijective (fderiv ℝ π x_l.1) := by
    let β : Euc 2 → M := fun v => ch.scaledEmbed (DiffTop.cliffordParam 1 (v 0, v 1))
    have hβ0 : β 0 = Qv.Q.q l := by
      change ch.scaledEmbed (DiffTop.cliffordParam 1 ((0 : Euc 2) 0, (0 : Euc 2) 1)) = Qv.Q.q l
      simp only [PiLp.zero_apply]
      exact hq_cl.symm
    have hcl_cd : ContDiff ℝ ∞ (fun v : Euc 2 => DiffTop.cliffordParam 1 (v 0, v 1)) := by
      have hEq : (fun v : Euc 2 => DiffTop.cliffordParam 1 (v 0, v 1)) =
          fun v => euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos (v 0), Real.sin (v 0)],
            WithLp.toLp 2 ![Real.cos (v 1), Real.sin (v 1)]) := by
        funext v; ext i; fin_cases i <;> simp [DiffTop.cliffordParam, euc2ProdToEuc4]
      rw [hEq]
      have hpair : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) := by
        have hE : (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) =
            fun p => p.1 • euc2E0 + p.2 • euc2E1 := by
          funext p; ext i; fin_cases i <;> simp [euc2E0, euc2E1]
        rw [hE]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
      exact euc2ProdToEuc4CLM.contDiff.comp
        ((hpair.comp ((Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))).prodMk
         (hpair.comp ((Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).prodMk
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))))
    have h0_tgt : ch.center + ch.scale • DiffTop.cliffordParam 1 ((0 : Euc 2) 0, (0 : Euc 2) 1) ∈ ch.e.target := by
      apply ch.closedBall_subset_target
      simp only [PiLp.zero_apply]
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ch.scale_pos.le]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      have hle4 : ‖DiffTop.cliffordParam 1 (0, 0)‖ ≤ 4 := by
        nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      nlinarith [ch.scale_pos]
    have hβ_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β 0 :=
      ((contMDiffOn_symm_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
        (ch.e.open_target.mem_nhds h0_tgt)).comp (0 : Euc 2)
        ((contDiff_const.add (hcl_cd.const_smul ch.scale)).contMDiff.contMDiffAt)
    have htr_e := (isManifoldTransverseAt_iff_chart hCore_cd.contMDiffAt hβ_cd ch.e_mem_atlas
      (hCore_xl ▸ hq_mem_src) (hβ0 ▸ hq_mem_src)).mp htr_cl (congrArg ch.e (hCore_xl.trans hβ0.symm))
    -- `ch.e ∘ β` near `0` equals `v ↦ ch.center + ch.scale • cliffordParam 1 (v 0, v 1)`!
    have hev_β : (ch.e ∘ β) =ᶠ[𝓝 (0 : Euc 2)]
        (fun v : Euc 2 => ch.center + ch.scale • DiffTop.cliffordParam 1 (v 0, v 1)) := by
      have hcont_c : Continuous (fun v : Euc 2 => ch.center + ch.scale • DiffTop.cliffordParam 1 (v 0, v 1)) :=
        continuous_const.add (hcl_cd.continuous.const_smul ch.scale)
      filter_upwards [hcont_c.continuousAt.preimage_mem_nhds (ch.e.open_target.mem_nhds h0_tgt)] with v hv
      exact ch.e.right_inv hv
    -- Show `directV4Proj02 (fderiv (ch.e ∘ β) 0 v) = 0` for EVERY `v : Euc 2`!
    have hβ_proj0 : ∀ v : Euc 2, directV4Proj02 (fderiv ℝ (ch.e ∘ β) 0 v) = 0 := by
      have hcomp_eq : (directV4Proj02 ∘ (ch.e ∘ β)) =ᶠ[𝓝 (0 : Euc 2)]
          fun v : Euc 2 => WithLp.toLp 2 ![ch.center 0 + ch.scale * Real.cos (v 0),
            ch.center 2 + ch.scale * Real.cos (v 1)] := by
        filter_upwards [hev_β] with v hv
        change directV4Proj02 ((ch.e ∘ β) v) = _
        rw [hv, directV4Proj02_apply]
        ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
      have hcos0 (j : Fin 2) : HasFDerivAt (fun v : Euc 2 => ch.center (if j = 0 then 0 else 2) +
          ch.scale * Real.cos (v j)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
        have h1 : HasDerivAt Real.cos (-Real.sin ((0 : Euc 2) j)) ((0 : Euc 2) j) := Real.hasDerivAt_cos _
        simp only [PiLp.zero_apply, Real.sin_zero, neg_zero] at h1
        have h2 := h1.comp_hasFDerivAt (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
        have h3 := (hasFDerivAt_const (𝕜 := ℝ) (ch.center (if j = 0 then 0 else 2)) (0 : Euc 2)).add
          (h2.const_mul ch.scale)
        have h0 : (0 : Euc 2 →L[ℝ] ℝ) + ch.scale • ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) = 0 := by
          ext w; simp
        rwa [h0] at h3
      have hfd0 : HasFDerivAt (fun v : Euc 2 => WithLp.toLp 2 ![ch.center 0 + ch.scale * Real.cos (v 0),
          ch.center 2 + ch.scale * Real.cos (v 1)]) (0 : Euc 2 →L[ℝ] Euc 2) 0 := by
        have hEq : (fun v : Euc 2 => WithLp.toLp 2 ![ch.center 0 + ch.scale * Real.cos (v 0),
            ch.center 2 + ch.scale * Real.cos (v 1)]) =
            fun v => (ch.center 0 + ch.scale * Real.cos (v 0)) • euc2E0 +
              (ch.center 2 + ch.scale * Real.cos (v 1)) • euc2E1 := by
          funext v; ext i; fin_cases i <;> simp [euc2E0, euc2E1]
        rw [hEq]
        have hA := (hcos0 0).smul_const euc2E0
        have hB := (hcos0 1).smul_const euc2E1
        have hAB := hA.add hB
        have h0 : (0 : Euc 2 →L[ℝ] ℝ).smulRight euc2E0 + (0 : Euc 2 →L[ℝ] ℝ).smulRight euc2E1 = 0 := by
          ext w i; simp
        rwa [h0] at hAB
      have hβ_diff : DifferentiableAt ℝ (ch.e ∘ β) 0 :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
          (ch.e.open_source.mem_nhds (hβ0 ▸ hq_mem_src))).comp 0 hβ_cd)).differentiableAt (by simp)
      have hfd_comp : HasFDerivAt (directV4Proj02 ∘ (ch.e ∘ β))
          (directV4Proj02.comp (fderiv ℝ (ch.e ∘ β) 0)) 0 :=
        directV4Proj02.hasFDerivAt.comp 0 hβ_diff.hasFDerivAt
      have huniq := hfd_comp.unique (hfd0.congr_of_eventuallyEq hcomp_eq)
      intro v
      exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) huniq
    -- Show `fderiv ℝ π x_l.1` is surjective (hence bijective on `Euc 2`)!
    have hsurj : Function.Surjective (fderiv ℝ π x_l.1) := by
      intro w
      let w4 : Euc4 := WithLp.toLp 2 ![ch.scale * w 0, 0, ch.scale * w 1, 0]
      have hmem : w4 ∈ LinearMap.range (fderiv ℝ (ch.e ∘ discCoreMap4D W) x_l.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (ch.e ∘ β) 0).toLinearMap := by rw [htr_e]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, hab⟩
      refine ⟨u, ?_⟩
      have hW_diff : DifferentiableAt ℝ (ch.e ∘ discCoreMap4D W) x_l.1 :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
          (ch.e.open_source.mem_nhds (hCore_xl ▸ hq_mem_src))).comp x_l.1 hCore_cd.contMDiffAt)).differentiableAt (by simp)
      have hψ_fd : HasFDerivAt ψ (ch.scale⁻¹ • fderiv ℝ (ch.e ∘ discCoreMap4D W) x_l.1) x_l.1 :=
        (hW_diff.hasFDerivAt.sub_const ch.center).const_smul ch.scale⁻¹
      have hπ_fd : HasFDerivAt π
          (directV4Proj02.comp (ch.scale⁻¹ • fderiv ℝ (ch.e ∘ discCoreMap4D W) x_l.1)) x_l.1 :=
        directV4Proj02.hasFDerivAt.comp x_l.1 hψ_fd
      rw [hπ_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
      have hproj_hab := congrArg directV4Proj02 hab
      rw [map_add] at hproj_hab
      change directV4Proj02 (fderiv ℝ (ch.e ∘ discCoreMap4D W) x_l.1 u) +
        directV4Proj02 (fderiv ℝ (ch.e ∘ β) 0 v) = directV4Proj02 w4 at hproj_hab
      rw [hβ_proj0 v, add_zero] at hproj_hab
      change ch.scale⁻¹ • directV4Proj02 (fderiv ℝ (ch.e ∘ discCoreMap4D W) x_l.1 u) = w
      rw [hproj_hab, directV4Proj02_apply]
      ext i; fin_cases i <;> simp [w4, inv_mul_cancel_left₀ ch.scale_pos.ne']
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- Apply the Inverse Function Theorem to `π` at `x_l.1`!
  let L_eq : Euc 2 ≃L[ℝ] Euc 2 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ π x_l.1)
      (LinearMap.ker_eq_bot.mpr hπ_bij.1) (LinearMap.range_eq_top.mpr hπ_bij.2)
  have hstrict : HasStrictFDerivAt π (L_eq : Euc 2 →L[ℝ] Euc 2) x_l.1 :=
    (hπ_cd.hasStrictFDerivAt_fderiv (by simp))
  let Φ := hstrict.toOpenPartialHomeomorph π
  have hΦ_src : x_l.1 ∈ Φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hΦ_tgt : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ Φ.target := by
    rw [← hπ_xl]; exact Φ.map_source hΦ_src
  have hV_mem : Φ.symm ⁻¹' U_good ∩ Φ.target ∈ 𝓝 (WithLp.toLp 2 ![(1 : ℝ), 1]) :=
    Filter.inter_mem
      ((Φ.continuousOn_symm.continuousAt (Φ.open_target.mem_nhds hΦ_tgt)).preimage_mem_nhds
        (hUgood_open.mem_nhds (by
          rw [← hπ_xl]
          change Φ.symm (Φ x_l.1) ∈ U_good
          rw [Φ.left_inv hΦ_src]
          exact hxl_Ugood)))
      (Φ.open_target.mem_nhds hΦ_tgt)
  obtain ⟨r_q, hr_q_pos, hr_q_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
  let α_max : ℝ := min (1 / 200) (r_q / 2)
  have hα_pos : 0 < α_max := lt_min (by norm_num) (half_pos hr_q_pos)
  let pt (α : ℝ) : Euc 2 := WithLp.toLp 2 ![1 + Real.sin α / 64, 1 - Real.sin α / 64]
  have hpt_ball : ∀ α ∈ Set.Ioc (0 : ℝ) α_max, pt α ∈ ball (WithLp.toLp 2 ![(1 : ℝ), 1]) r_q := by
    intro α ⟨hα0, hαm⟩
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖pt α - WithLp.toLp 2 ![(1 : ℝ), 1]‖ ^ 2 = 2 * (Real.sin α / 64) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [pt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have hsin : |Real.sin α| ≤ α := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0.le
        (hαm.trans ((min_le_left _ _).trans (by linarith [Real.two_le_pi]))))]
      exact Real.sin_le hα0.le
    have hα_rq : α ≤ r_q / 2 := hαm.trans (min_le_right _ _)
    have hsin_le : |Real.sin α| ≤ r_q / 2 := hsin.trans hα_rq
    have hsq_lt : 2 * (Real.sin α / 64) ^ 2 < r_q ^ 2 := by
      have h1 : (Real.sin α) ^ 2 ≤ (r_q / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin α)]
      nlinarith [sq_pos_of_pos hr_q_pos]
    nlinarith [norm_nonneg (pt α - WithLp.toLp 2 ![(1 : ℝ), 1])]
  let z_of (α : ℝ) : ClosedD2 :=
    if h : α ∈ Set.Ioc (0 : ℝ) α_max then
      ⟨Φ.symm (pt α), mem_closedBall_zero_iff.mpr
        ((mem_ball_zero_iff.mp ((hr_q_sub (hpt_ball α h)).1.1.1)).trans
          ((Qv.Q.bandStart_lt_half l).trans (by norm_num))).le⟩
    else x_l
  refine ⟨x_l, α_max, z_of, hx_eq, hx_pos, hx_band, hα_pos, min_le_left _ _, ?_, ?_⟩
  · intro α hα
    have hmem := hr_q_sub (hpt_ball α hα)
    have hz_val : (z_of α : Euc 2) = Φ.symm (pt α) := by simp only [z_of, dite_eq_left hα]
    have hU : Φ.symm (pt α) ∈ U_good := hmem.1
    have hT : pt α ∈ Φ.target := hmem.2
    have hπ_symm : π (Φ.symm (pt α)) = pt α := Φ.right_inv hT
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1
      (hα.2.trans_lt ((min_le_left _ _).trans_lt (by linarith [Real.two_le_pi])))
    refine ⟨by rw [hz_val]; exact mem_ball_zero_iff.mp hU.1.1, ?_,
      fun j => by rw [hz_val]; exact mem_iInter.mp hU.2 j, ?_⟩
    · intro heq
      have h0 := congrArg (fun u : ClosedD2 => (π u.1) 0) heq
      rw [hz_val, hπ_symm, hπ_xl] at h0
      simp only [pt, Matrix.cons_val_zero] at h0
      linarith
    · have hW_eq : W.core (z_of α) = discCoreMap4D W (Φ.symm (pt α)) := by
        rw [← hz_val]; exact (W.extMap_eq (z_of α, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rw [hW_eq, ← (hψ_on_Ugood _ hU).2.2]
      congr 1
      have hQ := (hψ_on_Ugood _ hU).1
      have h0 : (ψ (Φ.symm (pt α))) 0 = 1 + Real.sin α / 64 := by
        have := congrArg (fun v : Euc 2 => v 0) hπ_symm
        simpa only [π, directV4Proj02_apply, pt, Matrix.cons_val_zero] using this
      have h2 : (ψ (Φ.symm (pt α))) 2 = 1 - Real.sin α / 64 := by
        have := congrArg (fun v : Euc 2 => v 1) hπ_symm
        simpa only [π, directV4Proj02_apply, pt, Matrix.cons_val_one, Matrix.cons_val_zero] using this
      ext i; fin_cases i
      · exact h0
      · exact hQ.2.1
      · exact h2
      · exact hQ.2.2.2
  · intro α₁ hα₁ α₂ hα₂ hEq
    have h1 := congrArg (fun u : ClosedD2 => (π u.1) 0) hEq
    have hz1 : (z_of α₁ : Euc 2) = Φ.symm (pt α₁) := by simp only [z_of, dite_eq_left hα₁]
    have hz2 : (z_of α₂ : Euc 2) = Φ.symm (pt α₂) := by simp only [z_of, dite_eq_left hα₂]
    rw [hz1, hz2] at h1
    change (Φ (Φ.symm (pt α₁))) 0 = (Φ (Φ.symm (pt α₂))) 0 at h1
    rw [Φ.right_inv (hr_q_sub (hpt_ball α₁ hα₁)).2,
      Φ.right_inv (hr_q_sub (hpt_ball α₂ hα₂)).2] at h1
    simp only [pt, Matrix.cons_val_zero] at h1
    have hsin_eq : Real.sin α₁ = Real.sin α₂ := by linarith
    have hI1 : α₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.two_le_pi, hα₁.1],
       hα₁.2.trans ((min_le_left _ _).trans (by linarith [Real.two_le_pi]))⟩
    have hI2 : α₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.two_le_pi, hα₂.1],
       hα₂.2.trans ((min_le_left _ _).trans (by linarith [Real.two_le_pi]))⟩
    exact Real.injOn_sin hI1 hI2 hsin_eq

end ModelWhitneyQuarterHit

#print axioms swarm_directV4_coreFull_inter_own_whitney
#print axioms swarm_directV4_puncture_core_disjoint_dualObstacleAll
#print axioms swarm_directV4_puncture_ball_avoids_dualObstacleAll
#print axioms swarm_directV4_clean_handle_inj_and_regular
#print axioms swarm_directV4_stage1NeckHandoff_of_cleanWhitney
#print axioms swarm_directV4_torus_of_cleanWhitney
#print axioms SwarmDirectV4PuncturePlan.tubed_fiber_finite
#print axioms exists_swarmDirectV4PuncturePlan
#print axioms swarm_directV4_q_mem_interior_closedTorusCarrier
#print axioms swarm_directV4_whitney_hits_parTorus

end Poincare4DModern.Core
