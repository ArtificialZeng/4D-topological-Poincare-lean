import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualHGeom_PreparedGerm

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 3 — Full 5-Field `hGeom` Discharge & Openness/Margin Helpers
(`SwarmTorusFreshDualHGeom_Discharge`)

Discharges ALL FIVE explicit geometric clearance fields of `hGeom` in
`swarm_v4_freshDual_of_selected_germs` (`BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D.lean`)
and provides the exact openness and positive-margin thinning helper lemmas for Stage-1 bases/necks
and Stage-2 bodies/caps:

1. **Dual-Avoiding Separated Base Refinement (`DualAvoidingBase`)**:
   - Proves `thinNormalScale_antitone_r0` and `preparedThinMap_image_subset_of_le_a`: pushing the
     transition band threshold `a` toward `1/2` shrinks the thinned retained-base image inside any
     preselected compact neighborhood `B₀.N k`.
   - Proves `swarm_v4_refine_separatedBaseFamilies_for_duals` and
     `swarm_v4_exists_dual_avoiding_separatedBaseFamilies`: AFTER fixing `G_germ`, for ANY
     puncture-size choice `δ`, constructs `B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` such that
     EVERY admissible `ρ : ∀ k, (B.base k).Thinning` automatically satisfies:
     - `(ρ k).1 ≤ (G_germ k).ρ_bound` (in particular `(ρ k).1 ≤ (G_germ k).L.r_patch`, discharging
       `hGeom` field (i), AND `(ρ k).1 ≤ (G_germ k).ρ_far`, discharging own-base annulus clearance),
     - `Disjoint (B.swarmRetainedBase ρ k) (G_germ k).coreOffPatch`,
     - `∀ m ≠ k, Disjoint (B.swarmRetainedBase ρ k) (G_germ m).coreFull`.
2. **Exact Openness & Positive-Margin Thinning Helpers (`OpennessThinningHelpers`)**:
   - `swarm_v4_normal_thinning_avoids_closed`: general compactness/tube-lemma normal thinning
     avoiding any closed obstacle `Z`.
   - `swarm_v4_simultaneous_thinning_avoids_dualObstacleAll`: simultaneous positive per-piece
     thinning radii for ANY (finite or locally-finite/infinite) family of Stage-1/Stage-2 pieces
     whose 2D cores avoid `swarmV4DualObstacleAll G_germ`.
   - `swarm_v4_modelTorus_thinning_avoids_dualObstacleAll` and
     `swarm_v4_simultaneous_modelTorus_thinning_avoids_dualObstacleAll`: specialized to
     `modelPuncturedTorus4D` / `modelPuncturedTorusCore`.
   - `swarm_v4_cap_thinning_avoids_dualObstacleAll` and
     `swarm_v4_simultaneous_cap_thinning_avoids_dualObstacleAll`: specialized to `CInfFramedDisc`
     Stage-2 caps and parallel subcaps.
   - `swarm_v4_compact_metric_margin_from_dualObstacleAll`: positive metric thickening separation
     from `swarmV4DualObstacleAll G_germ` for any compact piece disjoint from it.
3. **Explicit Field-by-Field Discharge of `hGeom` (i)–(v) (`FieldDischarge`)**:
   - Field (i): thinning width `(ρ k).1 ≤ (G_germ k).L.r_patch` (feeding `swarm_normalized_patch_room`).
   - Field (ii): `swarm_v4_annulus_clear_of_stage12_clear` (combining unconditional own-base
     annulus clearance with the tube-lemma margin `a_extra > 0` for Stage-1 tori and Stage-2 bodies).
   - Field (iii): `swarm_v4_offPatch_clear_of_stage12_clear` (off-patch straightened contraction
     core clearance from `(G k).toEmbeddedCappedGrope4D.bodyCarrier`).
   - Field (iv): `swarm_v4_freshExterior_clear_of_stage12_clear` (full straightened contraction
     core clearance from `swarmFreshExterior`, deriving original obstacle and full-collar clearance
     automatically from `G_germ`).
   - Field (v): `swarm_v4_joint_carrier_small_of_tight_grope` (joint control diameter of
     `(G k).toEmbeddedCappedGrope4D.carrier ∪ (G_germ k).O` via 3-link star-union around `Qv.Q.q k`).
4. **Master Reusable Discharge Theorems (`MasterDischarge`)**:
   - **`swarm_v4_discharge_hGeom_of_stage12_clear`**: discharges all 5 fields of `hGeom` and
     returns `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)` via
     `swarm_v4_freshDual_of_selected_germs`.
   - `swarm_v4_discharge_hGeom_of_dualObstacleAll`: single global-closed-obstacle packaging.
   - `swarm_v4_discharge_hGeom_of_open_avoidance`: open-neighborhood avoidance packaging.
   - `swarm_v4_freshDual_of_stage12_and_tight_from_hLift`: end-to-end packaging directly from
     `(Qv, hLift)` constructing both `G_germ` and the dual-avoiding base family `B`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Monotonicity of `thinNormalScale` & Dual-Avoiding Separated Base Families -/

section DualAvoidingBase

/-- Pushing the transition start radius `r₀` upward toward `1` makes `thinNormalScale ρ r₀ r`
pointwise smaller (for every `ρ ≤ 1` and every `r : ℝ`). -/
lemma thinNormalScale_antitone_r0 {ρ r₀ r₁ : ℝ} (hρ1 : ρ ≤ 1) (hr01 : r₀ ≤ r₁) (hr1 : r₁ < 1)
    (r : ℝ) :
    thinNormalScale ρ r₁ r ≤ thinNormalScale ρ r₀ r := by
  by_cases hr : 1 ≤ r
  · have h0 : thinNormalScale ρ r₀ r = 1 :=
      thinNormalScale_eq_one (hr01.trans_lt hr1) (by linarith)
    have h1 : thinNormalScale ρ r₁ r = 1 :=
      thinNormalScale_eq_one hr1 (by linarith)
    rw [h0, h1]
  · push Not at hr
    unfold thinNormalScale
    have hd0 : 0 < (1 - r₀) / 2 := by linarith
    have hd1 : 0 < (1 - r₁) / 2 := by linarith
    have harg : (r - r₁) / ((1 - r₁) / 2) ≤ (r - r₀) / ((1 - r₀) / 2) := by
      rw [div_le_div_iff₀ hd1 hd0]
      nlinarith
    have hst : Real.smoothTransition ((r - r₁) / ((1 - r₁) / 2)) ≤
        Real.smoothTransition ((r - r₀) / ((1 - r₀) / 2)) :=
      Real.smoothTransition.monotone harg
    have hnonneg : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    nlinarith

/-- Increasing the transition threshold `a` toward `1/2` shrinks the thinned image of any
base-restricted subset of `StandardHandle`. -/
lemma preparedThinMap_image_subset_of_le_a
    {M : Type} {F : Euc4 → M} {ρ a₀ a₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha01 : a₀ ≤ a₁) (ha1 : a₁ < 1 / 2)
    (S : Set ClosedD2) :
    (F ∘ preparedThinMap ρ a₁) '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ S}) ⊆
      (F ∘ preparedThinMap ρ a₀) '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ S}) := by
  rintro _ ⟨_, ⟨p, hpS, rfl⟩, rfl⟩
  let c₁ : ℝ := thinNormalScale ρ (2 * a₁) (2 * ‖(p.1 : Euc 2)‖)
  let c₀ : ℝ := thinNormalScale ρ (2 * a₀) (2 * ‖(p.1 : Euc 2)‖)
  have hc₁_pos : 0 < c₁ := hρ0.trans_le (thinNormalScale_bounds hρ1 _).1
  have hc₀_pos : 0 < c₀ := hρ0.trans_le (thinNormalScale_bounds hρ1 _).1
  have hc₁_le_c₀ : c₁ ≤ c₀ := thinNormalScale_antitone_r0 hρ1 (by linarith) (by linarith) _
  have hrat_pos : 0 ≤ c₁ / c₀ := div_nonneg hc₁_pos.le hc₀_pos.le
  have hrat_le : c₁ / c₀ ≤ 1 := (div_le_one hc₀_pos).mpr hc₁_le_c₀
  let q : StandardHandle := (p.1, ⟨(c₁ / c₀) • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrat_pos]
    exact (mul_le_of_le_one_right hrat_pos (mem_closedBall_zero_iff.mp p.2.2)).trans hrat_le⟩)
  refine ⟨handleToEuc4 q, ⟨q, hpS, rfl⟩, ?_⟩
  simp only [Function.comp_apply, handleToEuc4, preparedThinMap_product_eq_v3]
  congr 2
  dsimp only [q, c₀, c₁]
  rw [smul_smul, mul_div_cancel₀ _ hc₀_pos.ne']

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius} {ε_O : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Compactness lemma on `StandardHandle`: any open set containing `{p | 1/2 ≤ ‖p.1‖}` contains
`{p | a' ≤ ‖p.1‖}` for some `a'` strictly between any given `a₀ < 1/2` and `1/2`. -/
private lemma exists_band_threshold_inside_open
    {U : Set StandardHandle} (hU : IsOpen U)
    (hband : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U)
    {a₀ : ℝ} (ha₀ : a₀ < 1 / 2) :
    ∃ a' : ℝ, a₀ < a' ∧ a' < 1 / 2 ∧ {p : StandardHandle | a' ≤ ‖(p.1 : Euc 2)‖} ⊆ U := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  by_cases hne : (Uᶜ).Nonempty
  · have hC : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨p, hp, hMax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
    have hpLt : ‖(p.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun h => hp (hband h)
    let a' := max ((a₀ + 1 / 2) / 2) ((‖(p.1 : Euc 2)‖ + 1 / 2) / 2)
    refine ⟨a', (by linarith : a₀ < (a₀ + 1 / 2) / 2).trans_le (le_max_left _ _),
      max_lt (by linarith) (by linarith), ?_⟩
    intro q hq
    by_contra hq'
    have hbound : ‖(q.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2)‖ := hMax hq'
    have hsmall : ‖(p.1 : Euc 2)‖ < a' :=
      (by linarith : ‖(p.1 : Euc 2)‖ < (‖(p.1 : Euc 2)‖ + 1 / 2) / 2).trans_le (le_max_right _ _)
    exact (not_le_of_gt hsmall) (hq.trans hbound)
  · refine ⟨(a₀ + 1 / 2) / 2, by linarith, by linarith, ?_⟩
    intro p _
    by_contra h
    exact hne ⟨p, h⟩

/-- For ANY closed set `Z : Set M` disjoint from both the core `Set.range (whitney k).core` and
the protected outer band `(whitney k).framing '' {p | 1/2 ≤ ‖p.1‖}`, and ANY `a₀ < 1/2`, there
exist `a' ∈ (a₀, 1/2)` and `ρ_max ∈ (0, 1]` such that EVERY thinned handle
`((whitney k).extMap ∘ preparedThinMap ρ a) '' Set.range handleToEuc4` with `a ∈ [a', 1/2)` and
`ρ ∈ (0, ρ_max]` is 100% disjoint from `Z`! -/
theorem swarmHGeom_exists_band_and_thin_avoiding_closed
    (Q : P1APreparedStage3Output_piece η P) (k : Q.S.κ)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hCore : Disjoint (Set.range (Q.S.whitney k).core) Z)
    (hBand : Disjoint ((Q.S.whitney k).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z)
    {a₀ : ℝ} (ha₀ : a₀ < 1 / 2) :
    ∃ (a' ρ_max : ℝ), a₀ < a' ∧ a' < 1 / 2 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      ∀ (a : ℝ), a' ≤ a → a < 1 / 2 →
      ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ_max →
        Disjoint (((Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' Set.range handleToEuc4) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let W := Q.S.whitney k
  let U_h : Set StandardHandle := W.framing ⁻¹' Zᶜ
  have hUh_open : IsOpen U_h := hZ_closed.isOpen_compl.preimage W.framing.continuous
  have hBand_sub : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U_h := fun p hp =>
    Set.disjoint_left.mp hBand ⟨p, hp, rfl⟩
  obtain ⟨a', ha₀_lt, ha'_lt, hBand_a'⟩ := exists_band_threshold_inside_open hUh_open hBand_sub ha₀
  -- Tube lemma around `ClosedD2 × {0}` inside `U_h`:
  let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hCore_sub : (Set.univ : Set ClosedD2) ×ˢ ({v0} : Set ClosedD2) ⊆ U_h := by
    rintro ⟨u, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv; subst hv
    exact Set.disjoint_left.mp hCore ⟨u, rfl⟩
  obtain ⟨_, V_t, _, hVt_open, hU_all, hv0_Vt, hUV_t⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hUh_open hCore_sub
  obtain ⟨r_t, hr_t_pos, hB_rt⟩ := Metric.isOpen_iff.mp hVt_open v0 (hv0_Vt (mem_singleton v0))
  let ρ_max : ℝ := min 1 (r_t / 2)
  refine ⟨a', ρ_max, ha₀_lt, ha'_lt, lt_min zero_lt_one (half_pos hr_t_pos), min_le_left _ _, ?_⟩
  intro a ha_ge ha_lt ρ hρ0 hρ_le
  have hρ1 : ρ ≤ 1 := hρ_le.trans (min_le_left _ _)
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ hz
  by_cases hp_ge : a ≤ ‖(p.1 : Euc 2)‖
  · let c : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    have hc0 : 0 ≤ c := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
    have hc1 : c ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨c • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
      exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp p.2.2)).trans hc1⟩)
    have hEq : (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) = W.framing q := by
      simp only [Function.comp_apply, handleToEuc4, preparedThinMap_product_eq_v3]
      exact W.extMap_eq q
    rw [hEq] at hz
    exact hBand_a' (show a' ≤ ‖(q.1 : Euc 2)‖ from ha_ge.trans hp_ge) hz
  · push Not at hp_ge
    let w' : ClosedD2 := ⟨ρ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ1⟩
    have hEq : (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) = W.framing (p.1, w') := by
      change W.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = W.framing (p.1, w')
      rw [preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]
      exact W.extMap_eq (p.1, w')
    rw [hEq] at hz
    have hmem : (p.1, w') ∈ U_h := by
      refine hUV_t ⟨hU_all (mem_univ p.1), hB_rt ?_⟩
      rw [mem_ball, Subtype.dist_eq, dist_zero_right]
      change ‖ρ • p.2.1‖ < r_t
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      have hlt : ρ < r_t := hρ_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_t_pos))
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hlt
    exact hmem hz

/-- **Refinement of ANY Separated Base Family to Avoid Prepared Dual Germs**:
Given ANY existing `B₀ : P1ASeparatedBaseFamilies_piece Qv.Q C δ` and prepared dual germs
`G_germ : ∀ k, SwarmV4PreparedDualGerm Qv k ε_O`, refines `B₀` (keeping the EXACT same pairwise
disjoint compact neighborhoods `B.N = B₀.N`!) to a `B : P1ASeparatedBaseFamilies_piece Qv.Q C δ`
whose EVERY admissible thinning `ρ : ∀ k, (B.base k).Thinning` automatically satisfies:
1. `(ρ k).1 ≤ (G_germ k).ρ_bound` (so `(ρ k).1 ≤ (G_germ k).L.r_patch` AND `(ρ k).1 ≤ (G_germ k).ρ_far`),
2. `Disjoint (B.swarmRetainedBase ρ k) (G_germ k).coreOffPatch`,
3. `∀ m, m ≠ k → Disjoint (B.swarmRetainedBase ρ k) (G_germ m).coreFull`! -/
theorem swarm_v4_refine_separatedBaseFamilies_for_duals
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B₀ : P1ASeparatedBaseFamilies_piece Qv.Q C δ) :
    ∃ B : P1ASeparatedBaseFamilies_piece Qv.Q C δ,
      B.N = B₀.N ∧
      (∀ k, (B.base k).ρmax ≤ (G_germ k).ρ_bound) ∧
      (∀ (ρ : ∀ k, (B.base k).Thinning) (k : Qv.Q.S.κ),
        (ρ k).1 ≤ (G_germ k).ρ_bound ∧
        Disjoint (B.swarmRetainedBase ρ k) (G_germ k).coreOffPatch ∧
        ∀ m : Qv.Q.S.κ, m ≠ k → Disjoint (B.swarmRetainedBase ρ k) (G_germ m).coreFull) := by
  classical
  have hStep (k : Qv.Q.S.κ) :
      ∃ (a' ρ_exc : ℝ), B₀.a k < a' ∧ a' < 1 / 2 ∧ 0 < ρ_exc ∧ ρ_exc ≤ 1 ∧
        ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ_exc →
          Disjoint (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a') '' Set.range handleToEuc4)
            (swarmV4DualObstacleExcept G_germ k) := by
    obtain ⟨a', ρ_exc, ha₀, ha', hρ0, hρ1, hAvoid⟩ :=
      swarmHGeom_exists_band_and_thin_avoiding_closed Qv.Q k
        (isClosed_swarmV4DualObstacleExcept G_germ k)
        (swarmV4DualObstacleExcept_disjoint_whitney_core G_germ k)
        (swarmV4DualObstacleExcept_disjoint_protected_band G_germ k)
        (B₀.a_room k).2
    exact ⟨a', ρ_exc, ha₀, ha', hρ0, hρ1, fun ρ hρ hle => hAvoid a' le_rfl ha' ρ hρ hle⟩
  choose a' ρ_exc ha_gt ha_lt hρ_exc_pos hρ_exc_le hAvoid using hStep
  let R (k : Qv.Q.S.κ) : ℝ := min (B₀.base k).ρmax (min (ρ_exc k) (G_germ k).ρ_bound)
  have hR_pos (k : Qv.Q.S.κ) : 0 < R k :=
    lt_min (B₀.base k).ρmax_pos (lt_min (hρ_exc_pos k) (G_germ k).hρ_bound_pos)
  let base' (k : Qv.Q.S.κ) :=
    (C k).baseFamilyBoundedAt_v3 (δ k) (a' k) ((B₀.a_room k).1.trans (ha_gt k)).le (ha_lt k)
      (R k) (hR_pos k)
  let B : P1ASeparatedBaseFamilies_piece Qv.Q C δ := {
    a := a'
    a_room := fun k => ⟨(B₀.a_room k).1.trans (ha_gt k), ha_lt k⟩
    base := fun k => (base' k).1
    N := B₀.N
    N_compact := B₀.N_compact
    N_separated := B₀.N_separated
    N_lf := B₀.N_lf
    N_clear := B₀.N_clear
    N_small := B₀.N_small
    base_sub := fun k ρ => by
      have hρ_B0 : ρ.1 ≤ (B₀.base k).ρmax :=
        (ρ.2.2.trans (base' k).2).trans (min_le_left _ _)
      let ρ₀ : (B₀.base k).Thinning := ⟨ρ.1, ρ.2.1, hρ_B0⟩
      have hsub := preparedThinMap_image_subset_of_le_a (F := (Qv.Q.S.whitney k).extMap)
        ρ.2.1 (hρ_B0.trans (B₀.base k).ρmax_le) (ha_gt k).le (ha_lt k)
        {u : ClosedD2 | ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(u : Euc 2) - (C k).u j‖}
      exact hsub.trans (B₀.base_sub k ρ₀) }
  refine ⟨B, rfl, fun k => ((base' k).2.trans (min_le_right _ _)).trans (min_le_right _ _), ?_⟩
  intro ρ k
  have hρ_bound : (ρ k).1 ≤ (G_germ k).ρ_bound :=
    (((ρ k).2.2.trans (base' k).2).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ_exc : (ρ k).1 ≤ ρ_exc k :=
    (((ρ k).2.2.trans (base' k).2).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hRet_sub : B.swarmRetainedBase ρ k ⊆
      ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ k).1 (a' k)) '' Set.range handleToEuc4 :=
    Set.image_mono (Set.image_subset_range _ _)
  have hDisj := (hAvoid k (ρ k).1 (ρ k).2.1 hρ_exc).mono_left hRet_sub
  refine ⟨hρ_bound, hDisj.mono_right subset_union_left, fun m hmk => ?_⟩
  exact hDisj.mono_right
    ((subset_iUnion (fun l : {l : Qv.Q.S.κ // l ≠ k} => (G_germ l.1).coreFull) ⟨m, hmk⟩).trans
      subset_union_right)

/-- **Unconditional Existence of Dual-Avoiding Separated Base Families**:
For ANY puncture sizes `δ` chosen AFTER fixing `G_germ`, there exists a separated base family
`B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` whose EVERY admissible thinning `ρ` automatically
discharges the thinning-width bound and both own-off-patch and foreign retained-base clearances! -/
theorem swarm_v4_exists_dual_avoiding_separatedBaseFamilies
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    (δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes) :
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ B : P1ASeparatedBaseFamilies_piece Qv.Q C δ,
      (∀ k, (B.base k).ρmax ≤ (G_germ k).ρ_bound) ∧
      (∀ (ρ : ∀ k, (B.base k).Thinning) (k : Qv.Q.S.κ),
        (ρ k).1 ≤ (G_germ k).ρ_bound ∧
        Disjoint (B.swarmRetainedBase ρ k) (G_germ k).coreOffPatch ∧
        ∀ m : Qv.Q.S.κ, m ≠ k → Disjoint (B.swarmRetainedBase ρ k) (G_germ m).coreFull) := by
  obtain ⟨B₀⟩ := Qv.Q.nonempty_separatedBaseFamilies Qv.crossGeneric Qv.badCentral δ
  obtain ⟨B, _, hmax, hall⟩ := swarm_v4_refine_separatedBaseFamilies_for_duals G_germ B₀
  exact ⟨B, hmax, hall⟩

end DualAvoidingBase

/-! ## Section 2: Openness & Positive-Margin Thinning Helpers for Stage 1 & Stage 2 -/

section OpennessThinningHelpers

variable {M : Type} [MetricSpace M]

/-- **General Normal-Thinning Openness Helper**:
If a continuous framing `f : X × ClosedD2 → M` on a compact base `A : Set X` has its core (`v = 0`)
disjoint from a closed obstacle `Z : Set M`, then there exists a positive thinning radius
`r_thin ∈ (0, 1]` such that the entire thinned region `f '' {p | p.1 ∈ A ∧ ‖p.2‖ ≤ r_thin}` avoids `Z`. -/
theorem swarm_v4_normal_thinning_avoids_closed
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA_cpt : IsCompact A)
    {f : X × ClosedD2 → M} (hf_cont : Continuous f)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hCore : Disjoint ((fun x : X => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) '' A) Z) :
    ∃ r_thin : ℝ, 0 < r_thin ∧ r_thin ≤ 1 ∧
      Disjoint (f '' {p : X × ClosedD2 | p.1 ∈ A ∧ ‖(p.2 : Euc 2)‖ ≤ r_thin}) Z := by
  let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hpre_open : IsOpen (f ⁻¹' Zᶜ) := hZ_closed.isOpen_compl.preimage hf_cont
  have htube : A ×ˢ ({v0} : Set ClosedD2) ⊆ f ⁻¹' Zᶜ := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    rw [mem_singleton_iff] at hv; subst hv
    exact Set.disjoint_left.mp hCore ⟨x, hx, rfl⟩
  obtain ⟨U, V, _, hV_open, hA_U, hv0_V, hUV⟩ :=
    generalized_tube_lemma hA_cpt isCompact_singleton hpre_open htube
  obtain ⟨r, hr_pos, hBr⟩ := Metric.isOpen_iff.mp hV_open v0 (hv0_V (mem_singleton v0))
  let r_thin : ℝ := min 1 (r / 2)
  refine ⟨r_thin, lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, v⟩, ⟨hxA, hv_le⟩, rfl⟩ hz
  have hv_lt : ‖(v : Euc 2)‖ < r :=
    hv_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have hv_ball : v ∈ ball v0 r := by
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    change ‖(v : Euc 2) - 0‖ < r
    rw [sub_zero]
    exact hv_lt
  exact hUV ⟨hA_U hxA, hBr hv_ball⟩ hz

variable [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius} {ε_O : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Simultaneous Positive-Margin Thinning for ANY Family of Stage-1 / Stage-2 Pieces**:
Because `swarmV4DualObstacleAll G_germ` is globally closed (by local finiteness of `coreFull`),
for ANY (finite or locally-finite / infinite) index family `I` of compact-base framings `f i`
whose cores avoid every `(G_germ k).coreFull`, choosing per-piece thinning radii `r_thin i ∈ (0, 1]`
AFTER fixing `G_germ` simultaneously keeps every thinned piece disjoint from ALL `(G_germ k).coreFull`! -/
theorem swarm_v4_simultaneous_thinning_avoids_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    {A : ∀ i, Set (X i)} (hA_cpt : ∀ i, IsCompact (A i))
    {f : ∀ i, X i × ClosedD2 → M} (hf_cont : ∀ i, Continuous (f i))
    (hCore : ∀ i k, Disjoint ((fun x : X i => f i (x, ⟨0, mem_closedBall_self zero_le_one⟩)) '' A i)
      (G_germ k).coreFull) :
    ∃ r_thin : I → ℝ, (∀ i, 0 < r_thin i ∧ r_thin i ≤ 1) ∧
      ∀ i k, Disjoint (f i '' {p : X i × ClosedD2 | p.1 ∈ A i ∧ ‖(p.2 : Euc 2)‖ ≤ r_thin i})
        (G_germ k).coreFull := by
  classical
  have hEach (i : I) : ∃ r_t : ℝ, 0 < r_t ∧ r_t ≤ 1 ∧
      Disjoint (f i '' {p : X i × ClosedD2 | p.1 ∈ A i ∧ ‖(p.2 : Euc 2)‖ ≤ r_t})
        (swarmV4DualObstacleAll G_germ) :=
    swarm_v4_normal_thinning_avoids_closed (hA_cpt i) (hf_cont i)
      (isClosed_swarmV4DualObstacleAll G_germ) (disjoint_iUnion_right.mpr (hCore i))
  choose r_thin hr0 hr1 hDisj using hEach
  exact ⟨r_thin, fun i => ⟨hr0 i, hr1 i⟩, fun i k =>
    (hDisj i).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k)⟩

/-- **Stage-1 Punctured Torus / Neck Thinning Helper**:
If a Stage-1 torus/neck chart `F : Euc4 → M` is continuous on `modelPuncturedTorus4D` and its 2D
core `F '' modelPuncturedTorusCore` avoids every `(G_germ k).coreFull`, then there exists a
positive normal thinning radius `r_tor ∈ (0, 1]` such that the radially thinned model torus
`F '' {torusThickMap θ φ (r_tor • v)}` avoids ALL `(G_germ k).coreFull`! -/
theorem swarm_v4_modelTorus_thinning_avoids_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {F : Euc4 → M} (hF_cont : ContinuousOn F modelPuncturedTorus4D)
    (hCore : ∀ k, Disjoint (F '' modelPuncturedTorusCore) (G_germ k).coreFull) :
    ∃ r_tor : ℝ, 0 < r_tor ∧ r_tor ≤ 1 ∧
      ∀ k, Disjoint
        (F '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 (r_tor • p.2.1)) '' (torusPunctured2D ×ˢ Set.univ)))
        (G_germ k).coreFull := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hT_cpt : IsCompact torusPunctured2D :=
    (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
  let g : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p =>
    torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hg_cont : Continuous g := by
    unfold g torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  let X_sub := {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D}
  have hX_cpt : IsCompact (Set.univ : Set X_sub) := by
    have : CompactSpace X_sub := isCompact_iff_compactSpace.mp hT_cpt
    exact isCompact_univ
  let f : X_sub × ClosedD2 → M := fun p => F (g (p.1.1, p.2))
  have hf_cont : Continuous f :=
    hF_cont.comp_continuous (hg_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun p => ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩, rfl⟩)
  have hCore' : Disjoint ((fun x : X_sub => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) '' Set.univ)
      (swarmV4DualObstacleAll G_germ) := by
    refine (disjoint_iUnion_right.mpr hCore).mono_left ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨torusThickMap x.1.1.1 x.1.2.1 0, ⟨x.1, x.2, rfl⟩, rfl⟩
  obtain ⟨r_tor, hr0, hr1, hDisj⟩ :=
    swarm_v4_normal_thinning_avoids_closed hX_cpt hf_cont (isClosed_swarmV4DualObstacleAll G_germ) hCore'
  refine ⟨r_tor, hr0, hr1, fun k => ?_⟩
  refine (hDisj.mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k)).mono_left ?_
  rintro _ ⟨_, ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩, rfl⟩
  let v' : ClosedD2 := ⟨r_tor • v.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp v.2)).trans hr1⟩
  refine ⟨(⟨q, hq⟩, v'), ⟨trivial, ?_⟩, rfl⟩
  change ‖r_tor • v.1‖ ≤ r_tor
  rw [norm_smul, Real.norm_of_nonneg hr0.le]
  exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp v.2)

/-- Simultaneous Stage-1 torus/neck thinning across any index family `I`. -/
theorem swarm_v4_simultaneous_modelTorus_thinning_avoids_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {I : Type*} {F : I → Euc4 → M} (hF_cont : ∀ i, ContinuousOn (F i) modelPuncturedTorus4D)
    (hCore : ∀ i k, Disjoint (F i '' modelPuncturedTorusCore) (G_germ k).coreFull) :
    ∃ r_tor : I → ℝ, (∀ i, 0 < r_tor i ∧ r_tor i ≤ 1) ∧
      ∀ i k, Disjoint
        (F i '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 (r_tor i • p.2.1)) '' (torusPunctured2D ×ˢ Set.univ)))
        (G_germ k).coreFull := by
  classical
  have hEach (i : I) := swarm_v4_modelTorus_thinning_avoids_dualObstacleAll G_germ (hF_cont i) (hCore i)
  choose r_tor hr0 hr1 hDisj using hEach
  exact ⟨r_tor, fun i => ⟨hr0 i, hr1 i⟩, hDisj⟩

/-- **Stage-2 Cap / Framed-Disc Thinning Helper**:
If a framed disc `C : CInfFramedDisc b` has its core `Set.range C.core` disjoint from every
`(G_germ k).coreFull`, then there exists `r_cap ∈ (0, 1]` such that its thinned framing
`C.framing '' {p | ‖p.2‖ ≤ r_cap}` avoids ALL `(G_germ k).coreFull`! -/
theorem swarm_v4_cap_thinning_avoids_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {K₀ : Set M} {b : FramedDiskBoundary M K₀} (C : CInfFramedDisc b)
    (hCore : ∀ k, Disjoint (Set.range C.core) (G_germ k).coreFull) :
    ∃ r_cap : ℝ, 0 < r_cap ∧ r_cap ≤ 1 ∧
      ∀ k, Disjoint (C.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ r_cap})
        (G_germ k).coreFull := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCore' : Disjoint ((fun x : ClosedD2 => C.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)) '' Set.univ)
      (swarmV4DualObstacleAll G_germ) := by
    refine (disjoint_iUnion_right.mpr hCore).mono_left ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨r_cap, hr0, hr1, hDisj⟩ :=
    swarm_v4_normal_thinning_avoids_closed isCompact_univ C.framing.continuous
      (isClosed_swarmV4DualObstacleAll G_germ) hCore'
  refine ⟨r_cap, hr0, hr1, fun k => ?_⟩
  refine (hDisj.mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k)).mono_left ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, ⟨trivial, hp⟩, rfl⟩

/-- Simultaneous Stage-2 cap/disc thinning across any index family `I`. -/
theorem swarm_v4_simultaneous_cap_thinning_avoids_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {I : Type*} {K₀ : I → Set M} {b : ∀ i, FramedDiskBoundary M (K₀ i)}
    (C : ∀ i, CInfFramedDisc (b i))
    (hCore : ∀ i k, Disjoint (Set.range (C i).core) (G_germ k).coreFull) :
    ∃ r_cap : I → ℝ, (∀ i, 0 < r_cap i ∧ r_cap i ≤ 1) ∧
      ∀ i k, Disjoint ((C i).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ r_cap i})
        (G_germ k).coreFull := by
  classical
  have hEach (i : I) := swarm_v4_cap_thinning_avoids_dualObstacleAll G_germ (C i) (hCore i)
  choose r_cap hr0 hr1 hDisj using hEach
  exact ⟨r_cap, fun i => ⟨hr0 i, hr1 i⟩, hDisj⟩

/-- **Positive Metric Margin Lemma**:
Any compact Stage-1 or Stage-2 piece `S : Set M` disjoint from `swarmV4DualObstacleAll G_germ`
has a strictly positive metric buffer `δ_sep > 0` separating it from ALL straightened contraction
cores simultaneously. -/
theorem swarm_v4_compact_metric_margin_from_dualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O)
    {S : Set M} (hS_cpt : IsCompact S)
    (hDisj : Disjoint S (swarmV4DualObstacleAll G_germ)) :
    ∃ δ_sep : ℝ, 0 < δ_sep ∧ Disjoint (Metric.thickening δ_sep S) (swarmV4DualObstacleAll G_germ) := by
  obtain ⟨δ_sep, hδ_pos, hSub⟩ := hS_cpt.exists_thickening_subset_open
    (isClosed_swarmV4DualObstacleAll G_germ).isOpen_compl (Set.disjoint_left.mp hDisj)
  exact ⟨δ_sep, hδ_pos, Set.disjoint_left.mpr fun z hz => hSub hz⟩

end OpennessThinningHelpers

/-! ## Section 3: Explicit Field-by-Field Discharge of `hGeom` (i)–(v) -/

section FieldDischarge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Exact decomposition of `(G k).toEmbeddedCappedGrope4D.bodyCarrier` into the own retained base,
Stage-1 punctured tori, and Stage-2 A/B higher bodies. -/
lemma swarm_v4_bodyCarrier_decomp
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (k : Qv.Q.S.κ) :
    ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.bodyCarrier =
      B.swarmRetainedBase ρ k ∪
      (⋃ j, (t k).torusMap j '' modelPuncturedTorus4D) ∪
      (⋃ j, ((A k).A j).bodyCarrier) ∪
      (⋃ j, ((A k).B j).bodyCarrier) := by
  rw [SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier]
  change (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage.toThickened.thickening ∪
      (⋃ j, ((A k).A j).bodyCarrier) ∪ (⋃ j, ((A k).B j).bodyCarrier) = _
  rw [B.swarmStage1_eq ρ k (t k)]

/-- Exact inclusion of `(G l).toEmbeddedCappedGrope4D.capsCarrier` into the union of Stage-2
A and B height-1 grope carriers. -/
lemma swarm_v4_capsCarrier_subset_stage2_carriers
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (l : Qv.Q.S.κ) :
    ((A l).grope.toSmoothModelHeight2Grope4D (A l).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.capsCarrier ⊆
      (⋃ j, ((A l).A j).carrier) ∪ (⋃ j, ((A l).B j).carrier) := by
  rw [SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier]
  exact union_subset_union
    (iUnion_mono fun _ => subset_union_right)
    (iUnion_mono fun _ => subset_union_right)

/-- **Discharge of `hGeom` Field (ii) (Straightened Annulus Clearance)**:
Combines the unconditional own-base annulus clearance `(G_germ k).annulus_disjoint_own_retainedBase`
with a tube-lemma margin `a_extra > 0` keeping the thickened annulus away from the compact Stage-1
tori and Stage-2 bodies of label `k`. -/
theorem swarm_v4_annulus_clear_of_stage12_clear
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    {k : Qv.Q.S.κ} (G_germ : SwarmV4TwoRoundDualGerm Qv k)
    (hThin : (ρ k).1 ≤ G_germ.ρ_bound)
    (hStage1 : ∀ j, Disjoint ((t k).torusMap j '' modelPuncturedTorus4D) G_germ.coreFull)
    (hStage2A : ∀ j, Disjoint ((A k).A j).bodyCarrier G_germ.coreFull)
    (hStage2B : ∀ j, Disjoint ((A k).B j).bodyCarrier G_germ.coreFull) :
    ∃ a : ℝ, 0 < a ∧
      ∀ u : Euc 2, (ρ k).1 < ‖u‖ → ‖u‖ ≤ G_germ.L.r_patch →
        ∀ v : Euc 2, ‖v‖ < a →
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G_germ.x.1 + v, u)) ∉
            ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.bodyCarrier := by
  let B_extra : Set M :=
    (⋃ j, (t k).torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ j, ((A k).A j).bodyCarrier) ∪
    (⋃ j, ((A k).B j).bodyCarrier)
  have hBextra_cpt : IsCompact B_extra := by
    refine ((isCompact_iUnion fun j => ?_).union (isCompact_iUnion fun j => ?_)).union
      (isCompact_iUnion fun j => ?_)
    · exact swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((t k).htor_cd j).continuousOn.mono ((t k).htor_dom j))
    · exact ((A k).A j).isCompact_bodyCarrier
    · exact ((A k).B j).isCompact_bodyCarrier
  have hBextra_disj : Disjoint B_extra G_germ.coreFull :=
    ((disjoint_iUnion_left.mpr hStage1).union_left
      (disjoint_iUnion_left.mpr hStage2A)).union_left
      (disjoint_iUnion_left.mpr hStage2B)
  let f : Euc 2 × Euc 2 → M := fun p =>
    (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G_germ.x.1 + p.1, p.2))
  have hf_cont : Continuous f :=
    (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp ((continuous_const.add continuous_fst).prodMk continuous_snd))
  have hpre_open : IsOpen (f ⁻¹' B_extraᶜ) := hBextra_cpt.isClosed.isOpen_compl.preimage hf_cont
  have htube : ({(0 : Euc 2)} : Set (Euc 2)) ×ˢ closedBall (0 : Euc 2) G_germ.L.r_patch ⊆
      f ⁻¹' B_extraᶜ := by
    rintro ⟨v, u⟩ ⟨hv, hu⟩
    rw [mem_singleton_iff] at hv; subst hv
    change (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G_germ.x.1 + 0, u)) ∉ B_extra
    have hΦ_eq : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G_germ.x.1 + 0, u)) =
        G_germ.L.Φ (euc2ProdToEuc4 (0, u)) := by
      rw [G_germ.L.hΦ_eq]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hΦ_eq, ← G_germ.L.hpatch₀_core u hu]
    let q_u : SphereS2 := ⟨G_germ.L.patch₀ u, G_germ.L.hpatch₀_S2 u hu⟩
    have hCore_eq : G_germ.D.sphere.extMap (G_germ.L.patch₀ u, 0) = G_germ.D.sphere.core q_u :=
      G_germ.D.sphere.extMap_eq q_u ⟨0, mem_closedBall_self zero_le_one⟩
    rw [hCore_eq]
    exact Set.disjoint_right.mp hBextra_disj ⟨G_germ.D.sphere.core q_u, ⟨q_u, rfl⟩, rfl⟩
  obtain ⟨U_v, V_u, hUv_open, _, h0_Uv, hCB_Vu, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc 2) G_germ.L.r_patch)
      hpre_open htube
  obtain ⟨a_extra, ha_extra_pos, hB_aextra⟩ := Metric.isOpen_iff.mp hUv_open 0 (h0_Uv (mem_singleton 0))
  let a : ℝ := min G_germ.a_ann a_extra
  refine ⟨a, lt_min G_germ.ha_ann_pos ha_extra_pos, ?_⟩
  intro u hu_lo hu_hi v hv hMem
  have hNotExtra : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G_germ.x.1 + v, u)) ∉ B_extra := by
    have hv_ball : v ∈ ball (0 : Euc 2) a_extra :=
      mem_ball_zero_iff.mpr (hv.trans_le (min_le_right _ _))
    have hPair : (v, u) ∈ U_v ×ˢ V_u := ⟨hB_aextra hv_ball, hCB_Vu (mem_closedBall_zero_iff.mpr hu_hi)⟩
    exact hUV hPair
  rw [SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier] at hMem
  change _ ∈ (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage.toThickened.thickening ∪
      (⋃ j, ((A k).A j).bodyCarrier) ∪ (⋃ j, ((A k).B j).bodyCarrier) at hMem
  rw [B.swarmStage1_eq ρ k (t k)] at hMem
  rcases hMem with ((hBase | hTor) | hA) | hB
  · exact G_germ.annulus_disjoint_own_retainedBase B ρ hThin hu_lo hu_hi
      (hv.trans_le (min_le_left _ _)) hBase
  · exact hNotExtra (Or.inl (Or.inl hTor))
  · exact hNotExtra (Or.inl (Or.inr hA))
  · exact hNotExtra (Or.inr hB)

/-- **Discharge of `hGeom` Field (iii) (Off-Patch Straightened Core vs Final Own Body)**. -/
theorem swarm_v4_offPatch_clear_of_stage12_clear
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    {k : Qv.Q.S.κ} (G_germ : SwarmV4TwoRoundDualGerm Qv k)
    (hBaseOwn : Disjoint (B.swarmRetainedBase ρ k) G_germ.coreOffPatch)
    (hStage1 : ∀ j, Disjoint ((t k).torusMap j '' modelPuncturedTorus4D) G_germ.coreFull)
    (hStage2A : ∀ j, Disjoint ((A k).A j).bodyCarrier G_germ.coreFull)
    (hStage2B : ∀ j, Disjoint ((A k).B j).bodyCarrier G_germ.coreFull)
    (q : SphereS2) (hq_out : q.1 ∉ G_germ.L.patch₀ '' ball (0 : Euc 2) G_germ.L.r_patch) :
    G_germ.L.Ψ (G_germ.D.sphere.core q) ∉
      ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.bodyCarrier := by
  have hmemOff : G_germ.L.Ψ (G_germ.D.sphere.core q) ∈ G_germ.coreOffPatch :=
    ⟨G_germ.D.sphere.core q, ⟨q, hq_out, rfl⟩, rfl⟩
  have hmemFull : G_germ.L.Ψ (G_germ.D.sphere.core q) ∈ G_germ.coreFull :=
    G_germ.coreOffPatch_subset_coreFull hmemOff
  rw [swarm_v4_bodyCarrier_decomp B ρ t A k]
  rintro (((hBase | hTor) | hA) | hB)
  · exact Set.disjoint_left.mp hBaseOwn hBase hmemOff
  · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
    exact Set.disjoint_left.mp (hStage1 j) hj hmemFull
  · rcases mem_iUnion.mp hA with ⟨j, hj⟩
    exact Set.disjoint_left.mp (hStage2A j) hj hmemFull
  · rcases mem_iUnion.mp hB with ⟨j, hj⟩
    exact Set.disjoint_left.mp (hStage2B j) hj hmemFull

/-- **Discharge of `hGeom` Field (iv) (Full Straightened Core vs `swarmFreshExterior`)**:
Automatically discharges original obstacle and ALL full outer-collar clearances directly from
`G_germ`, reducing exterior avoidance purely to foreign retained bases, Stage-1 tori, and Stage-2
carriers. -/
theorem swarm_v4_freshExterior_clear_of_stage12_clear
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    {k : Qv.Q.S.κ} (G_germ : SwarmV4TwoRoundDualGerm Qv k)
    (hBaseFor : ∀ l, k ≠ l → Disjoint (B.swarmRetainedBase ρ l) G_germ.coreFull)
    (hStage1 : ∀ l j, Disjoint ((t l).torusMap j '' modelPuncturedTorus4D) G_germ.coreFull)
    (hStage2A : ∀ l j, Disjoint ((A l).A j).carrier G_germ.coreFull)
    (hStage2B : ∀ l j, Disjoint ((A l).B j).carrier G_germ.coreFull)
    (q : SphereS2) :
    G_germ.L.Ψ (G_germ.D.sphere.core q) ∉
      swarmFreshExterior Qv.Q.toOG_twoRound
        (fun l => (A l).grope.toSmoothModelHeight2Grope4D (A l).finiteTopCapDoublePoints) k := by
  have hmemFull : G_germ.L.Ψ (G_germ.D.sphere.core q) ∈ G_germ.coreFull :=
    ⟨G_germ.D.sphere.core q, ⟨q, rfl⟩, rfl⟩
  rintro (((hObs | hCol) | hCaps) | hFor)
  · exact Set.disjoint_left.mp G_germ.coreFull_disjoint_obstacle hmemFull hObs
  · rcases mem_iUnion.mp hCol with ⟨l, hl⟩
    exact Set.disjoint_left.mp (G_germ.coreFull_disjoint_collars l) hmemFull hl
  · rcases mem_iUnion.mp hCaps with ⟨l, hl⟩
    rcases swarm_v4_capsCarrier_subset_stage2_carriers B ρ t A l hl with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hStage2A l j) hj hmemFull
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hStage2B l j) hj hmemFull
  · rcases mem_iUnion.mp hFor with ⟨⟨l, hkl⟩, hl⟩
    have hl' : G_germ.L.Ψ (G_germ.D.sphere.core q) ∈ (A l).grope.bodyCarrier :=
      (Set.ext_iff.mp (SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier
        (A l).grope (A l).finiteTopCapDoublePoints) _).mp hl
    change _ ∈ (P1ATorusChartPieces_piece.tubing (B.base l) (ρ l) (t l)).stage.toThickened.thickening ∪
        (⋃ j, ((A l).A j).bodyCarrier) ∪ (⋃ j, ((A l).B j).bodyCarrier) at hl'
    rw [B.swarmStage1_eq ρ l (t l)] at hl'
    rcases hl' with ((hBase | hTor) | hA) | hB
    · exact Set.disjoint_left.mp (hBaseFor l hkl) hBase hmemFull
    · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hStage1 l j) hj hmemFull
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hStage2A l j) (Or.inl hj) hmemFull
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hStage2B l j) (Or.inl hj) hmemFull

/-- **Discharge of `hGeom` Field (v) (Joint Open-Neighborhood & Final Carrier Diameter Bound)**:
Since `Qv.Q.q k` lies in BOTH `(G k).toEmbeddedCappedGrope4D.carrier` and `G_germ.O`, one 3-link
star-union upgrades `swarmHGeomGropeTightRadius η_fill` to the exact target control radius
`chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 _`! -/
theorem swarm_v4_joint_carrier_small_of_tight_grope
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    {k : Qv.Q.S.κ} (G_germ : SwarmV4TwoRoundDualGerm Qv k)
    (hTight : HasControlDiameter r (swarmHGeomGropeTightRadius η_fill)
      ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier) :
    HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
      (((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier ∪
        G_germ.O) := by
  have hq_base : Qv.Q.q k ∈ B.swarmRetainedBase ρ k := by
    obtain ⟨_, _, _, _, _, hq⟩ := B.swarm_private_hit_retained ρ k
    exact hq
  have hq_car : Qv.Q.q k ∈
      ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier := by
    have hBody : Qv.Q.q k ∈
        ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [swarm_v4_bodyCarrier_decomp B ρ t A k]
      exact Or.inl (Or.inl (Or.inl hq_base))
    exact ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hBody
  have hStar := hasControlDiameter_star_union (ι := Unit) (ε := stage4GropeTargetRadius_A3 η_fill)
    hTight (fun _ => G_germ.hO_small) (fun _ => ⟨Qv.Q.q k, hq_car, G_germ.hit_mem_O⟩)
  exact hStar.mono (union_subset subset_union_left (fun z hz => Or.inr (mem_iUnion.mpr ⟨(), hz⟩)))

end FieldDischarge

/-! ## Section 4: Master Reusable Discharge Theorems for `P1AStage4FreshDualData` -/

section MasterDischarge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Master Frontier #3 Obligation 3 Discharge Theorem (`swarm_v4_discharge_hGeom_of_stage12_clear`)**:
Discharges ALL FIVE explicit clearance fields (i)–(v) of `hGeom` in
`swarm_v4_freshDual_of_selected_germs` from the minimal Stage-1/Stage-2 avoidance properties and
tight height-2 grope diameter bound, immediately returning the literal
`Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`! -/
theorem swarm_v4_discharge_hGeom_of_stage12_clear
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4TwoRoundDualGerm Qv k)
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A)
    (hThin : ∀ k, (ρ k).1 ≤ (G_germ k).ρ_bound)
    (hBaseOwn : ∀ k, Disjoint (B.swarmRetainedBase ρ k) (G_germ k).coreOffPatch)
    (hBaseFor : ∀ k l, k ≠ l → Disjoint (B.swarmRetainedBase ρ l) (G_germ k).coreFull)
    (hStage1 : ∀ k l j, Disjoint ((t l).torusMap j '' modelPuncturedTorus4D) (G_germ k).coreFull)
    (hStage2A : ∀ k l j, Disjoint ((A l).A j).carrier (G_germ k).coreFull)
    (hStage2B : ∀ k l j, Disjoint ((A l).B j).carrier (G_germ k).coreFull)
    (hTight : ∀ k, HasControlDiameter r (swarmHGeomGropeTightRadius η_fill)
      ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  refine swarm_v4_freshDual_of_selected_germs Qv B ρ t A hPieces ?_
  dsimp only
  intro k
  obtain ⟨a, ha_pos, hAnn⟩ := swarm_v4_annulus_clear_of_stage12_clear B ρ t A (G_germ k) (hThin k)
    (hStage1 k k)
    (fun j => (hStage2A k k j).mono_left subset_union_left)
    (fun j => (hStage2B k k j).mono_left subset_union_left)
  refine ⟨(G_germ k).D, (G_germ k).x, (G_germ k).U, (G_germ k).L, a, (G_germ k).O,
    (G_germ k).hx_eq, ha_pos, (hThin k).trans (G_germ k).ρ_bound_le_r_patch,
    (G_germ k).ΦW_disjoint_obstacle, hAnn, ?_, ?_,
    (G_germ k).hO_open, (G_germ k).hO_contains,
    swarm_v4_joint_carrier_small_of_tight_grope B ρ t A (G_germ k) (hTight k)⟩
  · exact swarm_v4_offPatch_clear_of_stage12_clear B ρ t A (G_germ k) (hBaseOwn k)
      (hStage1 k k)
      (fun j => (hStage2A k k j).mono_left subset_union_left)
      (fun j => (hStage2B k k j).mono_left subset_union_left)
  · exact swarm_v4_freshExterior_clear_of_stage12_clear B ρ t A (G_germ k)
      (hBaseFor k) (hStage1 k) (hStage2A k) (hStage2B k)

/-- Global closed-obstacle wrapper: discharges `hGeom` when every Stage-1 torus and Stage-2 A/B
branch avoids the single closed set `swarmV4DualObstacleAll G_germ`, and every retained base `k`
avoids `swarmV4DualObstacleExcept G_germ k`. -/
theorem swarm_v4_discharge_hGeom_of_dualObstacleAll
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4TwoRoundDualGerm Qv k)
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A)
    (hThin : ∀ k, (ρ k).1 ≤ (G_germ k).ρ_bound)
    (hBase : ∀ k, Disjoint (B.swarmRetainedBase ρ k) (swarmV4DualObstacleExcept G_germ k))
    (hStage1 : ∀ l j, Disjoint ((t l).torusMap j '' modelPuncturedTorus4D) (swarmV4DualObstacleAll G_germ))
    (hStage2A : ∀ l j, Disjoint ((A l).A j).carrier (swarmV4DualObstacleAll G_germ))
    (hStage2B : ∀ l j, Disjoint ((A l).B j).carrier (swarmV4DualObstacleAll G_germ))
    (hTight : ∀ k, HasControlDiameter r (swarmHGeomGropeTightRadius η_fill)
      ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) :=
  swarm_v4_discharge_hGeom_of_stage12_clear Qv G_germ B ρ t A hPieces hThin
    (fun k => (hBase k).mono_right subset_union_left)
    (fun k l hkl => (hBase l).mono_right
      ((subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ l} => (G_germ m.1).coreFull) ⟨k, hkl⟩).trans
        subset_union_right))
    (fun k l j => (hStage1 l j).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k))
    (fun k l j => (hStage2A l j).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k))
    (fun k l j => (hStage2B l j).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k))
    hTight

/-- Open-neighborhood avoidance wrapper: if all Stage-1 tori and Stage-2 A/B branches lie outside
arbitrary open neighborhoods `W k` of `(G_germ k).coreFull` (e.g. `W k = (G_germ k).O`), then all
5 fields of `hGeom` are discharged immediately. -/
theorem swarm_v4_discharge_hGeom_of_open_avoidance
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4TwoRoundDualGerm Qv k)
    (W : Qv.Q.S.κ → Set M) (hW_sub : ∀ k, (G_germ k).coreFull ⊆ W k)
    {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
    {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A)
    (hThin : ∀ k, (ρ k).1 ≤ (G_germ k).ρ_bound)
    (hBase : ∀ k, Disjoint (B.swarmRetainedBase ρ k) (swarmV4DualObstacleExcept G_germ k))
    (hStage1 : ∀ k l j, Disjoint ((t l).torusMap j '' modelPuncturedTorus4D) (W k))
    (hStage2A : ∀ k l j, Disjoint ((A l).A j).carrier (W k))
    (hStage2B : ∀ k l j, Disjoint ((A l).B j).carrier (W k))
    (hTight : ∀ k, HasControlDiameter r (swarmHGeomGropeTightRadius η_fill)
      ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) :=
  swarm_v4_discharge_hGeom_of_stage12_clear Qv G_germ B ρ t A hPieces hThin
    (fun k => (hBase k).mono_right subset_union_left)
    (fun k l hkl => (hBase l).mono_right
      ((subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ l} => (G_germ m.1).coreFull) ⟨k, hkl⟩).trans
        subset_union_right))
    (fun k l j => (hStage1 k l j).mono_right (hW_sub k))
    (fun k l j => (hStage2A k l j).mono_right (hW_sub k))
    (fun k l j => (hStage2B k l j).mono_right (hW_sub k))
    hTight

/-- **End-to-End Obligation 3 Handoff directly from `(Qv, hLift)`**:
Unconditionally constructs the prepared dual germ family `G_germ` AND, for EVERY puncture-size
choice `δ`, constructs a dual-avoiding separated base family `B` such that ANY Stage-1 tori `t`
and Stage-2 attachments `A` (at ANY admissible thinning `ρ` of `B`) avoiding the single closed
obstacle `swarmV4DualObstacleAll G_germ` and satisfying `Prop16_2GropePieceControl` at the tight
diameter `swarmHGeomGropeTightRadius η_fill` yield `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`! -/
theorem swarm_v4_freshDual_of_stage12_and_tight_from_hLift
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv) :
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ G_germ : ∀ k : Qv.Q.S.κ, SwarmV4TwoRoundDualGerm Qv k,
      IsClosed (swarmV4DualObstacleAll G_germ) ∧
      ∀ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes),
        ∃ B : P1ASeparatedBaseFamilies_piece Qv.Q C δ,
          ∀ (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
            (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
            (A : ∀ k : Qv.Q.S.κ,
              Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage),
            Prop16_2GropePieceControl Qv.Q.toOG_twoRound
              (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A →
            (∀ l j, Disjoint ((t l).torusMap j '' modelPuncturedTorus4D) (swarmV4DualObstacleAll G_germ)) →
            (∀ l j, Disjoint ((A l).A j).carrier (swarmV4DualObstacleAll G_germ)) →
            (∀ l j, Disjoint ((A l).B j).carrier (swarmV4DualObstacleAll G_germ)) →
            (∀ k, HasControlDiameter r (swarmHGeomGropeTightRadius η_fill)
              ((A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier) →
            Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
              (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  obtain ⟨G_germ⟩ := exists_swarmV4PreparedDualGerm Qv hLift
  refine ⟨G_germ, isClosed_swarmV4DualObstacleAll G_germ, fun δ => ?_⟩
  obtain ⟨B, _, hB_all⟩ := swarm_v4_exists_dual_avoiding_separatedBaseFamilies G_germ δ
  refine ⟨B, fun ρ t A hPieces hS1 hS2A hS2B hTight => ?_⟩
  exact swarm_v4_discharge_hGeom_of_stage12_clear Qv G_germ B ρ t A hPieces
    (fun k => (hB_all ρ k).1)
    (fun k => (hB_all ρ k).2.1)
    (fun k l hkl => (hB_all ρ l).2.2 k hkl)
    (fun k l j => (hS1 l j).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k))
    (fun k l j => (hS2A l j).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k))
    (fun k l j => (hS2B l j).mono_right (subset_iUnion (fun m => (G_germ m).coreFull) k))
    hTight

end MasterDischarge

#print axioms thinNormalScale_antitone_r0
#print axioms preparedThinMap_image_subset_of_le_a
#print axioms swarmHGeom_exists_band_and_thin_avoiding_closed
#print axioms swarm_v4_refine_separatedBaseFamilies_for_duals
#print axioms swarm_v4_exists_dual_avoiding_separatedBaseFamilies
#print axioms swarm_v4_normal_thinning_avoids_closed
#print axioms swarm_v4_simultaneous_thinning_avoids_dualObstacleAll
#print axioms swarm_v4_modelTorus_thinning_avoids_dualObstacleAll
#print axioms swarm_v4_simultaneous_modelTorus_thinning_avoids_dualObstacleAll
#print axioms swarm_v4_cap_thinning_avoids_dualObstacleAll
#print axioms swarm_v4_simultaneous_cap_thinning_avoids_dualObstacleAll
#print axioms swarm_v4_compact_metric_margin_from_dualObstacleAll
#print axioms swarm_v4_annulus_clear_of_stage12_clear
#print axioms swarm_v4_offPatch_clear_of_stage12_clear
#print axioms swarm_v4_freshExterior_clear_of_stage12_clear
#print axioms swarm_v4_joint_carrier_small_of_tight_grope
#print axioms swarm_v4_discharge_hGeom_of_stage12_clear
#print axioms swarm_v4_discharge_hGeom_of_dualObstacleAll
#print axioms swarm_v4_discharge_hGeom_of_open_avoidance
#print axioms swarm_v4_freshDual_of_stage12_and_tight_from_hLift

end Poincare4DModern.Core
