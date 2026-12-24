import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusAmbientCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 1: Automatic Two-Round Filling Extraction,
  Fresh Parallel-Torus Bands, Global Multi-Punctured Stage-2 Branch Assembler & Top-Cap Replacement
  (`BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly`)

Provides the unconditional Stage-2 multi-punctured surgery assembly and Round-2 top-cap update
infrastructure for ANY `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (even when `.parallelTorus`
parallel subcaps self-intersect and cross other parallel subcaps and original transverse caps):

1. **Exact Four-Step Two-Round Branch Budget (`TwoRoundBranchBudgets`)**:
   - `swarmTwoRoundBranchSubRadius η_branch := chainControlRadius η_branch 3 _`
   - `swarmTwoRoundTopCapRadius η_branch := chainControlRadius (swarmTwoRoundBranchSubRadius η_branch) 3 _`
   - Proves `stage4TwoRoundEta_v4 η_fill ≤ swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`
     and `stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`
     directly from `swarmTorusTwoRoundChainBudget`.
2. **Automatic Finite-Fiber Extraction & Combined Filling-Disc Union (`Stage1ParSubcapExtraction`)**:
   - `SwarmTorusStage1NeckHandoff.parTorus_finite_fiber`: proves AUTOMATICALLY (from `S1.torus_small`,
     `P.proper_r`, `S1.B.N_lf`, and `Qv.Q.transverseSurface l.isCompact_carrier`) that for every
     label `l : Qv.Q.S.κ`, only finitely many Stage-1 punctures `(k, j)` attach to `Σ_l`.
   - `swarm_twoRound_stage1_combined_filled_union`: packs ALL `.parallelTorus` A/B parallel subcaps
     of `S1` (within threshold `ε`) TOGETHER WITH ALL original transverse A/B caps `Qv.capSmooth m c`
     (at offset `0`) into one `SwarmSelectedParSubcapFamily Qv ε` and invokes
     `swarm_guide_twoRound_filled_union_closed` to emit simultaneous `SwarmFilledPairing` for EVERY
     pair (Stage-1 vs original, Stage-1 vs Stage-1, original vs original) plus closed `Z_fill`
     disjoint from `Qv.Q.bodyObstacle_v4` and every `swarmLiftParTorus`.
   - `swarm_twoRound_exists_fresh_parallel_tori_avoiding_stage1`: extracts simultaneously for all
     labels `l` any prescribed finite number `n l` of pairwise-disjoint fresh `SwarmLiftedParallelTorus`
     bands strictly below every Stage-1 offset on `Σ_l`, disjoint from all Stage-1 parallel tori,
     and disjoint from every lifted contraction neck (`swarmLiftParTorus_disjoint_lifted_contraction_neck`).
3. **Unified Embedded + Multi-Punctured Stage-2 Branch Assembler (`GeneralPuncturedAssembler`)**:
   - `SwarmTwoRoundCapBranchData`: per-branch Stage-2 resolution supporting BOTH `.embedded`
     (upgraded via Engine A `swarm_guide_stage2_branch_of_embedded_cap`) AND `.punctured`
     (`g ≥ 1` punctures glued to smooth tori + finite-double-point top caps, upgraded via Engine B
     `swarm_guide_stage2_branch_of_punctured_cap`, preserving `doublePoints.Finite`!).
   - `SwarmTwoRoundBranchResolution S1 η_branch`: global family of per-branch resolutions for all
     `.parallelTorus` punctures of `S1`, with explicit `bodySet` and `openCapsSet` envelopes.
   - `swarm_twoRound_stage2_of_punctured_branches`: unconditionally assembles literal
     `S2 : SwarmTorusStage2BranchHandoff S1 η_branch` (mixing `.localFill`, embedded `.parallelTorus`,
     and arbitrary `g ≥ 1` multi-punctured `.parallelTorus` branches!) with exact `bodyCarrier` and
     `openCapsCarrier` equations and star-union `branchSmall` control!
4. **Round-2 Top-Cap Replacement Engine (`TopCapReplacement`)**:
   - `SwarmTorusStage2BranchHandoff.replaceTopCaps`: replaces the top caps of an already-assembled
     `S2 : SwarmTorusStage2BranchHandoff S1 η_branch` while keeping ALL Stage-1 and Stage-2 bodies
     pointwise identical — the exact Round-2 update needed after separating Round-2 B-caps `M_B k`
     from Stage-2 top caps `{C''_p}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Exact Four-Step Two-Round Branch Radius Budget -/

section TwoRoundBranchBudgets

/-- One star-union step below `η_branch`: control radius for a punctured Stage-2 cap and each
attached Stage-2 torus + top-caps cluster. -/
def swarmTwoRoundBranchSubRadius (η_branch : ControlRadius) : ControlRadius :=
  chainControlRadius η_branch 3 (by omega)

/-- Two star-union steps below `η_branch`: control radius for each individual Stage-2 torus/neck
and each Stage-2 top cap `CA r`, `CB r`. -/
def swarmTwoRoundTopCapRadius (η_branch : ControlRadius) : ControlRadius :=
  chainControlRadius (swarmTwoRoundBranchSubRadius η_branch) 3 (by omega)

lemma swarmTwoRoundBranchSubRadius_le (η_branch : ControlRadius) (t : HalfLine) :
    swarmTwoRoundBranchSubRadius η_branch t ≤ η_branch t :=
  chainControlRadius_le_self η_branch (by omega) t

lemma swarmTwoRoundTopCapRadius_le_sub (η_branch : ControlRadius) (t : HalfLine) :
    swarmTwoRoundTopCapRadius η_branch t ≤ swarmTwoRoundBranchSubRadius η_branch t :=
  chainControlRadius_le_self (swarmTwoRoundBranchSubRadius η_branch) (by omega) t

lemma swarmTwoRoundTopCapRadius_le (η_branch : ControlRadius) (t : HalfLine) :
    swarmTwoRoundTopCapRadius η_branch t ≤ η_branch t :=
  (swarmTwoRoundTopCapRadius_le_sub η_branch t).trans (swarmTwoRoundBranchSubRadius_le η_branch t)

/-- `stage4TwoRoundEta_v4 η_fill` sits inside `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`,
matching the exact 4-step chain budget `swarmTorusTwoRoundChainBudget`. -/
lemma swarmTwoRound_twoRoundEta_le_topCapRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill) t :=
  swarmTorusTwoRoundChainBudget η_fill t

lemma swarmTwoRound_loopFill_le_topCapRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill) t := by
  have h1 : stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t).le)
  exact h1.trans (swarmTwoRound_twoRoundEta_le_topCapRadius η_fill t)

lemma swarmTwoRound_piece_le_topCapRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill) t :=
  (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
    (swarmTwoRound_twoRoundEta_le_topCapRadius η_fill t)

end TwoRoundBranchBudgets

/-! ## Section 2: Automatic Finite-Fiber Extraction, Combined Filling Union & Fresh Parallel Tori -/

section Stage1ParSubcapExtraction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmTwoRound_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hrot_anti_dist : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  have hnorm_anti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hnorm_anti]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  linarith [hrot_anti_dist ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma swarmTwoRound_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hrot_anti_dist : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  have hnorm_anti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hnorm_anti]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, hnorm_anti]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  linarith [hrot_anti_dist ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

/-- Predicate testing whether Stage-1 puncture `(k, j)` is a `.parallelTorus` puncture. -/
def SwarmTorusStage1NeckHandoff.isParTorus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Prop :=
  match S1.kind k j with
  | .localFill .. => False
  | .parallelTorus .. => True

/-- Extract the target transverse-surface label `l` of a `.parallelTorus` puncture. -/
def SwarmTorusStage1NeckHandoff.parTorusLabel
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (h : S1.isParTorus k j) : Qv.Q.S.κ :=
  match hk : S1.kind k j with
  | .localFill .. => False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at h)
  | .parallelTorus l .. => l

/-- Extract the orientation sign `sgn` of a `.parallelTorus` puncture. -/
def SwarmTorusStage1NeckHandoff.parTorusSgn
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (h : S1.isParTorus k j) : Bool :=
  match hk : S1.kind k j with
  | .localFill .. => False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at h)
  | .parallelTorus _ sgn .. => sgn

/-- Extract the offset `α` of a `.parallelTorus` puncture. -/
def SwarmTorusStage1NeckHandoff.parTorusAlpha
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (h : S1.isParTorus k j) : ℝ :=
  match hk : S1.kind k j with
  | .localFill .. => False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at h)
  | .parallelTorus _ _ α .. => α

/-- Extract the parallel width `ρ_par` of a `.parallelTorus` puncture. -/
def SwarmTorusStage1NeckHandoff.parTorusRho
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (h : S1.isParTorus k j) : ℝ :=
  match hk : S1.kind k j with
  | .localFill .. => False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at h)
  | .parallelTorus _ _ _ ρ_par .. => ρ_par

lemma SwarmTorusStage1NeckHandoff.parTorus_eq_of_kind
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ_par : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ_par} {hρ : ρ_par ≤ 1 / 32}
    {hA hB}
    (hk : S1.kind k j = .parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB)
    (h : S1.isParTorus k j) :
    S1.parTorusLabel k j h = l ∧
    S1.parTorusSgn k j h = sgn ∧
    S1.parTorusAlpha k j h = α ∧
    S1.parTorusRho k j h = ρ_par := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold parTorusLabel; split <;> rename_i heq <;> rw [hk] at heq <;> cases heq; rfl
  · unfold parTorusSgn; split <;> rename_i heq <;> rw [hk] at heq <;> cases heq; rfl
  · unfold parTorusAlpha; split <;> rename_i heq <;> rw [hk] at heq <;> cases heq; rfl
  · unfold parTorusRho; split <;> rename_i heq <;> rw [hk] at heq <;> cases heq; rfl

lemma SwarmTorusStage1NeckHandoff.parTorus_bounds
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (h : S1.isParTorus k j) :
    |S1.parTorusAlpha k j h| ≤ 1 / 16 ∧
    0 < S1.parTorusRho k j h ∧
    S1.parTorusRho k j h ≤ 1 / 32 := by
  cases hk : S1.kind k j with
  | localFill _ _ _ _ _ _ _ _ =>
    exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at h)
  | parallelTorus _ _ _ _ hα hρ0 hρ _ _ =>
    obtain ⟨_, _, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind k j hk h
    rw [hα_eq, hρ_eq]
    exact ⟨hα, hρ0, hρ⟩

/-- Index type of all `.parallelTorus` punctures across all Stage-1 labels `k`. -/
abbrev SwarmStage1ParPunctureIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  Σ k : Qv.Q.S.κ, {j : Fin (S1.C k).g // S1.isParTorus k j}

/-- **Automatic Finite-Fiber Theorem for ANY `SwarmTorusStage1NeckHandoff`**:
For EVERY transverse-surface label `l : Qv.Q.S.κ`, only finitely many Stage-1 `.parallelTorus`
punctures `(k, j)` attach to `Σ_l`! Derived unconditionally from `S1.torus_small`, `S1.B.N_lf`,
`P.proper_r`, and compactness of `(Qv.Q.transverseSurface l).carrier`. -/
theorem SwarmTorusStage1NeckHandoff.parTorus_finite_fiber
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    {x : SwarmStage1ParPunctureIdx S1 | S1.parTorusLabel x.1 x.2.1 x.2.2 = l}.Finite := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  -- Every `.parallelTorus` torus on label `l` touches `(Qv.Q.transverseSurface l).carrier` (compact!).
  have hCar_cpt : IsCompact (Qv.Q.transverseSurface l).carrier :=
    (Qv.Q.transverseSurface l).isCompact_carrier
  have hr_cpt : IsCompact (r '' (Qv.Q.transverseSurface l).carrier) :=
    hCar_cpt.image P.continuous_r
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ (Qv.Q.transverseSurface l).carrier, (r y).1 ≤ R := by
    by_cases hne : (Qv.Q.transverseSurface l).carrier.Nonempty
    · obtain ⟨y₀, hy₀, hmax⟩ := hCar_cpt.exists_isMaxOn hne
        (continuous_subtype_val.comp P.continuous_r).continuousOn
      exact ⟨(r y₀).1, fun y hy => hmax hy⟩
    · exact ⟨0, fun y hy => False.elim (hne ⟨y, hy⟩)⟩
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (stage4LoopFillRadius_A3 η) (max R 0)
  let R_big : ℝ := max R 0 + C
  have hIic_cpt : IsCompact {t : HalfLine | t.1 ≤ R_big} := by
    have hEq : {t : HalfLine | t.1 ≤ R_big} = Subtype.val ⁻¹' Set.Icc 0 R_big := by
      ext t; simp [t.2]
    rw [hEq]
    exact Topology.IsClosedEmbedding.isCompact_preimage
      (Topology.IsClosedEmbedding.subtypeVal (isClosed_Ici (a := (0 : ℝ)))) isCompact_Icc
  have hPre_cpt : IsCompact (r ⁻¹' {t : HalfLine | t.1 ≤ R_big}) :=
    (isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩).isCompact_preimage hIic_cpt
  -- Only finitely many `k` have `S1.B.N k` meeting this compact preimage!
  have hFin_k : {k : Qv.Q.S.κ | (S1.B.N k ∩ (r ⁻¹' {t : HalfLine | t.1 ≤ R_big})).Nonempty}.Finite :=
    S1.B.N_lf.finite_nonempty_inter_compact hPre_cpt
  -- Each `k` has only finitely many punctures `j : Fin (S1.C k).g`!
  refine (hFin_k.sigma (t := fun k => (Set.univ : Set {j : Fin (S1.C k).g // S1.isParTorus k j}))
    (fun _ _ => Set.toFinite _)).subset ?_
  rintro ⟨k, ⟨j, hj⟩⟩ hlab
  refine ⟨?_, Set.mem_univ _⟩
  -- Pick the attaching point `p₀` on `torusBasisAMap` (in both `torusMap j '' modelPuncturedTorus4D`
  -- and `(Qv.Q.transverseSurface l).carrier`) and the seam point `z` in `S1.B.N k`!
  obtain ⟨z, hzBase, hzTor⟩ := S1.B.swarmTorusMeetsBase S1.ρ k (S1.t k) j
  have hzN : z ∈ S1.B.N k := S1.B.swarmRetainedBase_sub S1.ρ k hzBase
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hp₀_tor : (S1.t k).torusMap j (torusBasisAMap p₀) ∈
      (S1.t k).torusMap j '' modelPuncturedTorus4D :=
    ⟨torusBasisAMap p₀, swarmTwoRound_torusBasisAMap_mem p₀, rfl⟩
  have hp₀_car : (S1.t k).torusMap j (torusBasisAMap p₀) ∈ (Qv.Q.transverseSurface l).carrier := by
    have hlab' : S1.parTorusLabel k j hj = l := hlab
    cases hk : S1.kind k j with
    | localFill _ _ _ _ _ _ _ _ =>
      exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at hj)
    | parallelTorus l' sgn α ρ_par hα hρ0 hρ hbasisA _ =>
      have hl' : l' = l := (S1.parTorus_eq_of_kind k j hk hj).1.symm.trans hlab'
      subst hl'
      rw [hbasisA p₀]
      have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      exact Qv.swarm_cap_range_sub_carrier l' _
        ((Qv.capSmooth l' _).swarmParSubCap_range_subset sgn hA8 hρ0 hρ ⟨p₀.1, rfl⟩)
  have hr_p₀ : (r ((S1.t k).torusMap j (torusBasisAMap p₀))).1 ≤ max R 0 :=
    (hR _ hp₀_car).trans (le_max_left R 0)
  have hdist := (S1.torus_small k j _ hp₀_tor z hzTor).le.trans (hC _ hr_p₀)
  have hdist' : |(r ((S1.t k).torusMap j (torusBasisAMap p₀))).1 - (r z).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hdist
  refine ⟨z, hzN, ?_⟩
  change (r z).1 ≤ R_big
  dsimp only [R_big]
  linarith [(abs_le.mp hdist').1, hr_p₀]

/-- Combined index type for ALL Stage-1 parallel subcaps `(k, j, isB)` together with ALL
original transverse caps `(m, isB)` (at offset `0`). -/
abbrev SwarmCombinedCapIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  (SwarmStage1ParPunctureIdx S1 × Bool) ⊕ (Qv.Q.S.κ × Bool)

/-- **Combined Stage-1 + Original Cap Filling-Disc Extraction**:
Given `Qv` at `stage4TwoRoundEta_v4 η_fill`, extracts the uniform threshold `ε` from
`swarm_guide_twoRound_filled_union_closed` so that for ANY `S1 : SwarmTorusStage1NeckHandoff Qv hLift`
whose `.parallelTorus` offsets satisfy `|8 * α| < ε (l, A)` and `|8 * α| < ε (l, B)`,
ALL Stage-1 parallel subcaps AND ALL original transverse caps (at offset `0`, with width `1/32`)
form ONE `SwarmSelectedParSubcapFamily Qv ε` equipped with:
- simultaneous `SwarmFilledPairing` at `stage4LoopFillRadius_A3 η_fill` for EVERY pair
  (original vs Stage-1, Stage-1 vs Stage-1, original vs original), AND
- a single closed union `Z_fill` of all filling discs disjoint from `Qv.Q.bodyObstacle_v4` and
  every lifted parallel torus `swarmLiftParTorus`! -/
theorem swarm_twoRound_stage1_combined_filled_union
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ {hLift : SwarmCliffordModelLiftEq Qv} (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ (x : SwarmStage1ParPunctureIdx S1),
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
          |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) →
        ∃ (F : SwarmSelectedParSubcapFamily Qv ε),
          F.Idx = SwarmCombinedCapIdx S1 ∧
          ∃ (pair : ∀ a b : F.Idx,
              SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
                (F.cap a).disc.core (F.cap b).disc.core
                {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                (fun p => manifoldTransverseSign4D P.orient
                  (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc)
                  p.1.1 p.2.1))
            (Z_fill : Set M),
            IsClosed Z_fill ∧
            Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
            (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
              ∃ D : C(ClosedD2, M),
                (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                  whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                    p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                    ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                Set.range D ⊆ Z_fill ∧
                HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) ∧
            (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
                (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
              Disjoint
                ((swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
                Z_fill) := by
  classical
  obtain ⟨ε, hε, hClosed⟩ := swarm_guide_twoRound_filled_union_closed Qv
  refine ⟨ε, hε, fun {hLift} S1 hOff => ?_⟩
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
    else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  let F : SwarmSelectedParSubcapFamily Qv ε := {
    Idx := SwarmCombinedCapIdx S1
    label := Sum.elim
      (fun p => ⟨S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2, capIdx (S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2) p.2⟩)
      (fun p => ⟨p.1, capIdx p.1 p.2⟩)
    finite_fiber := fun l => by
      have h1 : {x : SwarmStage1ParPunctureIdx S1 | S1.parTorusLabel x.1 x.2.1 x.2.2 = l}.Finite :=
        S1.parTorus_finite_fiber l
      have hL : (Sum.inl '' ({x : SwarmStage1ParPunctureIdx S1 |
          S1.parTorusLabel x.1 x.2.1 x.2.2 = l} ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmCombinedCapIdx S1)).Finite :=
        (h1.prod (Set.toFinite _)).image Sum.inl
      have hR : (Sum.inr '' (({l} : Set Qv.Q.S.κ) ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmCombinedCapIdx S1)).Finite :=
        ((Set.finite_singleton l).prod (Set.toFinite _)).image Sum.inr
      refine (hL.union hR).subset ?_
      rintro (⟨x, b⟩ | ⟨m, b⟩) hmem
      · exact Or.inl ⟨(x, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
      · exact Or.inr ⟨(m, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    sgn := Sum.elim (fun p => S1.parTorusSgn p.1.1 p.1.2.1 p.1.2.2) (fun _ => false)
    offset := Sum.elim
      (fun p => if p.2 then -(8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
                else 8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
      (fun _ => 0)
    width := Sum.elim (fun p => S1.parTorusRho p.1.1 p.1.2.1 p.1.2.2) (fun _ => 1 / 32)
    offset_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · have hα := (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        cases b
        · simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        · simp only [Sum.elim_inl, ↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      · simp
    offset_lt := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · cases b <;> dsimp only [capIdx]
        · exact (hOff x).1
        · exact (hOff x).2
      · simp only [Sum.elim_inr, abs_zero]
        exact (hε _).1
    width_pos := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
      · norm_num
    width_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2
      · norm_num }
  obtain ⟨pair, Z_fill, hZ_cl, hZ_disj, hFill, hPar⟩ := hClosed F
  exact ⟨F, rfl, pair, Z_fill, hZ_cl, hZ_disj, hFill,
    fun l sgn α ρ hα hρ0 hρ => hPar hLift l sgn hα hρ0 hρ⟩

/-- **Fresh Parallel-Torus Bands Strictly Below Stage-1 Bands**:
Given `S1 : SwarmTorusStage1NeckHandoff Qv hLift` whose `.parallelTorus` offsets `α` are positive
with `0 < ρ_par ≤ α / 8`, and any per-label demand `n : Qv.Q.S.κ → ℕ` plus optional upper cap
`a_cap : Qv.Q.S.κ → ℝ` (`0 < a_cap l`), produces simultaneously for all `(l, r)` pairwise-disjoint
fresh `SwarmLiftedParallelTorus` copies whose bands stay strictly below every Stage-1 parallel torus
band `(α - 2 ρ_par)` on `Σ_l` AND strictly disjoint from every lifted contraction neck! -/
theorem swarm_twoRound_exists_fresh_parallel_tori_below_stage1
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (hStage1_pos : ∀ x : SwarmStage1ParPunctureIdx S1,
      0 < S1.parTorusAlpha x.1 x.2.1 x.2.2 ∧
      S1.parTorusAlpha x.1 x.2.1 x.2.2 ≤ 1 / 200 ∧
      S1.parTorusRho x.1 x.2.1 x.2.2 ≤ S1.parTorusAlpha x.1 x.2.1 x.2.2 / 8)
    (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ) (ha_cap : ∀ l, 0 < a_cap l) :
    ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
      (∀ l, 0 < w l) ∧
      (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
      ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
        (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
        ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
          (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
            (hα l i) (hρ0 l i) (hρ l i)),
          Pairwise (fun a b : Σ l, Fin (n l) =>
            Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
              ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
          (∀ (l : Qv.Q.S.κ) (i : Fin (n l)) (x : SwarmStage1ParPunctureIdx S1)
              (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
              (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
              (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
            Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
              ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap '' swarmFullThickTorus4D)) ∧
          (∀ (l : Qv.Q.S.κ) (i : Fin (n l)) (η_n : ℝ),
            Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
              ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) := by
  classical
  -- For each `l`, the fiber of Stage-1 punctures on `l` is finite, so extract a positive lower margin!
  have hLower (l : Qv.Q.S.κ) : ∃ a_lo : ℝ, 0 < a_lo ∧ a_lo ≤ a_cap l ∧
      ∀ x : SwarmStage1ParPunctureIdx S1, S1.parTorusLabel x.1 x.2.1 x.2.2 = l →
        2 * a_lo < S1.parTorusAlpha x.1 x.2.1 x.2.2 - 2 * S1.parTorusRho x.1 x.2.1 x.2.2 := by
    have hfin := S1.parTorus_finite_fiber l
    have hpos_x : ∀ x : SwarmStage1ParPunctureIdx S1,
        0 < S1.parTorusAlpha x.1 x.2.1 x.2.2 - 2 * S1.parTorusRho x.1 x.2.1 x.2.2 := fun x => by
      have hp := hStage1_pos x
      linarith
    have hind : ∀ s : Set (SwarmStage1ParPunctureIdx S1), s.Finite →
        ∃ a_lo : ℝ, 0 < a_lo ∧ a_lo ≤ a_cap l ∧
          ∀ x ∈ s, 2 * a_lo < S1.parTorusAlpha x.1 x.2.1 x.2.2 - 2 * S1.parTorusRho x.1 x.2.1 x.2.2 := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty => exact ⟨a_cap l, ha_cap l, le_rfl, fun _ h => False.elim h⟩
      | @insert x s _ _ ih =>
        obtain ⟨a_s, ha_s0, ha_sle, ha_s⟩ := ih
        let m := min a_s ((S1.parTorusAlpha x.1 x.2.1 x.2.2 - 2 * S1.parTorusRho x.1 x.2.1 x.2.2) / 4)
        refine ⟨m, lt_min ha_s0 (by linarith [hpos_x x]), (min_le_left _ _).trans ha_sle, ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · have hm : m ≤ (S1.parTorusAlpha y.1 y.2.1 y.2.2 - 2 * S1.parTorusRho y.1 y.2.1 y.2.2) / 4 :=
            min_le_right _ _
          linarith [hpos_x y]
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_lt (ha_s y hy')
    exact hind _ hfin
  choose a_lo ha_lo0 ha_lo_cap ha_lo_sep using hLower
  obtain ⟨α, w, hw, hα_bd, hTori⟩ :=
    swarm_exists_simultaneous_parallel_tori Qv hLift n a_lo ha_lo0
  refine ⟨α, w, hw, fun l i =>
    ⟨(hα_bd l i).1, (hα_bd l i).2.1.trans (ha_lo_cap l), (hα_bd l i).2.2.1, (hα_bd l i).2.2.2⟩, ?_⟩
  intro sgn ρ hρ0 hρw
  obtain ⟨hα16, hρ32, t, hpw⟩ := hTori sgn ρ hρ0 hρw
  refine ⟨hα16, hρ32, t, hpw, ?_, ?_⟩
  · intro l i x hαx hρx0 hρx
    by_cases hll : l = S1.parTorusLabel x.1 x.2.1 x.2.2
    · have hsep : α l i + 2 * ρ l i <
          S1.parTorusAlpha x.1 x.2.1 x.2.2 - 2 * S1.parTorusRho x.1 x.2.1 x.2.2 := by
        have h1 := ha_lo_sep l x hll.symm
        have h2 := (hα_bd l i).2.1
        have h3 : ρ l i ≤ α l i / 8 := (hρw l i).trans (hα_bd l i).2.2.2
        linarith [(hα_bd l i).1]
      have hdisj := swarmLiftParTorus_disjoint_same_label Qv hLift l (sgn l i)
        (S1.parTorusSgn x.1 x.2.1 x.2.2)
        (hα_bd l i).1 (hα_bd l i).2.2.1 (hρ0 l i) ((hρw l i).trans (hα_bd l i).2.2.2)
        (hStage1_pos x).1 (hStage1_pos x).2.1 hρx0 (hStage1_pos x).2.2 hsep
      have hteq : (t l i).torusMap = (swarmLiftParTorus Qv hLift l (sgn l i)
          (hα16 l i) (hρ0 l i) (hρ32 l i)).torusMap := funext (t l i).torusMap_eq
      rw [hteq]
      subst hll
      exact hdisj
    · have hteq : (t l i).torusMap = (swarmLiftParTorus Qv hLift l (sgn l i)
          (hα16 l i) (hρ0 l i) (hρ32 l i)).torusMap := funext (t l i).torusMap_eq
      rw [hteq]
      exact swarmLiftParTorus_disjoint_diff_label Qv hLift hll (sgn l i)
        (S1.parTorusSgn x.1 x.2.1 x.2.2) (hα16 l i) (hρ0 l i) (hρ32 l i) hαx hρx0 hρx
  · intro l i η_n
    have hteq : (t l i).torusMap = (swarmLiftParTorus Qv hLift l (sgn l i)
        (hα16 l i) (hρ0 l i) (hρ32 l i)).torusMap := funext (t l i).torusMap_eq
    rw [hteq]
    exact swarmLiftParTorus_disjoint_lifted_contraction_neck Qv hLift l (sgn l i)
      (hα_bd l i).1 (hα_bd l i).2.2.1 (hρ0 l i) ((hρw l i).trans (hα_bd l i).2.2.2) η_n

end Stage1ParSubcapExtraction

/-! ## Section 3: Unified Embedded + Multi-Punctured Stage-2 Branch Assembler -/

section GeneralPuncturedAssembler

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Per-branch Stage-2 cap resolution for a single attaching boundary `b` on a Stage-1 thickening
`S_lower`: either `.embedded` (0 punctures, upgraded by Engine A
`swarm_guide_stage2_branch_of_embedded_cap`), OR `.punctured` (`g ≥ 1` punctures glued to smooth
tori `torusMap r` + finite-double-point top caps `CA r, CB r`, upgraded by Engine B
`swarm_guide_stage2_branch_of_punctured_cap`, preserving `doublePoints.Finite`!). -/
inductive SwarmTwoRoundCapBranchData
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (S_lower : Set M) where
  | embedded
      (C : SmoothCap4D b)
      (hInj : Function.Injective C.disc.framing)
      (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
  | punctured
      (C : SmoothCap4D b)
      (g : ℕ) (hg : 1 ≤ g)
      (u : Fin g → Euc2) (δ : Fin g → ℝ)
      (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u j‖ + δ j < 1)
      (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
      (hC_inj : Set.InjOn C.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
      (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
      (htor_open : ∀ j, IsOpen (torusOpenDom j))
      (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
      (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
      (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
      (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
      (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
        Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
      (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K_obs)
      (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
      (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
        C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
        torusMap j (torusThickMap
          (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
      (hbase_inter_torus : ∀ j : Fin g,
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
          (torusMap j '' modelPuncturedTorus4D) =
        C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
      (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
        ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
        ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
          W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
                {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
              (torusMap j '' modelPuncturedTorus4DInt) ∪
              C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩
                {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})))
      (bA bB : Fin g → FramedDiskBoundary M K_obs)
      (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
      (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
      (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
      (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
          ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
      (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
          ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
      (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
      (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
      (hC_open_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_lower)
      (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower)

namespace SwarmTwoRoundCapBranchData

/-- Explicit body envelope of a single resolved Stage-2 cap branch. -/
def bodyEnv {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmTwoRoundCapBranchData b S_lower) : Set M :=
  match B with
  | .embedded C _ _ => Set.range C.disc.framing
  | .punctured C _ _ u δ _ _ _ _ torusMap .. =>
      C.disc.framing '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D

/-- Explicit open-caps envelope of a single resolved Stage-2 cap branch. -/
def openCapsEnv {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmTwoRoundCapBranchData b S_lower) : Set M :=
  match B with
  | .embedded C _ _ => C.disc.framing '' handleInterior
  | .punctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
      (⋃ j, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
      (⋃ j, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})

omit [SecondCountableTopology M] in
/-- Build the height-1 `SmoothModelGrope4D b 1` from a single `SwarmTwoRoundCapBranchData`
via Engine A (`.embedded`) or Engine B (`.punctured`), certifying exact body/open-cap bounds,
exact seam intersection with `S_lower`, and finite top-cap double points! -/
theorem build
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmTwoRoundCapBranchData b S_lower) (hb_sub : Set.range b.map ⊆ S_lower) :
    ∃ G : SmoothModelGrope4D b 1,
      G.bodyCarrier ⊆ B.bodyEnv ∧
      G.openCapsCarrier ⊆ B.openCapsEnv ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) := by
  cases B with
  | embedded C hInj hOpen =>
    obtain ⟨G, hG_car, hG_seam, hG_open, hfA, hfB⟩ :=
      swarm_guide_stage2_branch_of_embedded_cap C hInj hb_sub hOpen
    exact ⟨G, subset_union_left.trans hG_car, hG_open, hG_seam, hfA, hfB⟩
  | punctured C g hg u δ hδ0 hu_in hu_disj hC_inj torusMap torusOpenDom htor_open htor_cd
      htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter hseam_open
      bA bB hbA hbB CA CB hCA hCB hfA hfB hC_low htor_low =>
    obtain ⟨G, hBody, hSeam, hOpen, hfinA, hfinB⟩ :=
      swarm_guide_stage2_branch_of_punctured_cap C hg u δ hδ0 hu_in hu_disj hC_inj
        torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
        seamParam hseam_glue hbase_inter hseam_open bA bB hbA hbB CA CB hCA hCB hfA hfB
        hb_sub hC_low htor_low
    exact ⟨G, hBody.subset, hOpen.subset, hSeam, hfinA, hfinB⟩

omit [SecondCountableTopology M] in
/-- Star-union diameter control for a punctured Stage-2 cap branch: if the punctured base has
`swarmTwoRoundBranchSubRadius η_branch` diameter and every attached torus and top-cap framing has
`swarmTwoRoundTopCapRadius η_branch` diameter, then `B.bodyEnv ∪ B.openCapsEnv` has diameter
`η_branch`! -/
theorem small_of_pieces
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    {η_branch : ControlRadius}
    (B : SwarmTwoRoundCapBranchData b S_lower)
    (hSmall : match B with
      | .embedded C _ _ => HasControlDiameter r η_branch (Set.range C.disc.framing)
      | .punctured C _ _ u δ _ _ _ _ torusMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
          HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch)
            (C.disc.framing '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖}) ∧
          (∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch)
            (torusMap j '' modelPuncturedTorus4D)) ∧
          (∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch)
            (Set.range (CA j).disc.framing)) ∧
          (∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch)
            (Set.range (CB j).disc.framing))) :
    HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  cases B with
  | embedded C hInj hOpen =>
    refine hSmall.mono (union_subset Subset.rfl (Set.image_subset_range _ _))
  | punctured C g hg u δ hδ0 hu_in hu_disj hC_inj torusMap torusOpenDom htor_open htor_cd
      htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter hseam_open
      bA bB hbA hbB CA CB hCA hCB hfA hfB hC_low htor_low =>
    obtain ⟨hBase, hTor, hCA_sm, hCB_sm⟩ := hSmall
    let baseSet : Set M :=
      C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}
    let cluster (j : Fin g) : Set M :=
      torusMap j '' modelPuncturedTorus4D ∪
        Set.range (CA j).disc.framing ∪ Set.range (CB j).disc.framing
    have hCluster_small (j : Fin g) :
        HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (cluster j) := by
      let sub : Bool → Set M := fun isB =>
        if isB then Set.range (CB j).disc.framing else Set.range (CA j).disc.framing
      have hSub_sm : ∀ isB : Bool, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (sub isB) := by
        rintro (_ | _)
        · exact hCA_sm j
        · exact hCB_sm j
      have hSub_meet : ∀ isB : Bool, (torusMap j '' modelPuncturedTorus4D ∩ sub isB).Nonempty := by
        let p₀ : attachingRegion :=
          ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
        rintro (_ | _)
        · refine ⟨(bA j).map p₀, ?_, ?_⟩
          · rw [hbA j p₀]; exact ⟨torusBasisAMap p₀, swarmTwoRound_torusBasisAMap_mem p₀, rfl⟩
          · exact ⟨p₀.1, (CA j).disc.agrees_boundary p₀⟩
        · refine ⟨(bB j).map p₀, ?_, ?_⟩
          · rw [hbB j p₀]; exact ⟨torusBasisBMap p₀, swarmTwoRound_torusBasisBMap_mem p₀, rfl⟩
          · exact ⟨p₀.1, (CB j).disc.agrees_boundary p₀⟩
      refine (hasControlDiameter_star_union (hTor j) hSub_sm hSub_meet).mono ?_
      rintro y ((hyT | hyA) | hyB)
      · exact Or.inl hyT
      · exact Or.inr (mem_iUnion.mpr ⟨false, hyA⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨true, hyB⟩)
    have hCluster_meet (j : Fin g) : (baseSet ∩ cluster j).Nonempty := by
      let p₀ : attachingRegion :=
        ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
      let q : StandardHandle :=
        (⟨u j + δ j • (p₀.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • (p₀.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p₀.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
                mem_sphere_zero_iff_norm.mp p₀.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p₀.1.2)
      have hq_base : C.disc.extMap (handleToEuc4 q) ∈
          C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}) := by
        refine ⟨handleToEuc4 q, ⟨q, ?_, rfl⟩, rfl⟩
        change ‖u j + δ j • (p₀.1.1 : Euc2) - u j‖ = δ j
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp p₀.2, mul_one]
      rw [← hbase_inter j] at hq_base
      refine ⟨C.disc.extMap (handleToEuc4 q), ?_, Or.inl (Or.inl hq_base.2)⟩
      rcases hq_base.1 with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
      exact ⟨p, hp, (C.disc.extMap_eq p).symm.trans hEq⟩
    refine (hasControlDiameter_star_union hBase hCluster_small hCluster_meet).mono ?_
    rintro y ((hyB | hyTor) | (hOA | hOB))
    · exact Or.inl hyB
    · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩)
    · rcases mem_iUnion.mp hOA with ⟨j, ⟨p, _, rfl⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inr ⟨p, rfl⟩)⟩)
    · rcases mem_iUnion.mp hOB with ⟨j, ⟨p, _, rfl⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr ⟨p, rfl⟩⟩)

end SwarmTwoRoundCapBranchData

/-- **Global Multi-Punctured Stage-2 Resolution Package (`SwarmTwoRoundBranchResolution`)**:
Provides a `SwarmTwoRoundCapBranchData` (either `.embedded` or `g ≥ 1` `.punctured`!) for every
`.parallelTorus` A/B basis boundary of `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (`.localFill`
punctures are handled automatically via `SwarmLocalPunctureFill`!), with pairwise body disjointness,
open-cap/body avoidance, collar clearance, and control diameter `η_branch`. -/
structure SwarmTwoRoundBranchResolution
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmTwoRoundCapBranchData ((S1.T k).stage.toThickened.basisA j) (S1.T k).stage.toThickened.thickening
  branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmTwoRoundCapBranchData ((S1.T k).stage.toThickened.basisB j) (S1.T k).stage.toThickened.thickening
  /-- Pairwise disjointness of all `.parallelTorus` Stage-2 branch body envelopes (same or different `k`, A or B). -/
  parBodies_pw :
    Pairwise fun (x y : Σ k : Qv.Q.S.κ,
        {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (hG_eq k))}) =>
      Disjoint
        (match x.2.1, x.2.2 with
          | .inl j, h => (branchA x.1 j h).bodyEnv
          | .inr j, h => (branchB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with
          | .inl j, h => (branchA y.1 j h).bodyEnv
          | .inr j, h => (branchB y.1 j h).bodyEnv)
  /-- Every `.parallelTorus` Stage-2 branch body avoids all foreign Stage-1 thickenings. -/
  parBody_disj_foreign_stage1 : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (branchA k j h).bodyEnv (S1.T l).stage.toThickened.thickening ∧
      Disjoint (branchB k j h).bodyEnv (S1.T l).stage.toThickened.thickening
  /-- Every `.parallelTorus` Stage-2 branch body AND open caps avoid all `.localFill` open balls. -/
  par_disj_localFill : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
    (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁))) (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint ((branchA k₁ j₁ h₁).bodyEnv ∪ (branchA k₁ j₁ h₁).openCapsEnv) LB ∧
        Disjoint ((branchB k₁ j₁ h₁).bodyEnv ∪ (branchB k₁ j₁ h₁).openCapsEnv) LB
    | .parallelTorus .. => True
  /-- Every `.parallelTorus` Stage-2 branch open caps avoid ALL Stage-1 thickenings and ALL
  `.parallelTorus` Stage-2 branch bodies (own and foreign, A and B)! -/
  parOpenCaps_disj_stage1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (branchA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (branchB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  parOpenCaps_disj_parBodies : ∀ (k₁ k₂ : Qv.Q.S.κ)
    (j₁ : Fin (S1.T k₁).stage.toThickened.genus) (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁)))
    (j₂ : Fin (S1.T k₂).stage.toThickened.genus) (h₂ : S1.isParTorus k₂ (j₂.cast (hG_eq k₂))),
    Disjoint (branchA k₁ j₁ h₁).openCapsEnv (branchA k₂ j₂ h₂).bodyEnv ∧
    Disjoint (branchA k₁ j₁ h₁).openCapsEnv (branchB k₂ j₂ h₂).bodyEnv ∧
    Disjoint (branchB k₁ j₁ h₁).openCapsEnv (branchA k₂ j₂ h₂).bodyEnv ∧
    Disjoint (branchB k₁ j₁ h₁).openCapsEnv (branchB k₂ j₂ h₂).bodyEnv
  /-- Own and foreign outer-collar clearance for all `.parallelTorus` Stage-2 branches. -/
  parOwnCollar : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    Disjoint ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  parForeignCollar : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      Disjoint ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)
  /-- Control diameter `η_branch` for every `.parallelTorus` Stage-2 branch envelope. -/
  parSmall : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    HasControlDiameter r η_branch ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv) ∧
    HasControlDiameter r η_branch ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)

open Classical in
/-- Ambient body envelope of branch `(k, j, isB)` under `R : SwarmTwoRoundBranchResolution S1 η_branch`:
the local filling ball for `.localFill` punctures, or `(R.branchA/B).bodyEnv` for `.parallelTorus`. -/
def SwarmTwoRoundBranchResolution.totalBodyEnv
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (R : SwarmTwoRoundBranchResolution S1 η_branch)
    (k : Qv.Q.S.κ) (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) :
    Set M :=
  match i with
  | .inl j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then
        (R.branchA k j h).bodyEnv
      else
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
          (p.2 : Euc 2) ∈ OpenD2})
  | .inr j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then
        (R.branchB k j h).bodyEnv
      else
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
          (p.2 : Euc 2) ∈ OpenD2})

open Classical in
/-- Ambient open-caps envelope of branch `(k, j, isB)` under `R : SwarmTwoRoundBranchResolution S1 η_branch`. -/
def SwarmTwoRoundBranchResolution.totalOpenCapsEnv
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (R : SwarmTwoRoundBranchResolution S1 η_branch)
    (k : Qv.Q.S.κ) (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) :
    Set M :=
  match i with
  | .inl j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then
        (R.branchA k j h).openCapsEnv
      else
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
          (p.2 : Euc 2) ∈ OpenD2})
  | .inr j =>
      if h : S1.isParTorus k (j.cast (R.hG_eq k)) then
        (R.branchB k j h).openCapsEnv
      else
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
          (p.2 : Euc 2) ∈ OpenD2})

private lemma SwarmTwoRoundBranchResolution.totalBodyEnv_inl_pos
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalBodyEnv k (.inl j) = (R.branchA k j h).bodyEnv := by
  unfold totalBodyEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalBodyEnv_inr_pos
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalBodyEnv k (.inr j) = (R.branchB k j h).bodyEnv := by
  unfold totalBodyEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalBodyEnv_inl_neg
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : ¬ S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalBodyEnv k (.inl j) =
      (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := by
  unfold totalBodyEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalBodyEnv_inr_neg
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : ¬ S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalBodyEnv k (.inr j) =
      (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := by
  unfold totalBodyEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalOpenCapsEnv_inl_pos
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalOpenCapsEnv k (.inl j) = (R.branchA k j h).openCapsEnv := by
  unfold totalOpenCapsEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalOpenCapsEnv_inr_pos
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalOpenCapsEnv k (.inr j) = (R.branchB k j h).openCapsEnv := by
  unfold totalOpenCapsEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalOpenCapsEnv_inl_neg
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : ¬ S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalOpenCapsEnv k (.inl j) =
      (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := by
  unfold totalOpenCapsEnv; dsimp only; split_ifs; rfl

private lemma SwarmTwoRoundBranchResolution.totalOpenCapsEnv_inr_neg
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift} (R : SwarmTwoRoundBranchResolution S1 η_branch)
    {k : Qv.Q.S.κ} {j : Fin (S1.T k).stage.toThickened.genus}
    (h : ¬ S1.isParTorus k (j.cast (R.hG_eq k))) :
    R.totalOpenCapsEnv k (.inr j) =
      (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (R.hG_eq k))‖ < (S1.δ k).1 (j.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := by
  unfold totalOpenCapsEnv; dsimp only; split_ifs; rfl

/-- **Master General Multi-Punctured Stage-2 Branch Assembler (`swarm_twoRound_stage2_of_punctured_branches`)**:
Given ANY `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (mixing `.localFill` and general non-embedded
`.parallelTorus` punctures) and `R : SwarmTwoRoundBranchResolution S1 η_branch`, unconditionally
builds `S2 : SwarmTorusStage2BranchHandoff S1 η_branch` using `SwarmLocalPunctureFill`, Engine A
(`swarm_guide_stage2_branch_of_embedded_cap`), and Engine B
(`swarm_guide_stage2_branch_of_punctured_cap`, preserving `doublePoints.Finite`!), exposing exact
body and open-cap envelope containment! -/
theorem swarm_twoRound_stage2_of_punctured_branches
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (hLoopLe : ∀ t, stage4LoopFillRadius_A3 η t ≤ η_branch t)
    (R : SwarmTwoRoundBranchResolution S1 η_branch) :
    ∃ S2 : SwarmTorusStage2BranchHandoff S1 η_branch,
      (∀ k j, (S2.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
      (∀ k j, (S2.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) ∧
      (∀ k j, (S2.GA k j).carrier ⊆ R.totalBodyEnv k (.inl j) ∪ R.totalOpenCapsEnv k (.inl j)) ∧
      (∀ k j, (S2.GB k j).carrier ⊆ R.totalBodyEnv k (.inr j) ∪ R.totalOpenCapsEnv k (.inr j)) := by
  classical
  -- Helper: height-1 grope `carrier ⊆ bodyCarrier ∪ openCapsCarrier`!
  have hCar_sub_bo : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1), G.carrier ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
    intro b' G y hy
    rcases hy with hyB | (hA | hB)
    · exact Or.inl hyB
    · rcases mem_iUnion.mp hA with ⟨l, p, rfl⟩
      by_cases hp : (p.1 : Euc 2) ∈ OpenD2
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨l, ⟨p, hp, rfl⟩⟩))
      · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
        have hb : (G.childA l).disc.framing p ∈ Set.range (G.stage.toThickened.basisA l).map :=
          ⟨q, ((G.childA l).disc.agrees_boundary q).symm⟩
        exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hb⟩)))
    · rcases mem_iUnion.mp hB with ⟨l, p, rfl⟩
      by_cases hp : (p.1 : Euc 2) ∈ OpenD2
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, ⟨p, hp, rfl⟩⟩))
      · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
        have hb : (G.childB l).disc.framing p ∈ Set.range (G.stage.toThickened.basisB l).map :=
          ⟨q, ((G.childB l).disc.agrees_boundary q).symm⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hb⟩))
  -- Extract basis properties of `S1.T k` using `R.hG_eq k`!
  have hStage1_props (k : Qv.Q.S.κ) :
      (S1.T k).stage.toThickened.thickening =
        S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisA (j.cast (R.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisB (j.cast (R.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisBMap p)) := by
    obtain ⟨hG', hTh, hA, hB⟩ := S1.stage1_basis_props k
    exact ⟨hTh, hA, hB⟩
  -- Build `(GA k j, GB k j)` per `(k, j)`!
  have hBuild (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      ∃ (GA : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisA j) 1)
        (GB : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisB j) 1),
        GA.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening =
          Set.range ((S1.T k).stage.toThickened.basisA j).map ∧
        GB.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening =
          Set.range ((S1.T k).stage.toThickened.basisB j).map ∧
        GA.bodyCarrier ⊆ R.totalBodyEnv k (.inl j) ∧
        GB.bodyCarrier ⊆ R.totalBodyEnv k (.inr j) ∧
        GA.openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j) ∧
        GB.openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j) ∧
        (¬ S1.isParTorus k (j.cast (R.hG_eq k)) →
          Disjoint GA.carrier GB.carrier ∧
          Disjoint GA.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
          Disjoint GB.openCapsCarrier (S1.T k).stage.toThickened.thickening) ∧
        (∀ l, (GA.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GA.childB l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childB l).disc.doublePoints.Finite) := by
    let j0 : Fin (S1.C k).g := j.cast (R.hG_eq k)
    have hcast : j0.cast (R.hG_eq k).symm = j := Fin.ext rfl
    by_cases hpar : S1.isParTorus k j0
    · obtain ⟨GA, hGA_b, hGA_o, hGA_s, hfAA, hfAB⟩ :=
        (R.branchA k j hpar).build ((S1.T k).stage.toThickened.basisA_subset j)
      obtain ⟨GB, hGB_b, hGB_o, hGB_s, hfBA, hfBB⟩ :=
        (R.branchB k j hpar).build ((S1.T k).stage.toThickened.basisB_subset j)
      refine ⟨GA, GB, hGA_s, hGB_s, ?_, ?_, ?_, ?_, fun hn => False.elim (hn hpar), hfAA, hfAB, hfBA, hfBB⟩
      · rwa [R.totalBodyEnv_inl_pos hpar]
      · rwa [R.totalBodyEnv_inr_pos hpar]
      · rwa [R.totalOpenCapsEnv_inl_pos hpar]
      · rwa [R.totalOpenCapsEnv_inr_pos hpar]
    · obtain ⟨hTh, hA_eq, hB_eq⟩ := hStage1_props k
      cases hk : S1.kind k j0 with
      | parallelTorus _ _ _ _ _ _ _ _ _ =>
        exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill V fill htor_eq hret hoth _ _ _ =>
        have hbA : fill.bA = (S1.T k).stage.toThickened.basisA j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbA_map p
          have h2 := hA_eq j0 p
          rw [hcast, htor_eq] at h2
          exact h1.trans h2.symm
        have hbB : fill.bB = (S1.T k).stage.toThickened.basisB j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbB_map p
          have h2 := hB_eq j0 p
          rw [hcast, htor_eq] at h2
          exact h1.trans h2.symm
        let GA := grope1CastBoundary hbA fill.GA
        let GB := grope1CastBoundary hbB fill.GB
        have hGA_car : GA.carrier = fill.GA.carrier := grope1CastBoundary_carrier hbA fill.GA
        have hGB_car : GB.carrier = fill.GB.carrier := grope1CastBoundary_carrier hbB fill.GB
        have hGA_body : GA.bodyCarrier = fill.GA.bodyCarrier := grope1CastBoundary_bodyCarrier hbA fill.GA
        have hGB_body : GB.bodyCarrier = fill.GB.bodyCarrier := grope1CastBoundary_bodyCarrier hbB fill.GB
        have hGA_open : GA.openCapsCarrier = fill.GA.openCapsCarrier :=
          grope1CastBoundary_openCapsCarrier hbA fill.GA
        have hGB_open : GB.openCapsCarrier = fill.GB.openCapsCarrier :=
          grope1CastBoundary_openCapsCarrier hbB fill.GB
        refine ⟨GA, GB, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩,
          grope1CastBoundary_finiteA hbA fill.GA fill.hGA_finA,
          grope1CastBoundary_finiteB hbA fill.GA fill.hGA_finB,
          grope1CastBoundary_finiteA hbB fill.GB fill.hGB_finA,
          grope1CastBoundary_finiteB hbB fill.GB fill.hGB_finB⟩
        · rw [hGA_body, hTh]
          refine subset_antisymm ?_ ?_
          · rintro y ⟨hyB, hyRet | hyTorU⟩
            · exact (Set.disjoint_left.mp hret (fill.hGA_sub (Or.inl hyB)) hyRet).elim
            · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
              by_cases hlj : l = j0
              · rw [hlj, htor_eq] at hyTor
                have hmem : y ∈ fill.GA.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
                rw [fill.hGA_seam, hbA] at hmem; exact hmem
              · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGA_sub (Or.inl hyB)) hyTor).elim
          · intro y hy
            have h1 : y ∈ fill.GA.bodyCarrier := by
              rw [← hGA_body]
              exact (GA.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy
            have h2 := (S1.T k).stage.toThickened.basisA_subset j hy
            rw [hTh] at h2; exact ⟨h1, h2⟩
        · rw [hGB_body, hTh]
          refine subset_antisymm ?_ ?_
          · rintro y ⟨hyB, hyRet | hyTorU⟩
            · exact (Set.disjoint_left.mp hret (fill.hGB_sub (Or.inl hyB)) hyRet).elim
            · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
              by_cases hlj : l = j0
              · rw [hlj, htor_eq] at hyTor
                have hmem : y ∈ fill.GB.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
                rw [fill.hGB_seam, hbB] at hmem; exact hmem
              · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGB_sub (Or.inl hyB)) hyTor).elim
          · intro y hy
            have h1 : y ∈ fill.GB.bodyCarrier := by
              rw [← hGB_body]
              exact (GB.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy
            have h2 := (S1.T k).stage.toThickened.basisB_subset j hy
            rw [hTh] at h2; exact ⟨h1, h2⟩
        · rw [R.totalBodyEnv_inl_neg hpar, hGA_body]; exact subset_union_left.trans fill.hGA_sub
        · rw [R.totalBodyEnv_inr_neg hpar, hGB_body]; exact subset_union_left.trans fill.hGB_sub
        · rw [R.totalOpenCapsEnv_inl_neg hpar, hGA_open]
          exact (swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub
        · rw [R.totalOpenCapsEnv_inr_neg hpar, hGB_open]
          exact (swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub
        · rw [hGA_car, hGB_car]; exact fill.hGA_GB_disj
        · rw [hGA_open, hTh]
          refine Disjoint.union_right
            (hret.mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGA_openCaps_disj_torus
          · exact (hoth l hlj).mono_left
              ((swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub)
        · rw [hGB_open, hTh]
          refine Disjoint.union_right
            (hret.mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGB_openCaps_disj_torus
          · exact (hoth l hlj).mono_left
              ((swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub)
  choose GA GB hSeamA hSeamB hBodyA hBodyB hOpenA hOpenB hLocExtra hfAA hfAB hfBA hfBB using hBuild
  -- Clean specialized containment helpers (no dependent casts or `▸` unification overhead!):
  have hBodyA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).bodyCarrier ⊆ (R.branchA k a h).bodyEnv := fun k a h => by
    have := hBodyA k a; rwa [R.totalBodyEnv_inl_pos h] at this
  have hBodyB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).bodyCarrier ⊆ (R.branchB k a h).bodyEnv := fun k a h => by
    have := hBodyB k a; rwa [R.totalBodyEnv_inr_pos h] at this
  have hBodyA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := fun k a h => by
    have := hBodyA k a; rwa [R.totalBodyEnv_inl_neg h] at this
  have hBodyB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).bodyCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := fun k a h => by
    have := hBodyB k a; rwa [R.totalBodyEnv_inr_neg h] at this
  have hOpenA_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).openCapsCarrier ⊆ (R.branchA k a h).openCapsEnv := fun k a h => by
    have := hOpenA k a; rwa [R.totalOpenCapsEnv_inl_pos h] at this
  have hOpenB_par : ∀ k a (h : S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).openCapsCarrier ⊆ (R.branchB k a h).openCapsEnv := fun k a h => by
    have := hOpenB k a; rwa [R.totalOpenCapsEnv_inr_pos h] at this
  have hOpenA_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GA k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := fun k a h => by
    have := hOpenA k a; rwa [R.totalOpenCapsEnv_inl_neg h] at this
  have hOpenB_loc : ∀ k a (h : ¬ S1.isParTorus k (a.cast (R.hG_eq k))),
      (GB k a).openCapsCarrier ⊆ (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u (a.cast (R.hG_eq k))‖ < (S1.δ k).1 (a.cast (R.hG_eq k)) ∧
        (p.2 : Euc 2) ∈ OpenD2}) := fun k a h => by
    have := hOpenB k a; rwa [R.totalOpenCapsEnv_inr_neg h] at this
  -- Helper: branch body disjointness for ANY two distinct global indices `(k₁, i₁) ≠ (k₂, i₂)`!
  have hBodyPw :
      Pairwise fun (x y : Σ k : Qv.Q.S.κ,
          Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) =>
        Disjoint
          (Sum.elim (fun j => (GA x.1 j).bodyCarrier) (fun j => (GB x.1 j).bodyCarrier) x.2)
          (Sum.elim (fun j => (GA y.1 j).bodyCarrier) (fun j => (GB y.1 j).bodyCarrier) y.2) := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
    let j₁ := Sum.elim id id i₁
    let j₂ := Sum.elim id id i₂
    by_cases hp1 : S1.isParTorus k₁ (j₁.cast (R.hG_eq k₁)) <;>
      by_cases hp2 : S1.isParTorus k₂ (j₂.cast (R.hG_eq k₂))
    · have hne' : (⟨k₁, ⟨i₁, hp1⟩⟩ : Σ k : Qv.Q.S.κ,
          {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
            S1.isParTorus k ((Sum.elim id id i).cast (R.hG_eq k))}) ≠ ⟨k₂, ⟨i₂, hp2⟩⟩ := by
        intro h
        have hk : k₁ = k₂ := congrArg Sigma.fst h
        subst hk
        have hi : i₁ = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
        subst hi; exact hne rfl
      have hdisj := @R.parBodies_pw ⟨k₁, ⟨i₁, hp1⟩⟩ ⟨k₂, ⟨i₂, hp2⟩⟩ hne'
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyA_par k₁ a hp1) (hBodyB_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyA_par k₂ b hp2)
      · exact hdisj.mono (hBodyB_par k₁ a hp1) (hBodyB_par k₂ b hp2)
    · -- `x` is parallelTorus, `y` is localFill:
      have hpd := R.par_disj_localFill k₁ j₁ hp1 k₂ (j₂.cast (R.hG_eq k₂))
      cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
      | parallelTorus _ _ _ _ _ _ _ _ _ =>
        exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
      | localFill _ _ _ _ _ _ _ _ =>
        simp only [hk2] at hpd
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left) (hBodyA_loc k₂ b hp2)
        · exact hpd.1.mono ((hBodyA_par k₁ a hp1).trans subset_union_left) (hBodyB_loc k₂ b hp2)
        · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left) (hBodyA_loc k₂ b hp2)
        · exact hpd.2.mono ((hBodyB_par k₁ a hp1).trans subset_union_left) (hBodyB_loc k₂ b hp2)
    · -- `x` is localFill, `y` is parallelTorus:
      have hpd := R.par_disj_localFill k₂ j₂ hp2 k₁ (j₁.cast (R.hG_eq k₁))
      cases hk1 : S1.kind k₁ (j₁.cast (R.hG_eq k₁)) with
      | parallelTorus _ _ _ _ _ _ _ _ _ =>
        exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
      | localFill _ _ _ _ _ _ _ _ =>
        simp only [hk1] at hpd
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · exact hpd.1.symm.mono (hBodyA_loc k₁ a hp1) ((hBodyA_par k₂ b hp2).trans subset_union_left)
        · exact hpd.2.symm.mono (hBodyA_loc k₁ a hp1) ((hBodyB_par k₂ b hp2).trans subset_union_left)
        · exact hpd.1.symm.mono (hBodyB_loc k₁ a hp1) ((hBodyA_par k₂ b hp2).trans subset_union_left)
        · exact hpd.2.symm.mono (hBodyB_loc k₁ a hp1) ((hBodyB_par k₂ b hp2).trans subset_union_left)
    · -- Both `x` and `y` are localFill:
      by_cases hkj : (⟨k₁, j₁.cast (R.hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) = ⟨k₂, j₂.cast (R.hG_eq k₂)⟩
      · have hk : k₁ = k₂ := congrArg Sigma.fst hkj
        subst hk
        have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
        · dsimp only [j₁, j₂] at hj; subst hj
          exact (hLocExtra k₁ a hp1).1.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj
          exact (hLocExtra k₁ a hp1).1.symm.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
      · have hloc := S1.localFill_pw k₁ (j₁.cast (R.hG_eq k₁)) k₂ (j₂.cast (R.hG_eq k₂)) hkj
        cases hk1 : S1.kind k₁ (j₁.cast (R.hG_eq k₁)) with
        | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
        | localFill _ _ _ _ _ _ _ _ =>
          cases hk2 : S1.kind k₂ (j₂.cast (R.hG_eq k₂)) with
          | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill _ _ _ _ _ _ _ _ =>
            simp only [hk1, hk2] at hloc
            rcases i₁ with a | a <;> rcases i₂ with b | b
            · exact hloc.mono (hBodyA_loc k₁ a hp1) (hBodyA_loc k₂ b hp2)
            · exact hloc.mono (hBodyA_loc k₁ a hp1) (hBodyB_loc k₂ b hp2)
            · exact hloc.mono (hBodyB_loc k₁ a hp1) (hBodyA_loc k₂ b hp2)
            · exact hloc.mono (hBodyB_loc k₁ a hp1) (hBodyB_loc k₂ b hp2)
  -- Helper: self open-caps avoid self body for any height-1 grope!
  have hOpenAvoidSelf : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1), Disjoint G.openCapsCarrier G.bodyCarrier := fun G => by
    rw [swarmGuide_height1_bodyCarrier_eq]
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inl r)).mono_right (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inr r)).mono_right (subset_union_left.trans subset_union_left))
  -- Assemble `S2 : SwarmTorusStage2BranchHandoff S1 η_branch`!
  refine ⟨{
    GA := GA
    GB := GB
    seamA := hSeamA
    seamB := hSeamB
    branchBodiesDisjoint_global := hBodyPw
    branchBodyDisjointForeignStage1 := fun k l hkl i => ?_
    openCapsAvoidAllBodies := fun k l i => ?_
    finiteAA := hfAA
    finiteAB := hfAB
    finiteBA := hfBA
    finiteBB := hfBB
    branchOwnCollar := fun k i => ?_
    branchForeignCollar := fun k l hkl i => ?_
    branchSmall := fun k i => ?_ },
    hBodyA, hBodyB, hOpenA, hOpenB,
    fun k j => (hCar_sub_bo (GA k j)).trans (union_subset_union (hBodyA k j) (hOpenA k j)),
    fun k j => (hCar_sub_bo (GB k j)).trans (union_subset_union (hBodyB k j) (hOpenB k j))⟩
  · -- `branchBodyDisjointForeignStage1`:
    let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).1.mono_left (hBodyA_par k a hpar)
      · exact (R.parBody_disj_foreign_stage1 k l hkl a hpar).2.mono_left (hBodyB_par k a hpar)
    · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (R.hG_eq k))
      cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ _ _ =>
        simp only [hk] at hlf
        rw [(hStage1_props l).1]
        rcases i with a | a
        · exact hlf.mono_left (hBodyA_loc k a hpar)
        · exact hlf.mono_left (hBodyB_loc k a hpar)
  · -- `openCapsAvoidAllBodies`:
    let j₁ := Sum.elim id id i
    by_cases hp1 : S1.isParTorus k (j₁.cast (R.hG_eq k))
    · -- Open caps of a `.parallelTorus` branch avoid Stage-1 `l` AND all Stage-2 bodies on `l`!
      have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        rcases i with a | a
        · exact (R.parOpenCaps_disj_stage1 k l a hp1).1.mono_left (hOpenA_par k a hp1)
        · exact (R.parOpenCaps_disj_stage1 k l a hp1).2.mono_left (hOpenB_par k a hp1)
      have hA_l : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (⋃ j, (GA l j).bodyCarrier) := by
        refine disjoint_iUnion_right.mpr fun j₂ => ?_
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · rcases i with a | a
          · exact (R.parOpenCaps_disj_parBodies k l a hp1 j₂ hp2).1.mono
              (hOpenA_par k a hp1) (hBodyA_par l j₂ hp2)
          · exact (R.parOpenCaps_disj_parBodies k l a hp1 j₂ hp2).2.2.1.mono
              (hOpenB_par k a hp1) (hBodyA_par l j₂ hp2)
        · have hpd := R.par_disj_localFill k j₁ hp1 l (j₂.cast (R.hG_eq l))
          cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
          | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill _ _ _ _ _ _ _ _ =>
            simp only [hk2] at hpd
            rcases i with a | a
            · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right) (hBodyA_loc l j₂ hp2)
            · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right) (hBodyA_loc l j₂ hp2)
      have hB_l : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (⋃ j, (GB l j).bodyCarrier) := by
        refine disjoint_iUnion_right.mpr fun j₂ => ?_
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · rcases i with a | a
          · exact (R.parOpenCaps_disj_parBodies k l a hp1 j₂ hp2).2.1.mono
              (hOpenA_par k a hp1) (hBodyB_par l j₂ hp2)
          · exact (R.parOpenCaps_disj_parBodies k l a hp1 j₂ hp2).2.2.2.mono
              (hOpenB_par k a hp1) (hBodyB_par l j₂ hp2)
        · have hpd := R.par_disj_localFill k j₁ hp1 l (j₂.cast (R.hG_eq l))
          cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
          | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill _ _ _ _ _ _ _ _ =>
            simp only [hk2] at hpd
            rcases i with a | a
            · exact hpd.1.mono ((hOpenA_par k a hp1).trans subset_union_right) (hBodyB_loc l j₂ hp2)
            · exact hpd.2.mono ((hOpenB_par k a hp1).trans subset_union_right) (hBodyB_loc l j₂ hp2)
      exact Disjoint.union_right (Disjoint.union_right hS1 hA_l) hB_l
    · -- Open caps of a `.localFill` branch avoid Stage-1 `l` AND all Stage-2 bodies on `l`!
      have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
        by_cases hkl : k = l
        · subst hkl
          rcases i with a | a
          · exact (hLocExtra k a hp1).2.1
          · exact (hLocExtra k a hp1).2.2
        · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
          | localFill _ _ _ _ _ _ _ _ =>
            simp only [hk1] at hlf
            rw [(hStage1_props l).1]
            rcases i with a | a
            · exact hlf.mono_left (hOpenA_loc k a hp1)
            · exact hlf.mono_left (hOpenB_loc k a hp1)
      have hLoc_disj_other : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
          Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
            (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
        intro i₂
        let j₂ := Sum.elim id id i₂
        by_cases hp2 : S1.isParTorus l (j₂.cast (R.hG_eq l))
        · have hpd := R.par_disj_localFill l j₂ hp2 k (j₁.cast (R.hG_eq k))
          cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
          | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
          | localFill _ _ _ _ _ _ _ _ =>
            simp only [hk1] at hpd
            rcases i with a | a <;> rcases i₂ with b | b
            · exact hpd.1.symm.mono (hOpenA_loc k a hp1) ((hBodyA_par l b hp2).trans subset_union_left)
            · exact hpd.2.symm.mono (hOpenA_loc k a hp1) ((hBodyB_par l b hp2).trans subset_union_left)
            · exact hpd.1.symm.mono (hOpenB_loc k a hp1) ((hBodyA_par l b hp2).trans subset_union_left)
            · exact hpd.2.symm.mono (hOpenB_loc k a hp1) ((hBodyB_par l b hp2).trans subset_union_left)
        · by_cases hkj : (⟨k, j₁.cast (R.hG_eq k)⟩ : Σ m, Fin (S1.C m).g) = ⟨l, j₂.cast (R.hG_eq l)⟩
          · have hk : k = l := congrArg Sigma.fst hkj
            subst hk
            have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
            rcases i with a | a <;> rcases i₂ with b | b
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GA k a)
            · dsimp only [j₁, j₂] at hj; subst hj
              exact (hLocExtra k a hp1).1.mono (swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj
              exact (hLocExtra k a hp1).1.symm.mono (swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
            · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GB k a)
          · have hloc := S1.localFill_pw k (j₁.cast (R.hG_eq k)) l (j₂.cast (R.hG_eq l)) hkj
            cases hk1 : S1.kind k (j₁.cast (R.hG_eq k)) with
            | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp1 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
            | localFill _ _ _ _ _ _ _ _ =>
              cases hk2 : S1.kind l (j₂.cast (R.hG_eq l)) with
              | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hp2 (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
              | localFill _ _ _ _ _ _ _ _ =>
                simp only [hk1, hk2] at hloc
                rcases i with a | a <;> rcases i₂ with b | b
                · exact hloc.mono (hOpenA_loc k a hp1) (hBodyA_loc l b hp2)
                · exact hloc.mono (hOpenA_loc k a hp1) (hBodyB_loc l b hp2)
                · exact hloc.mono (hOpenB_loc k a hp1) (hBodyA_loc l b hp2)
                · exact hloc.mono (hOpenB_loc k a hp1) (hBodyB_loc l b hp2)
      exact Disjoint.union_right (Disjoint.union_right hS1
        (disjoint_iUnion_right.mpr fun j => hLoc_disj_other (.inl j)))
        (disjoint_iUnion_right.mpr fun j => hLoc_disj_other (.inr j))
  · -- `branchOwnCollar`:
    let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parOwnCollar k a hpar).1.mono_left (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parOwnCollar k a hpar).2.mono_left (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ hown _ _ =>
        rcases i with a | a
        · exact hown.mono_left (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact hown.mono_left (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))
  · -- `branchForeignCollar`:
    let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parForeignCollar k l hkl a hpar).1.mono_left (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parForeignCollar k l hkl a hpar).2.mono_left (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ hfor _ =>
        rcases i with a | a
        · exact (hfor l hkl.symm).mono_left (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hfor l hkl.symm).mono_left (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))
  · -- `branchSmall`:
    let j := Sum.elim id id i
    by_cases hpar : S1.isParTorus k (j.cast (R.hG_eq k))
    · rcases i with a | a
      · exact (R.parSmall k a hpar).1.mono (union_subset_union (hBodyA_par k a hpar) (hOpenA_par k a hpar))
      · exact (R.parSmall k a hpar).2.mono (union_subset_union (hBodyB_par k a hpar) (hOpenB_par k a hpar))
    · cases hk : S1.kind k (j.cast (R.hG_eq k)) with
      | parallelTorus _ _ _ _ _ _ _ _ _ => exact False.elim (hpar (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill _ _ _ _ _ _ _ hsm =>
        rcases i with a | a
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyA_loc k a hpar) (hOpenA_loc k a hpar))
        · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (union_subset (hBodyB_loc k a hpar) (hOpenB_loc k a hpar))

end GeneralPuncturedAssembler

/-! ## Section 4: Round-2 Body-Preserving Stage-2 Top-Cap Replacement Engine -/

section TopCapReplacement

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Open framed cap image `C.disc.framing '' {p | p.1 ∈ OpenD2}`. -/
abbrev swarmTwoRoundOpenCap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) : Set M :=
  C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}

/-- **Round-2 Top-Cap Replacement (`SwarmTorusStage2BranchHandoff.replaceTopCaps`)**:
Replaces the Stage-2 top caps of an existing `S2 : SwarmTorusStage2BranchHandoff S1 η_branch`
(e.g. after Round-2 finger moves push Stage-2 top caps `{C''_p}` off Round-2 Whitney discs in the
complement of all height-2 grope bodies and collars!) while keeping EVERY Stage-1 and Stage-2 body
**literally identical**! -/
def SwarmTorusStage2BranchHandoff.replaceTopCaps
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
    (AA' : ∀ k j l, SmoothCap4D ((S2.GA k j).stage.toThickened.basisA l))
    (AB' : ∀ k j l, SmoothCap4D ((S2.GA k j).stage.toThickened.basisB l))
    (BA' : ∀ k j l, SmoothCap4D ((S2.GB k j).stage.toThickened.basisA l))
    (BB' : ∀ k j l, SmoothCap4D ((S2.GB k j).stage.toThickened.basisB l))
    (hAvoidBodies : ∀ (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      let bodyM := (S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)
      (∀ l, Disjoint (swarmTwoRoundOpenCap (AA' k j l)) bodyM) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (AB' k j l)) bodyM) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (BA' k j l)) bodyM) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (BB' k j l)) bodyM))
    (hFinAA : ∀ k j l, (AA' k j l).disc.doublePoints.Finite)
    (hFinAB : ∀ k j l, (AB' k j l).disc.doublePoints.Finite)
    (hFinBA : ∀ k j l, (BA' k j l).disc.doublePoints.Finite)
    (hFinBB : ∀ k j l, (BB' k j l).disc.doublePoints.Finite)
    (hOwnCollar : ∀ k j,
      let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
      (∀ l, Disjoint (swarmTwoRoundOpenCap (AA' k j l)) ownC) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (AB' k j l)) ownC) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (BA' k j l)) ownC) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (BB' k j l)) ownC))
    (hForeignCollar : ∀ k m, k ≠ m → ∀ j,
      let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
      (∀ l, Disjoint (swarmTwoRoundOpenCap (AA' k j l)) forC) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (AB' k j l)) forC) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (BA' k j l)) forC) ∧
      (∀ l, Disjoint (swarmTwoRoundOpenCap (BB' k j l)) forC))
    (hSmallA : ∀ k j,
      HasControlDiameter r η_branch
        ((S2.GA k j).bodyCarrier ∪
          ((⋃ l, swarmTwoRoundOpenCap (AA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (AB' k j l)))))
    (hSmallB : ∀ k j,
      HasControlDiameter r η_branch
        ((S2.GB k j).bodyCarrier ∪
          ((⋃ l, swarmTwoRoundOpenCap (BA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (BB' k j l))))) :
    SwarmTorusStage2BranchHandoff S1 η_branch :=
  let GA' (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :=
    smoothModelGropeOne_of_basis_caps (S2.GA k j).stage (AA' k j) (AB' k j)
      (fun l => ((hAvoidBodies k k j).1 l).mono_right (by
        rw [← swarmGuide_height1_bodyCarrier_eq (S2.GA k j)]
        exact (subset_iUnion (fun j' => (S2.GA k j').bodyCarrier) j).trans
          (subset_union_right.trans subset_union_left)))
      (fun l => ((hAvoidBodies k k j).2.1 l).mono_right (by
        rw [← swarmGuide_height1_bodyCarrier_eq (S2.GA k j)]
        exact (subset_iUnion (fun j' => (S2.GA k j').bodyCarrier) j).trans
          (subset_union_right.trans subset_union_left)))
  let GB' (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :=
    smoothModelGropeOne_of_basis_caps (S2.GB k j).stage (BA' k j) (BB' k j)
      (fun l => ((hAvoidBodies k k j).2.2.1 l).mono_right (by
        rw [← swarmGuide_height1_bodyCarrier_eq (S2.GB k j)]
        exact (subset_iUnion (fun j' => (S2.GB k j').bodyCarrier) j).trans subset_union_right))
      (fun l => ((hAvoidBodies k k j).2.2.2 l).mono_right (by
        rw [← swarmGuide_height1_bodyCarrier_eq (S2.GB k j)]
        exact (subset_iUnion (fun j' => (S2.GB k j').bodyCarrier) j).trans subset_union_right))
  have hBodyEqA : ∀ k j, (GA' k j).bodyCarrier = (S2.GA k j).bodyCarrier := fun k j => by
    rw [swarmGuide_height1_bodyCarrier_eq, swarmGuide_height1_bodyCarrier_eq]; rfl
  have hBodyEqB : ∀ k j, (GB' k j).bodyCarrier = (S2.GB k j).bodyCarrier := fun k j => by
    rw [swarmGuide_height1_bodyCarrier_eq, swarmGuide_height1_bodyCarrier_eq]; rfl
  { GA := GA'
    GB := GB'
    seamA := fun k j => by rw [hBodyEqA]; exact S2.seamA k j
    seamB := fun k j => by rw [hBodyEqB]; exact S2.seamB k j
    branchBodiesDisjoint_global := fun x y hxy => by
      have h := S2.branchBodiesDisjoint_global hxy
      cases x.2 <;> cases y.2 <;> simpa only [Sum.elim_inl, Sum.elim_inr, hBodyEqA, hBodyEqB] using h
    branchBodyDisjointForeignStage1 := fun k l hkl i => by
      have h := S2.branchBodyDisjointForeignStage1 k l hkl i
      cases i <;> simpa only [Sum.elim_inl, Sum.elim_inr, hBodyEqA, hBodyEqB] using h
    openCapsAvoidAllBodies := fun k l i => by
      have hEqBody : (S1.T l).stage.toThickened.thickening ∪ (⋃ j, (GA' l j).bodyCarrier) ∪
            (⋃ j, (GB' l j).bodyCarrier) =
          (S1.T l).stage.toThickened.thickening ∪ (⋃ j, (S2.GA l j).bodyCarrier) ∪
            (⋃ j, (S2.GB l j).bodyCarrier) := by
        simp only [hBodyEqA, hBodyEqB]
      rw [hEqBody]
      cases i with
      | inl j =>
        exact Disjoint.union_left
          (disjoint_iUnion_left.mpr (hAvoidBodies k l j).1)
          (disjoint_iUnion_left.mpr (hAvoidBodies k l j).2.1)
      | inr j =>
        exact Disjoint.union_left
          (disjoint_iUnion_left.mpr (hAvoidBodies k l j).2.2.1)
          (disjoint_iUnion_left.mpr (hAvoidBodies k l j).2.2.2)
    finiteAA := hFinAA
    finiteAB := hFinAB
    finiteBA := hFinBA
    finiteBB := hFinBB
    branchOwnCollar := fun k i => by
      cases i with
      | inl j =>
        refine Disjoint.union_left ?_ (Disjoint.union_left
          (disjoint_iUnion_left.mpr (hOwnCollar k j).1)
          (disjoint_iUnion_left.mpr (hOwnCollar k j).2.1))
        rw [hBodyEqA]
        exact (S2.branchOwnCollar k (.inl j)).mono_left subset_union_left
      | inr j =>
        refine Disjoint.union_left ?_ (Disjoint.union_left
          (disjoint_iUnion_left.mpr (hOwnCollar k j).2.2.1)
          (disjoint_iUnion_left.mpr (hOwnCollar k j).2.2.2))
        rw [hBodyEqB]
        exact (S2.branchOwnCollar k (.inr j)).mono_left subset_union_left
    branchForeignCollar := fun k l hkl i => by
      cases i with
      | inl j =>
        refine Disjoint.union_left ?_ (Disjoint.union_left
          (disjoint_iUnion_left.mpr (hForeignCollar k l hkl j).1)
          (disjoint_iUnion_left.mpr (hForeignCollar k l hkl j).2.1))
        rw [hBodyEqA]
        exact (S2.branchForeignCollar k l hkl (.inl j)).mono_left subset_union_left
      | inr j =>
        refine Disjoint.union_left ?_ (Disjoint.union_left
          (disjoint_iUnion_left.mpr (hForeignCollar k l hkl j).2.2.1)
          (disjoint_iUnion_left.mpr (hForeignCollar k l hkl j).2.2.2))
        rw [hBodyEqB]
        exact (S2.branchForeignCollar k l hkl (.inr j)).mono_left subset_union_left
    branchSmall := fun k i => by
      cases i with
      | inl j =>
        have hOpenA : (GA' k j).openCapsCarrier =
            (⋃ l, swarmTwoRoundOpenCap (AA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (AB' k j l)) := rfl
        change HasControlDiameter r η_branch ((GA' k j).bodyCarrier ∪ (GA' k j).openCapsCarrier)
        rw [hBodyEqA, hOpenA]
        exact hSmallA k j
      | inr j =>
        have hOpenB : (GB' k j).openCapsCarrier =
            (⋃ l, swarmTwoRoundOpenCap (BA' k j l)) ∪ (⋃ l, swarmTwoRoundOpenCap (BB' k j l)) := rfl
        change HasControlDiameter r η_branch ((GB' k j).bodyCarrier ∪ (GB' k j).openCapsCarrier)
        rw [hBodyEqB, hOpenB]
        exact hSmallB k j }

lemma SwarmTorusStage2BranchHandoff.replaceTopCaps_bodyCarrier_eq
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
    (AA' AB' BA' BB' hAvoid hFinAA hFinAB hFinBA hFinBB hOwn hFor hSmA hSmB) :
    let S2' := S2.replaceTopCaps AA' AB' BA' BB' hAvoid hFinAA hFinAB hFinBA hFinBB hOwn hFor hSmA hSmB
    (∀ k j, (S2'.GA k j).bodyCarrier = (S2.GA k j).bodyCarrier) ∧
    (∀ k j, (S2'.GB k j).bodyCarrier = (S2.GB k j).bodyCarrier) := by
  exact ⟨fun k j => by rw [swarmGuide_height1_bodyCarrier_eq, swarmGuide_height1_bodyCarrier_eq]; rfl,
         fun k j => by rw [swarmGuide_height1_bodyCarrier_eq, swarmGuide_height1_bodyCarrier_eq]; rfl⟩

end TopCapReplacement

#print axioms SwarmTorusStage1NeckHandoff.parTorus_finite_fiber
#print axioms swarm_twoRound_stage1_combined_filled_union
#print axioms swarm_twoRound_exists_fresh_parallel_tori_below_stage1
#print axioms SwarmTwoRoundCapBranchData.build
#print axioms SwarmTwoRoundCapBranchData.small_of_pieces
#print axioms swarm_twoRound_stage2_of_punctured_branches
#print axioms SwarmTorusStage2BranchHandoff.replaceTopCaps

end Poincare4DModern.Core
