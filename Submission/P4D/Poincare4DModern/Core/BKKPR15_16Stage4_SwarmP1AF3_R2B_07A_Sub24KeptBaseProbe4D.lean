import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B1_Round1StepCPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module R2B_07A: Formal `S24CRound1StepCOracle` Audit & Unconditional Kept-Base Thinning Probe
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_07A_Sub24KeptBaseProbe4D`)

Provides three completely unconditional, zero-overlap building blocks for Frontier #3 `Sub2.4`
Step C (reusing compiled `S24C_04B1`, `S24C_04A1`, `R2B_05B1`, and `PieceBase4D`):

1. **Formal Audit of `S24CRound1StepCOracle` (Obstructions 17A & 17B)**:
   - `r2b_sub24_hLocSub_not_implied_by_chartOK`: for EVERY `S1` and EVERY puncture `(l, j)`,
     deleting `z₀ = euc2ProdToEuc4 ((S1.C l).u j, 0)` from `(S1.B.base l).UF (S1.ρ l)` produces an
     open set `UF'` that STILL satisfies `P1ABaseChartOK_piece_v5` while violating
     `closedBall (u j) (δ j) ×ˢ closedBall 0 1 ⊆ UF'`. Thus `S24CRound1StepCOracle.hLoc_sub`
     cannot be proved from `(S1.B.base l).chartOK (S1.ρ l)` (the only spec exported on `B.UF ρ`),
     and `s24c_clear_localFill_puncture` should instead consume an explicit local regular injective
     open domain `U_loc` (supplied unconditionally by `R2BKeptBaseProbe.hLoc_chart` below!).
   - `r2b_sub24_hLoc_disj_parShell_obstructed_of_mem`: if a `.localFill` puncture center `(S1.C l).u j`
     satisfies `(Qv.Q.S.whitney l).core ⟨(S1.C l).u j, _⟩ ∈ scaledEmbed '' s24cModelParTorusShell`,
     then `s24cPunctureClosedBall S1 l j` meets `s24cBaseObs Qv (s24cParTorusShellUnion Qv)`, directly
     refuting `S24CRound1StepCOracle.hLoc_disj_baseObs` at `K_par = s24cParTorusShellUnion Qv`.
2. **Generic 1-Point-Per-`l` Normal-Thinning Probe (`r2b_exists_thinning_probe`)**:
   Given ANY positive threshold function `ρ_want : Qv.Q.S.κ → ℝ`, constructs a closed
   Whitney-core-clear and outer-collar-clear set `Z_thin : Set M` forcing BOTH `(S1.ρ l).1 < ρ_want l`
   AND `∀ u, ‖u‖ ≤ M_punc l → thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) < ρ_want l`
   for EVERY `S1 : SwarmTorusStage1NeckHandoff Qv hLift` whose retained bases avoid `Z_thin`!
3. **Unconditional Kept-Base Embedding & Closed `.localFill` Pairwise-Disjointness Probe
   (`R2BKeptBaseProbe` & `r2b_exists_keptBaseProbe`)**:
   Produces a closed Whitney/collar-clear probe `Z_kept : Set M` such that EVERY `S1` whose retained
   bases avoid `Z_kept` automatically satisfies:
   - `hLoc_chart`: for EVERY `l` and `j`, an explicit open domain `U_loc` containing
     `euc2ProdToEuc4 '' (closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ closedBall 0 1)` on which
     `F_l := (S1.B.base l).F (S1.ρ l)` is `ContMDiffOn ∞`, has bijective `fderiv`, AND is `Set.InjOn`!
   - `hLoc_pw`: **unconditional `S24CRound1StepCOracle.hLoc_pw`** — pairwise disjointness of ALL
     distinct **closed** `.localFill` 4-balls `s24cPunctureClosedBall S1 l₁ j₁` and
     `s24cPunctureClosedBall S1 l₂ j₂` (same OR different labels `l₁, l₂`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Formal Obstructions 17A & 17B on `S24CRound1StepCOracle` -/

section Sub24OracleAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Formal Obstruction 17A (`r2b_sub24_hLocSub_not_implied_by_chartOK`)**:
For EVERY `S1 : SwarmTorusStage1NeckHandoff Qv hLift` and EVERY puncture `(l, j)`, deleting
`z₀ = euc2ProdToEuc4 ((S1.C l).u j, 0)` from `(S1.B.base l).UF (S1.ρ l)` yields an open set `UF'`
satisfying ALL 8 clauses of `P1ABaseChartOK_piece_v5 (S1.C l) (S1.δ l) ((S1.B.base l).F (S1.ρ l)) UF'`
while failing `euc2ProdToEuc4 '' (closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ closedBall 0 1) ⊆ UF'`.
Hence `S24CRound1StepCOracle.hLoc_sub` is not derivable from `(S1.B.base l).chartOK (S1.ρ l)`. -/
theorem r2b_sub24_hLocSub_not_implied_by_chartOK
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    ∃ UF' : Set Euc4,
      P1ABaseChartOK_piece_v5 (S1.C l) (S1.δ l) ((S1.B.base l).F (S1.ρ l)) UF' ∧
      ¬ (euc2ProdToEuc4 ''
          (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF') := by
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let z₀ : Euc4 := euc2ProdToEuc4 ((S1.C l).u j, (0 : Euc 2))
  let UF' : Set Euc4 := (S1.B.base l).UF (S1.ρ l) \ {z₀}
  refine ⟨UF', ⟨hOK.1.sdiff isClosed_singleton, hOK.2.1.mono Set.sdiff_subset,
    fun z hz => hOK.2.2.1 z hz.1, ?_, hOK.2.2.2.2.1, hOK.2.2.2.2.2.1, hOK.2.2.2.2.2.2.1,
    hOK.2.2.2.2.2.2.2⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨hOK.2.2.2.1 ⟨p, hp, rfl⟩, fun heq => ?_⟩
    have hu : (p.1 : Euc 2) = (S1.C l).u j := by
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) heq
      simpa [handleToEuc4, z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hge : (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖ := hp j
    rw [hu, sub_self, norm_zero] at hge
    linarith [(S1.C l).size_pos (S1.δ l) j]
  · intro hsub
    have hz₀_mem : z₀ ∈ euc2ProdToEuc4 ''
        (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
      ⟨((S1.C l).u j, 0), ⟨Metric.mem_closedBall_self ((S1.C l).size_pos (S1.δ l) j).le,
        Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
    exact (hsub hz₀_mem).2 rfl

/-- **Formal Obstruction 17B (`r2b_sub24_hLoc_disj_parShell_obstructed_of_mem`)**:
If a `.localFill` puncture center `(S1.C l).u j` maps into own
`(Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell`, then `s24cPunctureClosedBall S1 l j`
intersects `s24cBaseObs Qv (s24cParTorusShellUnion Qv)` — directly refuting
`S24CRound1StepCOracle.hLoc_disj_baseObs` at `K_par = s24cParTorusShellUnion Qv`! -/
theorem r2b_sub24_hLoc_disj_parShell_obstructed_of_mem
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hMem : (Qv.Q.S.whitney l).core
        ⟨(S1.C l).u j, mem_closedBall_zero_iff.mpr
          (by linarith [(S1.C l).size_pos (S1.δ l) j, (S1.C l).size_in (S1.δ l) j])⟩ ∈
      (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell) :
    ¬ Disjoint (s24cPunctureClosedBall S1 l j) (s24cBaseObs Qv (s24cParTorusShellUnion Qv)) := by
  intro hDisj
  let u_c : ClosedD2 := ⟨(S1.C l).u j, mem_closedBall_zero_iff.mpr
    (by linarith [(S1.C l).size_pos (S1.δ l) j, (S1.C l).size_in (S1.δ l) j])⟩
  let p_c : StandardHandle := (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hF_eq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p_c) = (Qv.Q.S.whitney l).core u_c := by
    change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u_c.1, 0))) = _
    rw [preparedThinMap_product_eq_v3, smul_zero]
    exact (Qv.Q.S.whitney l).extMap_eq p_c
  have hInBall : (Qv.Q.S.whitney l).core u_c ∈ s24cPunctureClosedBall S1 l j :=
    ⟨handleToEuc4 p_c, ⟨p_c, by simpa [p_c, u_c] using ((S1.C l).size_pos (S1.δ l) j).le, rfl⟩, hF_eq⟩
  exact Set.disjoint_left.mp hDisj hInBall (Or.inr (Set.mem_iUnion.mpr ⟨l, hMem⟩))

end Sub24OracleAudit

/-! ## Section 2: Generic 1-Point-Per-`l` Normal-Thinning Probe (`r2b_exists_thinning_probe`) -/

section GenericThinningProbe

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_thinNormalScale_mono {ρ r₀ r₁ r₂ : ℝ}
    (hρ1 : ρ ≤ 1) (hr0 : r₀ < 1) (hle : r₁ ≤ r₂) :
    thinNormalScale ρ r₀ r₁ ≤ thinNormalScale ρ r₀ r₂ := by
  unfold thinNormalScale
  have h1 : 0 ≤ 1 - ρ := by linarith
  have hdiv : (r₁ - r₀) / ((1 - r₀) / 2) ≤ (r₂ - r₀) / ((1 - r₀) / 2) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hdiv) h1]

/-- **Generic 1-Point-Per-`l` Normal-Thinning Probe (`r2b_exists_thinning_probe`)**:
For ANY prescribed positive threshold `ρ_want : Qv.Q.S.κ → ℝ`, constructs a closed set `Z_thin ⊆ M`
disjoint from every Whitney core `(Qv.Q.S.whitney k).core` and every outer collar
`(Qv.Q.S.outerCollar k).collarMap`, together with radii `r₁ l ∈ (sup_j (‖u j‖ + radiusMax j), 1/2)`,
such that EVERY `S1 : SwarmTorusStage1NeckHandoff Qv hLift` whose retained bases avoid `Z_thin`
automatically satisfies:
- `thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l) < ρ_want l`,
- `(S1.ρ l).1 < ρ_want l`, and
- `∀ u : Euc 2, ‖u‖ ≤ r₁ l → thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) < ρ_want l`
  (covering ALL `g` puncture balls `closedBall ((S1.C l).u j) ((S1.C l).radiusMax j)`!). -/
theorem r2b_exists_thinning_probe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ρ_want : Qv.Q.S.κ → ℝ) (hρw_pos : ∀ l, 0 < ρ_want l) :
    ∃ (Z_thin : Set M) (r₁ : Qv.Q.S.κ → ℝ),
      IsClosed Z_thin ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_thin) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_thin) ∧
      (∀ l : Qv.Q.S.κ, 0 < r₁ l ∧ r₁ l < 1 / 2 ∧
        ∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
          ‖(Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖ +
            (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j < r₁ l) ∧
      (∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_thin) →
        ∀ l : Qv.Q.S.κ,
          thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l) < ρ_want l ∧
          (S1.ρ l).1 < ρ_want l ∧
          ∀ u : Euc 2, ‖u‖ ≤ r₁ l →
            thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) < ρ_want l) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  have hEx_one (l : Qv.Q.S.κ) :
      ∃ (r₁_l : ℝ) (z_l : M) (u₁ w₁ : ClosedD2),
        0 < r₁_l ∧ r₁_l < 1 / 2 ∧
        (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
          ‖(Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖ +
            (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j < r₁_l) ∧
        ‖(u₁ : Euc 2)‖ = r₁_l ∧
        0 < ‖(w₁ : Euc 2)‖ ∧ ‖(w₁ : Euc 2)‖ ≤ ρ_want l ∧
        (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
          (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j <
            ‖(u₁ : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖) ∧
        z_l = (Qv.Q.S.whitney l).framing (u₁, w₁) ∧
        (∀ k, z_l ∉ Set.range (Qv.Q.S.whitney k).core) ∧
        (∀ k, z_l ∉ Set.range (Qv.Q.S.outerCollar k).collarMap) := by
    let C := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l
    have hC_ne : (Finset.univ : Finset (Fin C.g)).Nonempty := ⟨⟨0, C.hg⟩, Finset.mem_univ _⟩
    let M_punc : ℝ := Finset.univ.sup' hC_ne fun j => ‖C.u j‖ + C.radiusMax j
    have hMp_pos : 0 < M_punc := by
      have h0 : 0 < ‖C.u ⟨0, C.hg⟩‖ + C.radiusMax ⟨0, C.hg⟩ := by
        linarith [norm_nonneg (C.u ⟨0, C.hg⟩), C.radiusMax_pos ⟨0, C.hg⟩]
      exact lt_of_lt_of_le h0 (Finset.le_sup' (fun i => ‖C.u i‖ + C.radiusMax i) (Finset.mem_univ _))
    have hMp_lt : M_punc < 1 / 2 := (Finset.sup'_lt_iff hC_ne).mpr fun j _ => C.half j
    let r₁_l : ℝ := (M_punc + 1 / 2) / 2
    have hr1_gt : M_punc < r₁_l := by dsimp only [r₁_l]; linarith
    have hr1_pos : 0 < r₁_l := lt_trans hMp_pos hr1_gt
    have hr1_lt : r₁_l < 1 / 2 := by dsimp only [r₁_l]; linarith
    have hr1_punc : ∀ j : Fin C.g, ‖C.u j‖ + C.radiusMax j < r₁_l := fun j =>
      lt_of_le_of_lt (Finset.le_sup' (fun i => ‖C.u i‖ + C.radiusMax i) (Finset.mem_univ j)) hr1_gt
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      nlinarith [norm_nonneg e0]
    let u₁ : ClosedD2 := ⟨r₁_l • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, he0, mul_one]; linarith)⟩
    have hu1_norm : ‖(u₁ : Euc 2)‖ = r₁_l := by
      change ‖r₁_l • e0‖ = r₁_l; rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, he0, mul_one]
    have hu1_clear_punc : ∀ j : Fin C.g, C.radiusMax j < ‖(u₁ : Euc 2) - C.u j‖ := fun j => by
      have htri : ‖(u₁ : Euc 2)‖ ≤ ‖(u₁ : Euc 2) - C.u j‖ + ‖C.u j‖ := by
        simpa [sub_add_cancel] using norm_add_le ((u₁ : Euc 2) - C.u j) (C.u j)
      linarith [hu1_norm, hr1_punc j]
    have hu1_not_bad : u₁ ∉ Qv.Q.whitneyBad l := fun hbad => by
      obtain ⟨j, hj⟩ := C.hits u₁ hbad
      have h := hu1_clear_punc j
      rw [hj, sub_self, norm_zero] at h
      linarith [C.radiusMax_pos j]
    let B_ext : Set M :=
      (⋃ k : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar k).collarMap) ∪
      (⋃ k : {k : Qv.Q.S.κ // k ≠ l}, Set.range (Qv.Q.S.whitney k.1).core)
    have hBext_cl : IsClosed B_ext :=
      (Qv.Q.S.outerCollar_lf.isClosed_iUnion fun k =>
        (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed).union
      (((Qv.Q.S.whitney_lf.subset fun k => (Qv.Q.S.whitney k).range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun k =>
        (isCompact_range (Qv.Q.S.whitney k.1).core.continuous).isClosed)
    have hcore_not_Bext : (Qv.Q.S.whitney l).core u₁ ∉ B_ext := by
      rintro (hCol | hFor)
      · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqEq⟩
        by_cases hkl : k = l
        · subst hkl
          by_cases hq12 : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2
          · rw [Qv.Q.inner_match k q hq12] at hqEq
            have hq2_ge : (1 / 2 : ℝ) ≤ ‖((preparedInnerHandle q hq12).1 : Euc 2)‖ := by
              change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc 2)‖
              have hq14 : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
            by_cases hv0 : ((preparedInnerHandle q hq12).2 : Euc 2) = 0
            · have hne_u : u₁ ≠ (preparedInnerHandle q hq12).1 := fun h => by
                rw [h] at hu1_norm; linarith
              have hcore_eq : (Qv.Q.S.whitney k).core u₁ =
                  (Qv.Q.S.whitney k).core (preparedInnerHandle q hq12).1 := by
                rw [← hqEq]
                change (Qv.Q.S.whitney k).framing (preparedInnerHandle q hq12) =
                  (Qv.Q.S.whitney k).framing ((preparedInnerHandle q hq12).1, ⟨0, _⟩)
                congr 1; exact Prod.ext rfl (Subtype.ext hv0)
              exact hu1_not_bad ⟨k, (preparedInnerHandle q hq12).1, fun h => hne_u (congrArg Prod.snd h), hcore_eq⟩
            · have hband : Qv.Q.bandStart k ≤ ‖((preparedInnerHandle q hq12).1 : Euc 2)‖ :=
                (Qv.Q.bandStart_lt_half k).le.trans hq2_ge
              have hpeq := Qv.Q.band_regular_injective k (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
                (preparedInnerHandle q hq12) (Or.inl rfl) (Or.inr hband) (Or.inr hv0) hqEq.symm
              exact hv0 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq).symm
          · exact Qv.Q.central_core_clear k u₁ (by linarith [hu1_norm])
              ⟨q, (not_le.mp hq12).le, hqEq⟩
        · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k (Ne.symm hkl)) ⟨u₁, rfl⟩ ⟨q, hqEq⟩
      · rcases Set.mem_iUnion.mp hFor with ⟨⟨k, hkl⟩, y, hyEq⟩
        exact hu1_not_bad ⟨k, y, fun h => hkl (congrArg Prod.fst h).symm, hyEq.symm⟩
    obtain ⟨Uloc, hUloc_nhds, hUloc_inj⟩ :=
      (Qv.Q.S.whitney l).locally_injective (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨δ_loc, hδloc_pos, hδloc_sub⟩ := Metric.mem_nhds_iff.mp hUloc_nhds
    let K_far : Set M := (Qv.Q.S.whitney l).core '' {y : ClosedD2 | δ_loc / 2 ≤ dist y u₁}
    have hKfar_cl : IsClosed K_far :=
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
        (Qv.Q.S.whitney l).core.continuous).isClosed
    have hcore_not_Kfar : (Qv.Q.S.whitney l).core u₁ ∉ K_far := by
      rintro ⟨y, hy_far, hyEq⟩
      have hy_far' : δ_loc / 2 ≤ dist y u₁ := hy_far
      have hne : u₁ ≠ y := fun h => by rw [h, dist_self] at hy_far'; linarith
      exact hu1_not_bad ⟨l, y, fun h => hne (congrArg Prod.snd h), hyEq.symm⟩
    let U_open : Set M := (B_ext ∪ K_far)ᶜ
    have hU_open : IsOpen U_open := (hBext_cl.union hKfar_cl).isOpen_compl
    have hcore_mem : (Qv.Q.S.whitney l).core u₁ ∈ U_open := by
      rintro (h | h); exact hcore_not_Bext h; exact hcore_not_Kfar h
    have hcont_t : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (Qv.Q.S.whitney l).framing (u₁, ⟨t.1 • e0, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg t.2.1, he0, mul_one]; exact t.2.2)⟩)) :=
      (Qv.Q.S.whitney l).framing.continuous.comp
        (continuous_const.prodMk ((continuous_subtype_val.smul continuous_const).subtype_mk _))
    have h0_mem : (Qv.Q.S.whitney l).framing (u₁, ⟨(0 : ℝ) • e0, mem_closedBall_zero_iff.mpr (by simp)⟩) ∈ U_open := by
      have hz0 : (⟨(0 : ℝ) • e0, mem_closedBall_zero_iff.mpr (by simp)⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (zero_smul _ _)
      rw [hz0]; exact hcore_mem
    obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.isOpen_iff.mp
      (hU_open.preimage hcont_t) ⟨0, left_mem_Icc.mpr zero_le_one⟩ h0_mem
    let t_l : ℝ := min (min (ρ_want l) (δ_loc / 2)) (min (δ_t / 2) (1 / 4))
    have htl_pos : 0 < t_l :=
      lt_min (lt_min (hρw_pos l) (half_pos hδloc_pos)) (lt_min (half_pos hδt_pos) (by norm_num))
    have htl_le_rho : t_l ≤ ρ_want l := (min_le_left _ _).trans (min_le_left _ _)
    have htl_le_loc : t_l ≤ δ_loc / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have htl_le_dt : t_l ≤ δ_t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htl_le_1 : t_l ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
    let w₁ : ClosedD2 := ⟨t_l • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htl_pos.le, he0, mul_one]; exact htl_le_1)⟩
    have hw1_norm : ‖(w₁ : Euc 2)‖ = t_l := by
      change ‖t_l • e0‖ = t_l; rw [norm_smul, Real.norm_of_nonneg htl_pos.le, he0, mul_one]
    let z_l : M := (Qv.Q.S.whitney l).framing (u₁, w₁)
    have hzl_U : z_l ∈ U_open :=
      hδt_sub (show dist (⟨t_l, htl_pos.le, htl_le_1⟩ : Set.Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩ < δ_t by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos htl_pos]; linarith)
    refine ⟨r₁_l, z_l, u₁, w₁, hr1_pos, hr1_lt, hr1_punc, hu1_norm,
      hw1_norm.symm ▸ htl_pos, hw1_norm.symm ▸ htl_le_rho, hu1_clear_punc, rfl, ?_, ?_⟩
    · intro k ⟨y, hyEq⟩
      by_cases hkl : k = l
      · subst hkl
        by_cases hfar : δ_loc / 2 ≤ dist y u₁
        · exact hzl_U (Or.inr ⟨y, hfar, hyEq⟩)
        · push Not at hfar
          have hy_in : (y, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc :=
            hδloc_sub (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_self]
              exact max_lt (hfar.trans (half_lt_self hδloc_pos)) hδloc_pos)
          have hw_in : (u₁, w₁) ∈ Uloc :=
            hδloc_sub (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_self]
              refine max_lt hδloc_pos ?_
              change dist (w₁ : Euc 2) 0 < δ_loc
              rw [dist_zero_right, hw1_norm]
              exact htl_le_loc.trans_lt (half_lt_self hδloc_pos))
          have hpeq := hUloc_inj hy_in hw_in hyEq
          have hw0 : (w₁ : Euc 2) = 0 := (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq).symm
          rw [hw0, norm_zero] at hw1_norm; linarith
      · exact hzl_U (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, y, hyEq⟩)))
    · intro k hkCol
      exact hzl_U (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hkCol⟩)))
  choose r₁ z_pt u₁ w₁ hr1_pos hr1_lt hr1_punc hu1_norm hw1_pos hw1_le hu1_clear hz_eq hz_w hz_c using hEx_one
  let Z_thin : Set M := ⋃ l : Qv.Q.S.κ, {z_pt l}
  have hZ_cl : IsClosed Z_thin :=
    (Qv.Q.S.whitney_lf.subset fun l => by
      rintro _ rfl; exact ⟨(u₁ l, w₁ l), (hz_eq l).symm⟩).isClosed_iUnion fun _ => isClosed_singleton
  have hZ_w : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_thin := fun k =>
    disjoint_iUnion_right.mpr fun l => disjoint_singleton_right.mpr (hz_w l k)
  have hZ_c : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_thin := fun k =>
    disjoint_iUnion_right.mpr fun l => disjoint_singleton_right.mpr (hz_c l k)
  refine ⟨Z_thin, r₁, hZ_cl, hZ_w, hZ_c, fun l => ⟨hr1_pos l, hr1_lt l, hr1_punc l⟩, ?_⟩
  intro S1 hS1 l
  have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  set s := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l)
  have hs_lt_w1 : s < ‖(w₁ l : Euc 2)‖ := by
    by_contra hge; push Not at hge
    have hs_pos : 0 < s := lt_of_lt_of_le (hw1_pos l) hge
    let w' : ClosedD2 := ⟨s⁻¹ • (w₁ l : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_le_iff₀ hs_pos, mul_one]
      exact hge)⟩
    have hF_eq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 (u₁ l, w')) = z_pt l := by
      rw [hz_eq l]
      change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l)
        (euc2ProdToEuc4 ((u₁ l).1, w'.1))) = _
      rw [preparedThinMap_product_eq_v3, hu1_norm l]
      have hsw : s • (w' : Euc 2) = (w₁ l : Euc 2) := by
        change s • (s⁻¹ • (w₁ l : Euc 2)) = (w₁ l : Euc 2)
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      have hEqH : euc2ProdToEuc4 ((u₁ l).1, s • (w' : Euc 2)) = handleToEuc4 (u₁ l, w₁ l) := by
        rw [hsw]; rfl
      rw [hEqH, (Qv.Q.S.whitney l).extMap_eq]
    have hInBase : z_pt l ∈ S1.B.swarmRetainedBase S1.ρ l := by
      refine ⟨handleToEuc4 (u₁ l, w'), ⟨(u₁ l, w'), fun j => ?_, rfl⟩, hF_eq⟩
      exact (((S1.δ l).2 j).2.trans (hu1_clear l j).le)
    exact Set.disjoint_left.mp (hS1 l) hInBase (Set.mem_iUnion.mpr ⟨l, rfl⟩)
  have hs_lt : s < ρ_want l := hs_lt_w1.trans_le (hw1_le l)
  refine ⟨hs_lt, (thinNormalScale_bounds hρ1 _).1.trans_lt hs_lt, fun u hu => ?_⟩
  exact (r2b_thinNormalScale_mono hρ1 (by linarith [(S1.B.a_room l).2]) (by linarith)).trans_lt hs_lt

end GenericThinningProbe

/-! ## Section 3: Unconditional Kept-Base Local-Fill Chart & Pairwise-Disjointness Probe -/

section KeptBaseProbe

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Symmetric canonical minimum distance between two disjoint compact sets in `M`. -/
private def r2bCompactDist (A B : Set M) : ℝ :=
  sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma r2bCompactDist_comm (A B : Set M) : r2bCompactDist A B = r2bCompactDist B A := by
  unfold r2bCompactDist; congr 1; ext d; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, dist_comm a b⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, dist_comm b a⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma r2bCompactDist_pos_and_le {A B : Set M} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hDisj : Disjoint A B) :
    0 < r2bCompactDist A B ∧ ∀ a ∈ A, ∀ b ∈ B, r2bCompactDist A B ≤ dist a b := by
  let S : Set ℝ := {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne)
    (continuous_fst.dist continuous_snd).continuousOn
  have hpos : 0 < dist a₀ b₀ := dist_pos.mpr fun h => Set.disjoint_left.mp hDisj ha₀ (h ▸ hb₀)
  have hBdd : BddBelow S := ⟨0, by rintro _ ⟨a, _, b, _, rfl⟩; exact dist_nonneg⟩
  have hS_ge : ∀ d ∈ S, dist a₀ b₀ ≤ d := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact hmin (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)
  have hSne : S.Nonempty := ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  exact ⟨lt_of_lt_of_le hpos (le_csInf hSne hS_ge),
    fun a ha b hb => csInf_le hBdd ⟨a, ha, b, hb, rfl⟩⟩

private lemma r2b_preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private lemma r2b_preparedThinMap_injective {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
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

private lemma r2b_preparedThinMap_bijective_fderiv {ρ a : ℝ}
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

/-- **Kept-Base Embedding & Closed `.localFill` Pairwise-Disjointness Probe (`R2BKeptBaseProbe`)**:
Closed Whitney-core-clear and outer-collar-clear probe `Z_kept ⊆ M` guaranteeing for EVERY `S1`
whose retained bases avoid `Z_kept`:
1. `hLoc_chart`: explicit smooth regular injective open chart `U_loc` containing EVERY closed
   puncture ball `closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ closedBall 0 1` (completely bypassing
   the obstructed `S24CRound1StepCOracle.hLoc_sub`!), AND
2. `hLoc_pw`: unconditional pairwise disjointness of ALL distinct **closed** `.localFill` balls
   `s24cPunctureClosedBall S1 l₁ j₁` and `s24cPunctureClosedBall S1 l₂ j₂`! -/
structure R2BKeptBaseProbe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) where
  Z_kept : Set M
  hClosed : IsClosed Z_kept
  hDisj_whitney : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_kept
  hDisj_collar : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_kept
  hLoc_chart : ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_kept) →
    ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      ∃ U_loc : Set Euc4,
        IsOpen U_loc ∧
        euc2ProdToEuc4 ''
          (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_loc ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base l).F (S1.ρ l)) U_loc ∧
        (∀ z ∈ U_loc, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) z) ∘ (S1.B.base l).F (S1.ρ l)) z)) ∧
        Set.InjOn ((S1.B.base l).F (S1.ρ l)) U_loc
  hLoc_pw : ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_kept) →
    ∀ l₁ (j₁ : Fin (S1.C l₁).g) l₂ (j₂ : Fin (S1.C l₂).g),
      ¬ S1.isParTorus l₁ j₁ → ¬ S1.isParTorus l₂ j₂ →
      (⟨l₁, j₁⟩ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g) ≠ ⟨l₂, j₂⟩ →
      Disjoint (s24cPunctureClosedBall S1 l₁ j₁) (s24cPunctureClosedBall S1 l₂ j₂)

set_option maxHeartbeats 1200000 in
/-- Unconditional existence of `R2BKeptBaseProbe Qv hLift`. -/
theorem r2b_exists_keptBaseProbe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    Nonempty (R2BKeptBaseProbe Qv hLift) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let C_of (l : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l
  let D_of (l : Qv.Q.S.κ) (j : Fin (C_of l).g) : Set ClosedD2 :=
    {u : ClosedD2 | ‖(u : Euc 2) - (C_of l).u j‖ ≤ (C_of l).radiusMax j}
  have hD_cpt (l : Qv.Q.S.κ) (j : Fin (C_of l).g) : IsCompact (D_of l j) :=
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
  have hD_ne (l : Qv.Q.S.κ) (j : Fin (C_of l).g) : (D_of l j).Nonempty :=
    ⟨⟨(C_of l).u j, mem_closedBall_zero_iff.mpr
      (by linarith [(C_of l).radiusMax_pos j, (C_of l).half j])⟩,
     by simpa [D_of] using ((C_of l).radiusMax_pos j).le⟩
  let A_of (l : Qv.Q.S.κ) (j : Fin (C_of l).g) : Set M := (Qv.Q.S.whitney l).core '' D_of l j
  have hA_cpt (l : Qv.Q.S.κ) (j : Fin (C_of l).g) : IsCompact (A_of l j) :=
    (hD_cpt l j).image (Qv.Q.S.whitney l).core.continuous
  have hA_ne (l : Qv.Q.S.κ) (j : Fin (C_of l).g) : (A_of l j).Nonempty := (hD_ne l j).image _
  -- Step 1: For each `l` and `j`, `(whitney l).extMap` is regular & injective on `thickening r_inj (D_of × {0})`.
  have hOne_inj (l : Qv.Q.S.κ) (j : Fin (C_of l).g) :
      ∃ (U : Set Euc4) (r_inj : ℝ),
        IsOpen U ∧ 0 < r_inj ∧
        Metric.thickening r_inj
          (euc2ProdToEuc4 '' (Metric.closedBall ((C_of l).u j) ((C_of l).radiusMax j) ×ˢ {(0 : Euc 2)})) ⊆ U ∧
        (∀ z ∈ U, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z)) ∧
        Set.InjOn (Qv.Q.S.whitney l).extMap
          (Metric.thickening r_inj
            (euc2ProdToEuc4 '' (Metric.closedBall ((C_of l).u j) ((C_of l).radiusMax j) ×ˢ {(0 : Euc 2)}))) := by
    let K₀ : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.closedBall ((C_of l).u j) ((C_of l).radiusMax j) ×ˢ {(0 : Euc 2)})
    have hK₀_cpt : IsCompact K₀ :=
      ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hK₀_bij : ∀ z ∈ K₀, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hv; subst hv
      have hu1 : ‖u‖ ≤ 1 := by
        have htri : ‖u‖ ≤ ‖(C_of l).u j‖ + ‖u - (C_of l).u j‖ := by
          simpa [add_sub_cancel] using norm_add_le ((C_of l).u j) (u - (C_of l).u j)
        have hdu : ‖u - (C_of l).u j‖ ≤ (C_of l).radiusMax j := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        linarith [(C_of l).half j]
      exact Qv.Q.S.whitney_bij_fderiv l
        (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hPt : ∀ z ∈ K₀, ∃ W : Set Euc4, IsOpen W ∧ z ∈ W ∧
        ∀ w ∈ W, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w) := by
      intro z hz
      obtain ⟨W, hW_o, hzW, _, hW_b⟩ := SwarmV5.exists_open_bij_fderiv_mfld
        isOpen_univ (Qv.Q.S.whitney l).contMDiff_extMap.contMDiffOn (Set.mem_univ z) (hK₀_bij z hz)
      exact ⟨W, hW_o, hzW, hW_b⟩
    let U : Set Euc4 := ⋃ (z : Euc4) (hz : z ∈ K₀), (hPt z hz).choose
    have hUopen : IsOpen U :=
      isOpen_iUnion fun z => isOpen_iUnion fun hz => (hPt z hz).choose_spec.1
    have hK₀_U : K₀ ⊆ U := fun z hz => Set.mem_iUnion₂.mpr ⟨z, hz, (hPt z hz).choose_spec.2.1⟩
    have hUbij : ∀ z ∈ U, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z) := by
      intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨z₀, hz₀, hmem⟩
      exact (hPt z₀ hz₀).choose_spec.2.2 z hmem
    have hK₀_inj : Set.InjOn (Qv.Q.S.whitney l).extMap K₀ := by
      rintro _ ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩ hEq
      rw [Set.mem_singleton_iff] at hv₁ hv₂; subst hv₁ hv₂
      have hu₁_le : ‖u₁‖ ≤ 1 := by
        have htri : ‖u₁‖ ≤ ‖(C_of l).u j‖ + ‖u₁ - (C_of l).u j‖ := by
          simpa [add_sub_cancel] using norm_add_le ((C_of l).u j) (u₁ - (C_of l).u j)
        linarith [(C_of l).half j, show ‖u₁ - (C_of l).u j‖ ≤ (C_of l).radiusMax j by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁]
      have hu₂_le : ‖u₂‖ ≤ 1 := by
        have htri : ‖u₂‖ ≤ ‖(C_of l).u j‖ + ‖u₂ - (C_of l).u j‖ := by
          simpa [add_sub_cancel] using norm_add_le ((C_of l).u j) (u₂ - (C_of l).u j)
        linarith [(C_of l).half j, show ‖u₂ - (C_of l).u j‖ ≤ (C_of l).radiusMax j by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂]
      let x₁ : ClosedD2 := ⟨u₁, mem_closedBall_zero_iff.mpr hu₁_le⟩
      let x₂ : ClosedD2 := ⟨u₂, mem_closedBall_zero_iff.mpr hu₂_le⟩
      have hcore : (Qv.Q.S.whitney l).core x₁ = (Qv.Q.S.whitney l).core x₂ := by
        change (Qv.Q.S.whitney l).framing (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (Qv.Q.S.whitney l).framing (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← (Qv.Q.S.whitney l).extMap_eq, ← (Qv.Q.S.whitney l).extMap_eq]; exact hEq
      suffices hx : u₁ = u₂ by rw [hx]
      by_contra hne
      have hx₁_bad : x₁ ∈ Qv.Q.whitneyBad l := ⟨l, x₂, fun h => hne (congrArg (fun p => (p.2 : Euc 2)) h), hcore⟩
      have hx₂_bad : x₂ ∈ Qv.Q.whitneyBad l := ⟨l, x₁, fun h => hne (congrArg (fun p => (p.2 : Euc 2)) h).symm, hcore.symm⟩
      obtain ⟨j₁, hj₁⟩ := (C_of l).hits x₁ hx₁_bad
      obtain ⟨j₂, hj₂⟩ := (C_of l).hits x₂ hx₂_bad
      have hj12 : j₁ ≠ j₂ := fun h => hne (hj₁.symm.trans ((congrArg (C_of l).u h).trans hj₂))
      have hnot_both : j₁ ≠ j ∨ j₂ ≠ j := by
        by_cases h1 : j₁ = j
        · exact Or.inr fun h2 => hj12 (h1.trans h2.symm)
        · exact Or.inl h1
      rcases hnot_both with hne' | hne'
      · have hgap := (C_of l).gap hne'
        dsimp only at hgap
        rw [hj₁] at hgap
        have hdu : ‖u₁ - (C_of l).u j‖ ≤ (C_of l).radiusMax j := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁
        linarith [(C_of l).radiusMax_pos j₁]
      · have hgap := (C_of l).gap hne'
        dsimp only at hgap
        rw [hj₂] at hgap
        have hdu : ‖u₂ - (C_of l).u j‖ ≤ (C_of l).radiusMax j := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂
        linarith [(C_of l).radiusMax_pos j₂]
    obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
      r2b_injOn_open_nhds_of_compact hUopen hK₀_cpt hK₀_U
        (Qv.Q.S.whitney l).contMDiff_extMap.contMDiffOn hUbij hK₀_inj
    exact ⟨U, r_inj, hUopen, hrinj0, hrinj_sub, hUbij, hrinj⟩
  choose U_inj r_inj hUinj_open hrinj0 hrinj_sub hUinj_bij hrinj_on using hOne_inj
  -- Step 2: Symmetric normal-displacement threshold for every disjoint pair `(l, j₁)` vs `(m, j₂)`.
  have hDisp (l : Qv.Q.S.κ) (ε : ℝ) (hε : 0 < ε) :
      ∃ ρ_d : ℝ, 0 < ρ_d ∧ ∀ (u v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_d →
        dist ((Qv.Q.S.whitney l).framing (u, v)) ((Qv.Q.S.whitney l).core u) < ε := by
    let g : ClosedD2 × ClosedD2 → ℝ := fun p =>
      dist ((Qv.Q.S.whitney l).framing p) ((Qv.Q.S.whitney l).core p.1)
    have hg_cont : Continuous g :=
      (Qv.Q.S.whitney l).framing.continuous.dist ((Qv.Q.S.whitney l).core.continuous.comp continuous_fst)
    let B_bad : Set (ClosedD2 × ClosedD2) := {p | ε ≤ g p}
    have hB_cpt : IsCompact B_bad := (isClosed_le continuous_const hg_cont).isCompact
    by_cases hne : B_bad.Nonempty
    · obtain ⟨pmin, hpmin, hmin⟩ := hB_cpt.exists_isMinOn hne
        (continuous_subtype_val.comp continuous_snd).norm.continuousOn
      have hmin_le : ∀ p ∈ B_bad, ‖(pmin.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := fun p hp => hmin hp
      have hv_pos : 0 < ‖(pmin.2 : Euc 2)‖ := by
        by_contra h0
        have hv0 : (pmin.2 : Euc 2) = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
        have hzero : pmin = (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv0)
        have hg0 : g pmin = 0 := by
          change dist ((Qv.Q.S.whitney l).framing pmin)
            ((Qv.Q.S.whitney l).framing (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩)) = 0
          rw [hzero, dist_self]
        have hge_p : ε ≤ g pmin := hpmin
        linarith
      refine ⟨‖(pmin.2 : Euc 2)‖ / 2, half_pos hv_pos, fun u v hv => ?_⟩
      by_contra hge
      have hge' : ε ≤ g (u, v) := not_lt.mp hge
      have hle : ‖(pmin.2 : Euc 2)‖ ≤ ‖(v : Euc 2)‖ := hmin_le (u, v) hge'
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun u v _ => by
        by_contra hge
        have hmem : (u, v) ∈ B_bad := not_lt.mp hge
        rw [hne] at hmem
        exact hmem⟩
  have hNear_fin (l : Qv.Q.S.κ) :
      {m : Qv.Q.S.κ | (Set.range (Qv.Q.S.whitney m).framing ∩
        Set.range (Qv.Q.S.whitney l).framing).Nonempty}.Finite :=
    Qv.Q.S.whitney_lf.finite_nonempty_inter_compact
      (isCompact_range (Qv.Q.S.whitney l).framing.continuous)
  have hρ_want_ex (l : Qv.Q.S.κ) :
      ∃ ρ_w : ℝ, 0 < ρ_w ∧
        (∀ j : Fin (C_of l).g, ρ_w ≤ r_inj l j) ∧
        (∀ (m : Qv.Q.S.κ) (j₁ : Fin (C_of l).g) (j₂ : Fin (C_of m).g),
          (Set.range (Qv.Q.S.whitney m).framing ∩ Set.range (Qv.Q.S.whitney l).framing).Nonempty →
          Disjoint (A_of l j₁) (A_of m j₂) →
          ∀ (u v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_w →
            dist ((Qv.Q.S.whitney l).framing (u, v)) ((Qv.Q.S.whitney l).core u) <
              r2bCompactDist (A_of l j₁) (A_of m j₂) / 3) := by
    let F_m : Finset Qv.Q.S.κ := (hNear_fin l).toFinset
    let P_idx := Σ m : Qv.Q.S.κ, Fin (C_of l).g × Fin (C_of m).g
    let S_pairs : Finset P_idx :=
      (F_m.sigma fun m => (Finset.univ : Finset (Fin (C_of l).g)).product Finset.univ).filter
        fun x => Disjoint (A_of l x.2.1) (A_of x.1 x.2.2)
    have hD_pos : ∀ x ∈ S_pairs, 0 < r2bCompactDist (A_of l x.2.1) (A_of x.1 x.2.2) / 3 := fun x hx =>
      div_pos (r2bCompactDist_pos_and_le (hA_cpt l x.2.1) (hA_cpt x.1 x.2.2)
        (hA_ne l x.2.1) (hA_ne x.1 x.2.2) (Finset.mem_filter.mp hx).2).1 (by norm_num)
    let ε_pair : ℝ :=
      if h : S_pairs.Nonempty then
        S_pairs.inf' h fun x => r2bCompactDist (A_of l x.2.1) (A_of x.1 x.2.2) / 3
      else 1
    have hεp_pos : 0 < ε_pair := by
      dsimp only [ε_pair]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr hD_pos
      · exact zero_lt_one
    obtain ⟨ρ_d, hρd0, hρd_ok⟩ := hDisp l ε_pair hεp_pos
    have hCne : (Finset.univ : Finset (Fin (C_of l).g)).Nonempty := ⟨⟨0, (C_of l).hg⟩, Finset.mem_univ _⟩
    let r_min : ℝ := Finset.univ.inf' hCne fun j => r_inj l j
    have hrmin0 : 0 < r_min := (Finset.lt_inf'_iff hCne).mpr fun j _ => hrinj0 l j
    refine ⟨min r_min ρ_d, lt_min hrmin0 hρd0,
      fun j => (min_le_left _ _).trans (Finset.inf'_le (fun j => r_inj l j) (Finset.mem_univ j)),
      fun m j₁ j₂ hnear hdisj u v hv => ?_⟩
    have hxS : (⟨m, (j₁, j₂)⟩ : P_idx) ∈ S_pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(hNear_fin l).mem_toFinset.mpr hnear,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hdisj⟩
    have hle : ε_pair ≤ r2bCompactDist (A_of l j₁) (A_of m j₂) / 3 := by
      dsimp only [ε_pair]; rw [dite_eq_left ⟨_, hxS⟩]
      exact Finset.inf'_le (fun x : P_idx => r2bCompactDist (A_of l x.2.1) (A_of x.1 x.2.2) / 3) hxS
    exact (hρd_ok u v (hv.trans (min_le_right _ _))).trans_le hle
  choose ρ_want hρw0 hρw_inj hρw_disp using hρ_want_ex
  obtain ⟨Z_thin, r₁, hZ_cl, hZ_w, hZ_c, hr1_props, hZ_force⟩ :=
    r2b_exists_thinning_probe Qv hLift ρ_want hρw0
  refine ⟨⟨Z_thin, hZ_cl, hZ_w, hZ_c, ?_, ?_⟩⟩
  · -- `hLoc_chart`: explicit smooth regular injective open chart `U_loc` for every `(l, j)`!
    intro S1 hS1 l j
    have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
    have ha_pos : 0 < S1.B.a l := lt_trans (Qv.Q.bandStart_pos l) (S1.B.a_room l).1
    have ha_lt : S1.B.a l < 1 / 2 := (S1.B.a_room l).2
    let T : Euc4 → Euc4 := preparedThinMap (S1.ρ l).1 (S1.B.a l)
    let K₀ : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.closedBall ((C_of l).u j) ((C_of l).radiusMax j) ×ˢ {(0 : Euc 2)})
    let U_loc : Set Euc4 := T ⁻¹' Metric.thickening (r_inj l j) K₀
    have hT_cd : ContDiff ℝ ∞ T := r2b_preparedThinMap_smooth ha_pos ha_lt
    have hUloc_open : IsOpen U_loc := Metric.isOpen_thickening.preimage hT_cd.continuous
    refine ⟨U_loc, hUloc_open, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hdu_max : ‖u - (C_of l).u j‖ ≤ (C_of l).radiusMax j :=
        (show ‖u - (C_of l).u j‖ ≤ (S1.δ l).1 j by simpa [Metric.mem_closedBall, dist_eq_norm] using hu).trans
          ((S1.δ l).2 j).2
      have hu_le_r1 : ‖u‖ ≤ r₁ l := by
        have htri : ‖u‖ ≤ ‖(C_of l).u j‖ + ‖u - (C_of l).u j‖ := by
          simpa [add_sub_cancel] using norm_add_le ((C_of l).u j) (u - (C_of l).u j)
        linarith [(hr1_props l).2.2 j]
      have hs_lt : thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) < r_inj l j :=
        ((hZ_force S1 hS1 l).2.2 u hu_le_r1).trans_le (hρw_inj l j)
      have hs_nn : 0 ≤ thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) :=
        le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
      change T (euc2ProdToEuc4 (u, v)) ∈ Metric.thickening (r_inj l j) K₀
      rw [show T (euc2ProdToEuc4 (u, v)) =
          euc2ProdToEuc4 (u, thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u‖) • v) from
        preparedThinMap_product_eq_v3 _ _ u v]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
        ⟨(u, 0), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hdu_max, rfl⟩, rfl⟩, ?_⟩
      refine (s24c_euc2Prod_dist_le u _ u 0).trans_lt ?_
      rw [dist_self, zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_nn]
      nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]
    · exact ((Qv.Q.S.whitney l).contMDiff_extMap.comp hT_cd.contMDiff).contMDiffOn
    · intro z hz
      have hTz_U : T z ∈ U_inj l j := hrinj_sub l j hz
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 ((Qv.Q.S.whitney l).extMap (T z)))
          (chartAt Euc4 ((Qv.Q.S.whitney l).extMap (T z))).source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      have hdW : DifferentiableAt ℝ
          (chartAt Euc4 ((Qv.Q.S.whitney l).extMap (T z)) ∘ (Qv.Q.S.whitney l).extMap) (T z) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((he_on.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
            (T z) (Qv.Q.S.whitney l).contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      change Function.Bijective
        (fderiv ℝ ((chartAt Euc4 ((Qv.Q.S.whitney l).extMap (T z)) ∘ (Qv.Q.S.whitney l).extMap) ∘ T) z)
      rw [fderiv_comp z hdW (hT_cd.differentiable (by simp) z)]
      exact (hUinj_bij l j (T z) hTz_U).comp
        (r2b_preparedThinMap_bijective_fderiv (S1.ρ l).2.1 hρ1 ha_pos ha_lt z)
    · intro z₁ hz₁ z₂ hz₂ hEq
      exact r2b_preparedThinMap_injective (S1.ρ l).2.1 hρ1 (hrinj_on l j hz₁ hz₂ hEq)
  · -- `hLoc_pw`: unconditional closed `.localFill` pairwise disjointness!
    intro S1 hS1 l₁ j₁ l₂ j₂ hnp₁ hnp₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
    have hDisj_A : Disjoint (A_of l₁ j₁) (A_of l₂ j₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hcoreEq⟩
      have hx_ne : (l₁, x₁) ≠ (l₂, x₂) := by
        intro heq
        have hl : l₁ = l₂ := congrArg Prod.fst heq
        subst hl
        have hx : x₁ = x₂ := congrArg Prod.snd heq
        subst hx
        have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
        have hgap := (C_of l₁).gap hjne
        have htri : ‖(C_of l₁).u j₁ - (C_of l₁).u j₂‖ ≤
            ‖(x₁ : Euc 2) - (C_of l₁).u j₁‖ + ‖(x₁ : Euc 2) - (C_of l₁).u j₂‖ := by
          have : (C_of l₁).u j₁ - (C_of l₁).u j₂ =
              -((x₁ : Euc 2) - (C_of l₁).u j₁) + ((x₁ : Euc 2) - (C_of l₁).u j₂) := by abel
          rw [this]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        have h1 : ‖(x₁ : Euc 2) - (C_of l₁).u j₁‖ ≤ (C_of l₁).radiusMax j₁ := hx₁
        have h2 : ‖(x₁ : Euc 2) - (C_of l₁).u j₂‖ ≤ (C_of l₁).radiusMax j₂ := hx₂
        linarith
      obtain ⟨j₁', hj₁'⟩ := (C_of l₁).hits x₁ ⟨l₂, x₂, hx_ne, hcoreEq.symm⟩
      obtain ⟨j₂', hj₂'⟩ := (C_of l₂).hits x₂ ⟨l₁, x₁, hx_ne.symm, hcoreEq⟩
      have h1_eq : j₁' = j₁ := by
        by_contra h1ne
        have hgap := (C_of l₁).gap h1ne
        dsimp only at hgap
        rw [hj₁'] at hgap
        have h1 : ‖(x₁ : Euc 2) - (C_of l₁).u j₁‖ ≤ (C_of l₁).radiusMax j₁ := hx₁
        linarith [(C_of l₁).radiusMax_pos j₁']
      have h2_eq : j₂' = j₂ := by
        by_contra h2ne
        have hgap := (C_of l₂).gap h2ne
        dsimp only at hgap
        rw [hj₂'] at hgap
        have h2 : ‖(x₂ : Euc 2) - (C_of l₂).u j₂‖ ≤ (C_of l₂).radiusMax j₂ := hx₂
        linarith [(C_of l₂).radiusMax_pos j₂']
      rw [h1_eq] at hj₁'
      rw [h2_eq] at hj₂'
      have hpw := S1.localFill_pw l₁ j₁ l₂ j₂ hne
      cases hk₁ : S1.kind l₁ j₁ with
      | parallelTorus =>
        exfalso; apply hnp₁; unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus; rw [hk₁]; trivial
      | localFill =>
        cases hk₂ : S1.kind l₂ j₂ with
        | parallelTorus =>
          exfalso; apply hnp₂; unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus; rw [hk₂]; trivial
        | localFill =>
          rw [hk₁, hk₂] at hpw
          have hF₁ : (S1.B.base l₁).F (S1.ρ l₁) (handleToEuc4 (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)) =
              (Qv.Q.S.whitney l₁).core x₁ := by
            change (Qv.Q.S.whitney l₁).extMap (preparedThinMap (S1.ρ l₁).1 (S1.B.a l₁)
              (euc2ProdToEuc4 (x₁.1, 0))) = _
            rw [preparedThinMap_product_eq_v3, smul_zero]
            exact (Qv.Q.S.whitney l₁).extMap_eq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hF₂ : (S1.B.base l₂).F (S1.ρ l₂) (handleToEuc4 (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)) =
              (Qv.Q.S.whitney l₂).core x₂ := by
            change (Qv.Q.S.whitney l₂).extMap (preparedThinMap (S1.ρ l₂).1 (S1.B.a l₂)
              (euc2ProdToEuc4 (x₂.1, 0))) = _
            rw [preparedThinMap_product_eq_v3, smul_zero]
            exact (Qv.Q.S.whitney l₂).extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact Set.disjoint_left.mp hpw
            ⟨handleToEuc4 (x₁, ⟨0, mem_closedBall_self zero_le_one⟩),
              ⟨(x₁, ⟨0, mem_closedBall_self zero_le_one⟩),
                ⟨by rw [← hj₁', sub_self, norm_zero]; exact (S1.C l₁).size_pos (S1.δ l₁) j₁,
                 mem_ball_self zero_lt_one⟩, rfl⟩, hF₁⟩
            ⟨handleToEuc4 (x₂, ⟨0, mem_closedBall_self zero_le_one⟩),
              ⟨(x₂, ⟨0, mem_closedBall_self zero_le_one⟩),
                ⟨by rw [← hj₂', sub_self, norm_zero]; exact (S1.C l₂).size_pos (S1.δ l₂) j₂,
                 mem_ball_self zero_lt_one⟩, rfl⟩, hF₂.trans hcoreEq⟩
    have hNear12 : (Set.range (Qv.Q.S.whitney l₂).framing ∩ Set.range (Qv.Q.S.whitney l₁).framing).Nonempty :=
      ⟨(S1.B.base l₁).F (S1.ρ l₁) (handleToEuc4 p₁),
        hEq.symm ▸ s24c_baseF_handle_subset_whitney S1 l₂ p₂,
        s24c_baseF_handle_subset_whitney S1 l₁ p₁⟩
    have hNear21 : (Set.range (Qv.Q.S.whitney l₁).framing ∩ Set.range (Qv.Q.S.whitney l₂).framing).Nonempty :=
      ⟨(S1.B.base l₁).F (S1.ρ l₁) (handleToEuc4 p₁),
        s24c_baseF_handle_subset_whitney S1 l₁ p₁,
        hEq.symm ▸ s24c_baseF_handle_subset_whitney S1 l₂ p₂⟩
    have hF_repr : ∀ (l : Qv.Q.S.κ) (j : Fin (C_of l).g) (p : StandardHandle),
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j →
        ∃ v' : ClosedD2, ‖(v' : Euc 2)‖ ≤ ρ_want l ∧
          (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).framing (p.1, v') := by
      intro l j p hp
      have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
      set s := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
      have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hp_r1 : ‖(p.1 : Euc 2)‖ ≤ r₁ l := by
        have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(C_of l).u j‖ + ‖(p.1 : Euc 2) - (C_of l).u j‖ := by
          simpa [add_sub_cancel] using norm_add_le ((C_of l).u j) ((p.1 : Euc 2) - (C_of l).u j)
        have hle := hp.trans ((S1.δ l).2 j).2
        linarith [(hr1_props l).2.2 j]
      have hs_lt : s < ρ_want l := (hZ_force S1 hS1 l).2.2 p.1.1 hp_r1
      let v' : ClosedD2 := ⟨s • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)])⟩
      refine ⟨v', ?_, ?_⟩
      · change ‖s • (p.2 : Euc 2)‖ ≤ ρ_want l
        rw [norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
      · change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) = _
        have hEqH : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 (p.1, v') :=
          preparedThinMap_product_eq_v3 _ _ p.1.1 p.2.1
        rw [hEqH, (Qv.Q.S.whitney l).extMap_eq]
    obtain ⟨v₁', hv₁'_le, hF₁_eq⟩ := hF_repr l₁ j₁ p₁ hp₁
    obtain ⟨v₂', hv₂'_le, hF₂_eq⟩ := hF_repr l₂ j₂ p₂ hp₂
    have hd1 : dist ((Qv.Q.S.whitney l₁).framing (p₁.1, v₁')) ((Qv.Q.S.whitney l₁).core p₁.1) <
        r2bCompactDist (A_of l₁ j₁) (A_of l₂ j₂) / 3 :=
      hρw_disp l₁ l₂ j₁ j₂ hNear12 hDisj_A p₁.1 v₁' hv₁'_le
    have hd2 : dist ((Qv.Q.S.whitney l₂).framing (p₂.1, v₂')) ((Qv.Q.S.whitney l₂).core p₂.1) <
        r2bCompactDist (A_of l₁ j₁) (A_of l₂ j₂) / 3 := by
      rw [r2bCompactDist_comm (A_of l₁ j₁) (A_of l₂ j₂)]
      exact hρw_disp l₂ l₁ j₂ j₁ hNear21 hDisj_A.symm p₂.1 v₂' hv₂'_le
    have hcore_ge : r2bCompactDist (A_of l₁ j₁) (A_of l₂ j₂) ≤
        dist ((Qv.Q.S.whitney l₁).core p₁.1) ((Qv.Q.S.whitney l₂).core p₂.1) :=
      (r2bCompactDist_pos_and_le (hA_cpt l₁ j₁) (hA_cpt l₂ j₂) (hA_ne l₁ j₁) (hA_ne l₂ j₂) hDisj_A).2
        _ ⟨p₁.1, hp₁.trans ((S1.δ l₁).2 j₁).2, rfl⟩ _ ⟨p₂.1, hp₂.trans ((S1.δ l₂).2 j₂).2, rfl⟩
    have hpos : 0 < r2bCompactDist (A_of l₁ j₁) (A_of l₂ j₂) :=
      (r2bCompactDist_pos_and_le (hA_cpt l₁ j₁) (hA_cpt l₂ j₂) (hA_ne l₁ j₁) (hA_ne l₂ j₂) hDisj_A).1
    have hfr_eq : (Qv.Q.S.whitney l₁).framing (p₁.1, v₁') = (Qv.Q.S.whitney l₂).framing (p₂.1, v₂') := by
      rw [← hF₁_eq, ← hF₂_eq, hEq]
    have htri := dist_triangle ((Qv.Q.S.whitney l₁).core p₁.1)
      ((Qv.Q.S.whitney l₁).framing (p₁.1, v₁')) ((Qv.Q.S.whitney l₂).core p₂.1)
    rw [dist_comm ((Qv.Q.S.whitney l₁).core p₁.1) ((Qv.Q.S.whitney l₁).framing (p₁.1, v₁')), hfr_eq] at htri
    rw [hfr_eq] at hd1
    linarith

end KeptBaseProbe

#print axioms r2b_sub24_hLocSub_not_implied_by_chartOK
#print axioms r2b_sub24_hLoc_disj_parShell_obstructed_of_mem
#print axioms r2b_exists_thinning_probe
#print axioms r2b_exists_keptBaseProbe

end Poincare4DModern.Core
