/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_02_PureRealParameterChain4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupF_BranchRoomsAndSlot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05_Gap1UnifiedABPuncturedBaseAndQuarterBends4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A3: Source Radii, Crossing Balls & Collar-Separation Fields (`#2–#8`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA3_CollarAndRadiiFields4D`)

Discharges `SwFinalLedger` / `Sub24_08F3` Group A collar & radius fields **`#2` (`hRsrc0`),
`#3` (`hRsrc1`), `#4` (`hδ0`), `#5` (`hε0`), `#6` (`hε_le`), `#7` (`hu_col_in`), `#8` (`hu_col_disj`)**
over canonical `swFinalGroupF_g Sel`, matching BOTH `SwFinal_02` and `SwMultiGlue_05` verbatim:
1. **`SwFinalGroupA3CollarFields`**: verbatim 7-field bundle (`#2–#8`) matching `Sub24_08F3` / `SwFinal_00`.
2. **`swFinalGroupA3_crossingBalls_and_defaultCollarFields`**: for ANY caller-given per-crossing caps
   `a_cap x i > 0`, builds `(R_src x, a x, u x, δ x, ε_p x)` across all `x : SwFinalGroupFPosIdx Sel`
   giving `‖u₀ x i‖ + 2 * a x i < R_src x < G.r_col x.1 < 1`, pairwise disjoint `ball (u₀ x i) (2 * a x i)`
   (verbatim `SwMultiGlue_05` inputs), and `SwFinalGroupA3CollarFields` (`#2–#8`).
3. **`swFinalGroupA3_multiGlue05_germScaled_collarFields`**: for ANY germ-expansion scales
   `0 < k_exp x i` with `k_exp x i * (1 / 64) < a x i / 2` (matching `SwMultiGlue_05` L300 &
   `SwFinal_GroupA0` verbatim!), proves `SwFinalGroupA3CollarFields` (`#2–#8`) for the exact
   `SwMultiGlue_05` horizontal flank centers `u₀ ± k_exp • ![9 / 8192, 0]`, radii `k_exp * 17 / 65536`,
   and `ε_p = 1 / 512`, plus collar containment inside `ball (u₀ x i) (a x i)` and `ball 0 (R_src x)`.
4. **`swFinalGroupA3_collarFields_of_multiGlue05_outputs`**: 1-line adapter lifting any per-branch
   `SwMultiGlue_05` output directly into `SwFinalGroupA3CollarFields` (`#2–#8`).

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

section GroupA3CollarAndRadii

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Verbatim 7-field `SwFinalLedger` / `Sub24_08F3` collar-and-radii bundle (`#2–#8`). -/
structure SwFinalGroupA3CollarFields (Sel : Extra05EPunctureSelection G)
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (u : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → ℝ) : Prop where
  /-- #2 -/
  hRsrc0 : ∀ x, 0 < R_src x
  /-- #3 -/
  hRsrc1 : ∀ x, R_src x < 1
  /-- #4 -/
  hδ0 : ∀ x j, 0 < δ x j
  /-- #5 -/
  hε0 : ∀ x j, 0 < ε_p x j
  /-- #6 -/
  hε_le : ∀ x j, ε_p x j ≤ 1 / 2
  /-- #7 -/
  hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x
  /-- #8 -/
  hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
    (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖

/-- Exact `SwMultiGlue_05` flank offset vector `± ![9 / 8192, 0]` (`ρ_s = 1 / 4096`). -/
def swFinalGroupA3_flankOffset (isPos : Bool) : Euc 2 :=
  WithLp.toLp 2 ![if isPos then (9 / 2 : ℝ) * (1 / 4096) else -((9 / 2 : ℝ) * (1 / 4096)), 0]

/-- Exact `SwMultiGlue_05` germ-scaled flank puncture centers `u₀ + k_exp • c_{±}`. -/
def swFinalGroupA3_germCenter (Sel : Extra05EPunctureSelection G)
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) : Euc 2 :=
  (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1 +
    k_exp x (swFinalGroupF_parent Sel x j) • swFinalGroupA3_flankOffset (swFinalGroupF_isPos Sel x j)

/-- Exact `SwMultiGlue_05` germ-scaled flank puncture radius `k_exp * (17 / 16) * (1 / 4096)`. -/
def swFinalGroupA3_germRadius (Sel : Extra05EPunctureSelection G)
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) : ℝ :=
  k_exp x (swFinalGroupF_parent Sel x j) * ((17 / 16 : ℝ) * (1 / 4096))

/-- Exact `SwMultiGlue_05` collar factor `ε_p = 1 / 512`. -/
def swFinalGroupA3_eps (Sel : Extra05EPunctureSelection G)
    (x : SwFinalGroupFPosIdx Sel) (_j : Fin (swFinalGroupF_g Sel x)) : ℝ :=
  1 / 512

private lemma swFinalGroupA3_flankOffset_norm (b : Bool) :
    ‖swFinalGroupA3_flankOffset b‖ = (9 / 2 : ℝ) * (1 / 4096) := by
  have hsq : ‖swFinalGroupA3_flankOffset b‖ ^ 2 = ((9 / 2 : ℝ) * (1 / 4096)) ^ 2 := by
    cases b <;>
      (simp only [swFinalGroupA3_flankOffset, Bool.false_eq_true, ↓reduceIte,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]; ring)
  nlinarith [norm_nonneg (swFinalGroupA3_flankOffset b)]

private lemma swFinalGroupA3_flankOffset_diff_norm :
    ‖swFinalGroupA3_flankOffset true - swFinalGroupA3_flankOffset false‖ = 9 * (1 / 4096 : ℝ) := by
  have hsq : ‖swFinalGroupA3_flankOffset true - swFinalGroupA3_flankOffset false‖ ^ 2 =
      (9 * (1 / 4096 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [swFinalGroupA3_flankOffset, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (swFinalGroupA3_flankOffset true - swFinalGroupA3_flankOffset false)]

/-- **Global Crossing-Ball & Default Collar Chain (`#2–#8`)**:
On ANY `G, Sel` and ANY positive per-crossing radius caps `a_cap x i > 0`, instantiates
`SwFinal_02.swFinal02_multiP_sourceRadiusChain` simultaneously across ALL positive branches `x`,
delivering `R_src x < G.r_col x.1 < 1`, pairwise-disjoint crossing balls `ball (u₀ x i) (2 * a x i)`
inside `ball 0 (R_src x)`, and verbatim **Ledger Fields `#2–#8`** (`SwFinalGroupA3CollarFields`)! -/
theorem swFinalGroupA3_crossingBalls_and_defaultCollarFields
    (Sel : Extra05EPunctureSelection G)
    (a_cap : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (ha_cap : ∀ x i, 0 < a_cap x i) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (u : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → Euc 2)
      (δ ε_p : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → ℝ),
      (∀ x, R_src x < G.r_col x.1) ∧
      (∀ x i, 0 < a x i ∧ a x i ≤ a_cap x i ∧
        ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x ∧
        ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < G.r_col x.1) ∧
      (∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
        Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
          (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j))) ∧
      SwFinalGroupA3CollarFields Sel R_src u δ ε_p ∧
      (∀ x j, Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ⊆ Metric.ball 0 (R_src x)) := by
  classical
  have hOne : ∀ x : SwFinalGroupFPosIdx Sel,
      ∃ (R_s : ℝ) (a_x : Fin (swFinalGroupF_n Sel x) → ℝ)
        (u_x : Fin (swFinalGroupF_g Sel x) → Euc 2) (δ_x ε_x : Fin (swFinalGroupF_g Sel x) → ℝ),
        0 < R_s ∧ R_s < G.r_col x.1 ∧ R_s < 1 ∧
        (∀ i, 0 < a_x i ∧ a_x i ≤ a_cap x i ∧
          ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a_x i < R_s ∧
          ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a_x i < G.r_col x.1) ∧
        Pairwise (fun i j : Fin (swFinalGroupF_n Sel x) =>
          Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a_x i))
            (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a_x j))) ∧
        (∀ j, 0 < δ_x j ∧ 0 < ε_x j ∧ ε_x j ≤ 1 / 2) ∧
        (∀ j, ‖u_x j‖ + (1 + ε_x j) * δ_x j < R_s) ∧
        Pairwise (fun j₁ j₂ => (1 + ε_x j₁) * δ_x j₁ + (1 + ε_x j₂) * δ_x j₂ < ‖u_x j₁ - u_x j₂‖) ∧
        (∀ j, Metric.closedBall (u_x j) ((1 + ε_x j) * δ_x j) ⊆ Metric.ball 0 R_s) := fun x =>
    swFinal02_multiP_sourceRadiusChain
      (by linarith [(G.hr_col x.1).1] : 0 < G.r_col x.1) (G.hr_col x.1).2
      (fun i => (swFinalGroupF_puncEquiv Sel x i).1.1)
      (fun i => Sel.P_lt_rcol x.1 (swFinalGroupF_puncEquiv Sel x i).1 (swFinalGroupF_puncEquiv Sel x i).2)
      (fun i₁ i₂ hEq => (swFinalGroupF_puncEquiv Sel x).injective (Subtype.ext (Subtype.ext hEq)))
      (a_cap x) (ha_cap x)
  choose R_src a u δ ε_p hR0 hRrc hR1 ha hSep hδε hColIn hColDisj hColSub using hOne
  exact ⟨R_src, a, u, δ, ε_p, hRrc, ha, hSep,
    ⟨hR0, hR1, fun x j => (hδε x j).1, fun x j => (hδε x j).2.1,
      fun x j => (hδε x j).2.2, hColIn, hColDisj⟩, hColSub⟩

/-- **Exact `SwMultiGlue_05` / `SwFinal_GroupA0` Germ-Scaled Collar Fields (`#2–#8`)**:
Given ANY crossing-ball radii `(R_src, a)` from `swFinalGroupA3_crossingBalls_and_defaultCollarFields`
and ANY germ-expansion scales `0 < k_exp x i` satisfying `k_exp x i * (1 / 64) < a x i / 2`
(exact `SwMultiGlue_05` L300 condition), certifies ALL 7 verbatim **Ledger Fields `#2–#8`**
for `swFinalGroupA3_germCenter`, `swFinalGroupA3_germRadius`, and `swFinalGroupA3_eps` (`1 / 512`),
plus strict collar containment inside `ball (u₀ x i) (a x i)` and `ball 0 (R_src x)`! -/
theorem swFinalGroupA3_multiGlue05_germScaled_collarFields
    (Sel : Extra05EPunctureSelection G)
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    (hR0 : ∀ x, 0 < R_src x) (hR1 : ∀ x, R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_in : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (hk0 : ∀ x i, 0 < k_exp x i)
    (hk_small : ∀ x i, k_exp x i * (1 / 64 : ℝ) < a x i / 2) :
    let u := swFinalGroupA3_germCenter Sel k_exp
    let δ := swFinalGroupA3_germRadius Sel k_exp
    let ε_p := swFinalGroupA3_eps Sel
    SwFinalGroupA3CollarFields Sel R_src u δ ε_p ∧
    (∀ x j, Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ⊆
      Metric.ball (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1
        (a x (swFinalGroupF_parent Sel x j))) ∧
    (∀ x j, Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ⊆ Metric.ball 0 (R_src x)) := by
  intro u δ ε_p
  have hOff_norm (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
      ‖u x j - (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1‖ =
        k_exp x (swFinalGroupF_parent Sel x j) * ((9 / 2 : ℝ) * (1 / 4096)) := by
    dsimp only [u, swFinalGroupA3_germCenter]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hk0 x _).le, swFinalGroupA3_flankOffset_norm]
  have hCol_in_a (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
      ‖u x j - (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1‖ +
        (1 + ε_p x j) * δ x j < a x (swFinalGroupF_parent Sel x j) := by
    rw [hOff_norm x j]
    have hki := hk0 x (swFinalGroupF_parent Sel x j)
    have hks := hk_small x (swFinalGroupF_parent Sel x j)
    have hai := ha0 x (swFinalGroupF_parent Sel x j)
    dsimp only [ε_p, δ, swFinalGroupA3_eps, swFinalGroupA3_germRadius]; linarith
  have hCol_in_Rsrc (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
      ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x := by
    have htri := norm_add_le (u x j - (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1)
      (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1
    rw [sub_add_cancel] at htri
    linarith [hCol_in_a x j, ha_in x (swFinalGroupF_parent Sel x j), ha0 x (swFinalGroupF_parent Sel x j)]
  have hCol_disj (x : SwFinalGroupFPosIdx Sel) :
      Pairwise fun j₁ j₂ : Fin (swFinalGroupF_g Sel x) =>
        (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖ := by
    intro j₁ j₂ hne
    by_cases hp : swFinalGroupF_parent Sel x j₁ = swFinalGroupF_parent Sel x j₂
    · have his : swFinalGroupF_isPos Sel x j₁ ≠ swFinalGroupF_isPos Sel x j₂ := by
        intro hEq; apply hne; ext
        have hpv := congrArg Fin.val hp
        by_cases h1 : j₁.1 < swFinalGroupF_n Sel x <;> by_cases h2 : j₂.1 < swFinalGroupF_n Sel x
        · simp only [swFinalGroupF_parent, h1, h2, ↓reduceDIte] at hpv; exact hpv
        · simp only [swFinalGroupF_isPos, h1, h2, decide_true, decide_false] at hEq; cases hEq
        · simp only [swFinalGroupF_isPos, h1, h2, decide_true, decide_false] at hEq; cases hEq
        · simp only [swFinalGroupF_parent, h1, h2, ↓reduceDIte] at hpv; omega
      have hdiff : ‖u x j₁ - u x j₂‖ = k_exp x (swFinalGroupF_parent Sel x j₁) * (9 * (1 / 4096 : ℝ)) := by
        dsimp only [u, swFinalGroupA3_germCenter]
        rw [hp, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (hk0 x _).le]
        cases h1 : swFinalGroupF_isPos Sel x j₁ <;> cases h2 : swFinalGroupF_isPos Sel x j₂
        · exact (his (h1.trans h2.symm)).elim
        · rw [norm_sub_rev, swFinalGroupA3_flankOffset_diff_norm]
        · rw [swFinalGroupA3_flankOffset_diff_norm]
        · exact (his (h1.trans h2.symm)).elim
      have hki := hk0 x (swFinalGroupF_parent Sel x j₁)
      dsimp only [ε_p, δ, swFinalGroupA3_eps, swFinalGroupA3_germRadius]
      rw [hdiff, ← hp]; linarith
    · have hball := ha_sep x hp
      let p₁ := (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j₁)).1.1
      let p₂ := (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j₂)).1.1
      have hdist_p : 2 * a x (swFinalGroupF_parent Sel x j₁) + 2 * a x (swFinalGroupF_parent Sel x j₂) ≤ ‖p₁ - p₂‖ := by
        by_contra hlt; push Not at hlt
        have hpos_sum : 0 < 2 * a x (swFinalGroupF_parent Sel x j₁) + 2 * a x (swFinalGroupF_parent Sel x j₂) := by
          linarith [ha0 x (swFinalGroupF_parent Sel x j₁), ha0 x (swFinalGroupF_parent Sel x j₂)]
        let t : ℝ := (2 * a x (swFinalGroupF_parent Sel x j₁)) /
          (2 * a x (swFinalGroupF_parent Sel x j₁) + 2 * a x (swFinalGroupF_parent Sel x j₂))
        let mid : Euc 2 := p₁ + t • (p₂ - p₁)
        have ht0 : 0 < t := div_pos (by linarith [ha0 x (swFinalGroupF_parent Sel x j₁)]) hpos_sum
        have ht1 : t < 1 := (div_lt_one hpos_sum).mpr (by linarith [ha0 x (swFinalGroupF_parent Sel x j₂)])
        have hm1 : mid ∈ Metric.ball p₁ (2 * a x (swFinalGroupF_parent Sel x j₁)) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : mid - p₁ = t • (p₂ - p₁) := by dsimp only [mid]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
          have hmul : t * (2 * a x (swFinalGroupF_parent Sel x j₁) + 2 * a x (swFinalGroupF_parent Sel x j₂)) =
              2 * a x (swFinalGroupF_parent Sel x j₁) := div_mul_cancel₀ _ hpos_sum.ne'
          nlinarith
        have hm2 : mid ∈ Metric.ball p₂ (2 * a x (swFinalGroupF_parent Sel x j₂)) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : mid - p₂ = (1 - t) • (p₁ - p₂) := by dsimp only [mid]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t)]
          have hmul : t * (2 * a x (swFinalGroupF_parent Sel x j₁) + 2 * a x (swFinalGroupF_parent Sel x j₂)) =
              2 * a x (swFinalGroupF_parent Sel x j₁) := div_mul_cancel₀ _ hpos_sum.ne'
          have h1t : (1 - t) * (2 * a x (swFinalGroupF_parent Sel x j₁) + 2 * a x (swFinalGroupF_parent Sel x j₂)) =
              2 * a x (swFinalGroupF_parent Sel x j₂) := by linarith
          nlinarith
        exact Set.disjoint_left.mp hball hm1 hm2
      have htri : ‖p₁ - p₂‖ ≤ ‖u x j₁ - p₁‖ + ‖u x j₁ - u x j₂‖ + ‖u x j₂ - p₂‖ := by
        have h1 : p₁ - p₂ = -(u x j₁ - p₁) + (u x j₁ - u x j₂) + (u x j₂ - p₂) := by abel
        calc ‖p₁ - p₂‖ = ‖(-(u x j₁ - p₁) + (u x j₁ - u x j₂)) + (u x j₂ - p₂)‖ := by rw [h1]
          _ ≤ ‖-(u x j₁ - p₁) + (u x j₁ - u x j₂)‖ + ‖u x j₂ - p₂‖ := norm_add_le _ _
          _ ≤ (‖-(u x j₁ - p₁)‖ + ‖u x j₁ - u x j₂‖) + ‖u x j₂ - p₂‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = ‖u x j₁ - p₁‖ + ‖u x j₁ - u x j₂‖ + ‖u x j₂ - p₂‖ := by rw [norm_neg]
      linarith [hCol_in_a x j₁, hCol_in_a x j₂, ha0 x (swFinalGroupF_parent Sel x j₁),
        ha0 x (swFinalGroupF_parent Sel x j₂)]
  refine ⟨⟨hR0, hR1,
      fun x j => mul_pos (hk0 x _) (by norm_num),
      fun _ _ => by dsimp only [ε_p, swFinalGroupA3_eps]; norm_num,
      fun _ _ => by dsimp only [ε_p, swFinalGroupA3_eps]; norm_num,
      hCol_in_Rsrc, hCol_disj⟩, ?_, ?_⟩
  · intro x j z hz
    rw [Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri := norm_add_le (z - u x j)
      (u x j - (swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)).1.1)
    rw [sub_add_sub_cancel] at htri
    linarith [hCol_in_a x j]
  · intro x j z hz
    rw [mem_ball_zero_iff]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri := norm_add_le (z - u x j) (u x j); rw [sub_add_cancel] at htri
    linarith [hCol_in_Rsrc x j]

/-- **1-Line `SwMultiGlue_05` Output Adapter (`#2–#8`)**:
Directly lifts ANY per-branch `SwMultiGlue_05` output `(R_src, u, δ)` (`ε_p = 1 / 512`) into
`SwFinalGroupA3CollarFields` (`#2–#8`)! -/
theorem swFinalGroupA3_collarFields_of_multiGlue05_outputs
    (Sel : Extra05EPunctureSelection G)
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hR0 : ∀ x, 0 < R_src x) (hRrc : ∀ x, R_src x < G.r_col x.1)
    (hδ0 : ∀ x j, 0 < δ x j)
    (hColIn : ∀ x j, ‖u x j‖ + (1 + (1 / 512 : ℝ)) * δ x j < R_src x)
    (hColDisj : ∀ x, Pairwise fun j₁ j₂ =>
      (1 + (1 / 512 : ℝ)) * δ x j₁ + (1 + (1 / 512 : ℝ)) * δ x j₂ < ‖u x j₁ - u x j₂‖) :
    SwFinalGroupA3CollarFields Sel R_src u δ (swFinalGroupA3_eps Sel) :=
  ⟨hR0, fun x => (hRrc x).trans (G.hr_col x.1).2, hδ0,
    fun _ _ => by dsimp only [swFinalGroupA3_eps]; norm_num,
    fun _ _ => by dsimp only [swFinalGroupA3_eps]; norm_num,
    hColIn, hColDisj⟩

omit [SecondCountableTopology M] in
/-- **Core-Preserving Guided-Tube Slide (`#475` / `#476` #4)**:
Upgrades `SwV3BGlue_04A.swV3BGlue04_guidedTube_slide_diffeo` (without touching `Sub24Seal_10`) by
exposing exact `(z 1, z 2, z 3)` preservation from `swV3BGlue04_rigidBox_slide_euc4`, immediately
yielding `∀ x, Φ_slide x ∈ S_core ↔ x ∈ S_core` for any set `S_core` meeting `Φ_tube '' K_box`
precisely on `{z 2 = 0 ∧ z 3 = 0}` (such as `(G.C (y p)).disc.core` along a partner tube!). -/
theorem swFinalGroupA3_guidedTube_slide_preserves_w0
    {U_tube : Set Euc4} {Φ_tube : Euc4 → M}
    (hU_open : IsOpen U_tube)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_tube U_tube)
    (hΦ_bij : ∀ z ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube z) ∘ Φ_tube) z))
    (hΦ_inj : Set.InjOn Φ_tube U_tube)
    {s₀ s₁ r_t δ_t r_s r_in r_out : ℝ}
    (hs : s₀ < s₁) (hrt : 0 < r_t) (hδt : 0 < δ_t) (hrs : 0 < r_s)
    (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U_tube) :
    let K_box : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
        z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out}
    let boxOpen : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
        z 1 ∈ Set.Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    ∃ Φ_slide : SmoothDiffeo4D M,
      (∀ x : M, x ∉ Φ_tube '' boxOpen → Φ_slide x = x) ∧
      MapsTo Φ_slide (Φ_tube '' boxOpen) (Φ_tube '' boxOpen) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ r_t → |y₁| ≤ r_s / 3 → ‖w‖ ≤ r_in →
        Φ_slide (Φ_tube (WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1])) =
          Φ_tube (WithLp.toLp 2 ![s₁ + t, y₁, w 0, w 1])) ∧
      (∀ z ∈ K_box, ∃ z' ∈ K_box, Φ_slide (Φ_tube z) = Φ_tube z' ∧
        z' 1 = z 1 ∧ z' 2 = z 2 ∧ z' 3 = z 3) ∧
      (∀ S_core : Set M, (∀ z ∈ K_box, Φ_tube z ∈ S_core ↔ z 2 = 0 ∧ z 3 = 0) →
        ∀ x : M, Φ_slide x ∈ S_core ↔ x ∈ S_core) := by
  intro K_box boxOpen
  have hB_open : IsOpen boxOpen :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hK_cpt : IsCompact K_box := by
    let S_p : Set (Euc 2 × Euc 2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) ×ˢ
      Metric.closedBall (0 : Euc 2) r_out
    have hEq : K_box = euc2ProdToEuc4 '' S_p := by
      ext z; constructor
      · rintro ⟨h0, h1, hw⟩
        refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
          mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        fin_cases i; exact h0; exact h1
      · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
        exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _),
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
    rw [hEq]
    exact (((isCompact_univ_pi fun i => by fin_cases i; exact isCompact_Icc; exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image
        euc2ProdToEuc4CLM.continuous
  have hBK : boxOpen ⊆ K_box := fun _ h =>
    ⟨Set.Ioo_subset_Icc_self h.1, Set.Ioo_subset_Icc_self h.2.1, h.2.2.le⟩
  obtain ⟨g, hg_id, hg_pres, _, hg_shift⟩ := swV3BGlue04_rigidBox_slide_euc4 hs hrt hδt hrs hrin hrio
  obtain ⟨Ψ, hΨ_on, hΨ_out, hΨ_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hU_open hB_open hK_cpt hBK hK_sub hΦ_cd hΦ_bij hΦ_inj g hg_id
  have hg_mapsK : ∀ z ∈ K_box, g.toEquiv z ∈ K_box := fun z hz => by
    by_cases hbo : z ∈ boxOpen
    · by_contra hnot
      have hnot_bo : g.toEquiv z ∉ boxOpen := fun h => hnot (hBK h)
      have hfix : g.toEquiv (g.toEquiv z) = g.toEquiv z := hg_id (g.toEquiv z) hnot_bo
      have heq : g.toEquiv z = z := g.toEquiv.injective hfix
      exact hnot_bo (heq.symm ▸ hbo)
    · rw [hg_id z hbo]; exact hz
  have hpres_K : ∀ z ∈ K_box, ∃ z' ∈ K_box, Ψ (Φ_tube z) = Φ_tube z' ∧
      z' 1 = z 1 ∧ z' 2 = z 2 ∧ z' 3 = z 3 := fun z hz =>
    ⟨g.toEquiv z, hg_mapsK z hz, hΨ_on z hz, hg_pres z⟩
  refine ⟨Ψ, hΨ_out, hΨ_maps, ?_, hpres_K, ?_⟩
  · intro t y₁ w ht hy₁ hw
    let z : Euc4 := WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1]
    have hzK : z ∈ K_box := by
      refine ⟨⟨by change s₀ - r_t - δ_t ≤ s₀ + t; linarith [(abs_le.mp ht).1],
        by change s₀ + t ≤ s₁ + r_t + δ_t; linarith [(abs_le.mp ht).2]⟩,
        ⟨by change -r_s ≤ y₁; linarith [(abs_le.mp hy₁).1],
         by change y₁ ≤ r_s; linarith [(abs_le.mp hy₁).2]⟩, ?_⟩
      have hsnd : (euc4ToEuc2Prod z).2 = w := by ext i; fin_cases i <;> rfl
      rw [hsnd]; linarith
    rw [hΨ_on z hzK, hg_shift t y₁ w ht hy₁ hw]
  · intro S_core hS x
    by_cases hx : x ∈ Φ_tube '' boxOpen
    · rcases hx with ⟨z, hz, rfl⟩
      rcases hpres_K z (hBK hz) with ⟨z', hz'K, hEq, _, h2, h3⟩
      rw [hEq, hS z' hz'K, hS z (hBK hz), h2, h3]
    · rw [hΨ_out x hx]

end GroupA3CollarAndRadii

#print axioms Poincare4DModern.Core.swFinalGroupA3_crossingBalls_and_defaultCollarFields
#print axioms Poincare4DModern.Core.swFinalGroupA3_multiGlue05_germScaled_collarFields
#print axioms Poincare4DModern.Core.swFinalGroupA3_collarFields_of_multiGlue05_outputs
#print axioms Poincare4DModern.Core.swFinalGroupA3_guidedTube_slide_preserves_w0

end Poincare4DModern.Core
