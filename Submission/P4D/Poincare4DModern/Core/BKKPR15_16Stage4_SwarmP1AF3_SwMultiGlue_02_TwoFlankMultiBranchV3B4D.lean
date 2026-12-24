/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01_DisjointSupportCrossingIter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwMultiGlue_02`: 2-Flank Within-Ball Sub-Layout, Global Self-Injectivity, Multi-Branch Body Disjointness & 1-Call `Sub24_07B` → `CdxAstraV3BStagePaths` Assembler
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_02_TwoFlankMultiBranchV3B4D`)

Bridges single-crossing source-local steps (both distinct `x ≠ y` and self-hit `x = y`, A-partner and
B-partner with 2 flanks per crossing) directly into compiled `Sub24_07B` + `SwRootWire_04` →
literal `SmoothModelSurfaceStage4D b` carrying `CdxAstraV3BStagePaths S (v6StepDKbB Qv)`:

1. `swMultiGlue02_canonical_twoFlank_sublayout` & `swMultiGlue02_lift_local_guards_to_global`:
   Separates each crossing ball `ball (u i) (r_in i)` into 1 wall-patch guard ball `closedBall (w i) (R_w i)`
   and its owning flank-puncture guard balls `closedBall (p j) (R_p j)` (e.g. `±` flanks of a B-partner
   2-hit finger push), promoting local within-ball disjointness to global pairwise disjointness inside
   `ball 0 (1/2)` and yielding `‖p j‖ + δ j < 1/2` and `Pairwise (δ j₁ + δ j₂ < ‖p j₁ - p j₂‖)`.
2. `swMultiGlue02_punctured_base_global_inj` & `swMultiGlue02_multiBranch_bodies_pairwise_disjoint`:
   Proves global `InjOn W_N.extMap` on the punctured base (handling self-hits via source-local splitting
   into fixed `OldBase` vs modified `Finger i`) and global `Pairwise` disjointness of all `.parallelTorus`
   Stage-2 bodies across distinct branches `x ≠ y`.
3. `swMultiGlue02_fin_twoFlank_stage_and_v3bStagePaths` &
   `swMultiGlue02_fin_twoFlank_stage_of_convexRealWall`:
   1-call multi-crossing 2-flank assembler building a literal `S : SmoothModelSurfaceStage4D b` via
   compiled `Sub24_07B.sub24_07B_ofMultiPuncturedBase_outerAnnulus` (at `R_src = R_out = 1/2`),
   certifying BOTH `Sub24V3BStageClearAt S (1/2) K_bB` AND `CdxAstraV3BStagePaths S K_bB` (with
   automatic `SwCaseAAlt_05` real-chart `hFiber_iff` + `SwMultiGlue_01B` convex ray exit!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

/-! ## Section 1: 2-Flank Within-Ball Sub-Layout & Global Guard Separation -/

section TwoFlankSublayout

/-- Explicit canonical 2-flank sub-layout inside any crossing ball `ball u r_in` (`0 < r_in`):
- wall-patch guard ball `closedBall u (r_in / 4)`,
- `+` flank puncture guard ball `closedBall (u + (r_in / 2) • e₁) (r_in / 8)`,
- `-` flank puncture guard ball `closedBall (u - (r_in / 2) • e₁) (r_in / 8)`.
All 3 closed balls lie strictly inside `ball u r_in` and are pairwise disjoint. -/
theorem swMultiGlue02_canonical_twoFlank_sublayout (u : Euc 2) {r_in : ℝ} (hr : 0 < r_in) :
    let e₁ : Euc 2 := WithLp.toLp 2 ![0, 1]
    let pPlus : Euc 2 := u + (r_in / 2) • e₁
    let pMinus : Euc 2 := u - (r_in / 2) • e₁
    closedBall u (r_in / 4) ⊆ ball u r_in ∧
    closedBall pPlus (r_in / 8) ⊆ ball u r_in ∧
    closedBall pMinus (r_in / 8) ⊆ ball u r_in ∧
    Disjoint (closedBall u (r_in / 4)) (closedBall pPlus (r_in / 8)) ∧
    Disjoint (closedBall u (r_in / 4)) (closedBall pMinus (r_in / 8)) ∧
    Disjoint (closedBall pPlus (r_in / 8)) (closedBall pMinus (r_in / 8)) := by
  intro e₁ pPlus pMinus
  have he₁ : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hPlus_u : ‖pPlus - u‖ = r_in / 2 := by
    dsimp only [pPlus]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), he₁, mul_one]
  have hMinus_u : ‖pMinus - u‖ = r_in / 2 := by
    have hEq : pMinus - u = -((r_in / 2) • e₁) := by dsimp only [pMinus]; abel
    rw [hEq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he₁, mul_one]
  have hPlus_Minus : ‖pPlus - pMinus‖ = r_in := by
    have hEq : pPlus - pMinus = r_in • e₁ := by
      ext i; fin_cases i <;> simp [pPlus, pMinus, e₁]
    rw [hEq, norm_smul, Real.norm_of_nonneg hr.le, he₁, mul_one]
  refine ⟨closedBall_subset_ball (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_ball_iff_norm]
    have h1 : ‖x - pPlus‖ ≤ r_in / 8 := mem_closedBall_iff_norm.mp hx
    have htri : ‖x - u‖ ≤ ‖x - pPlus‖ + ‖pPlus - u‖ := by
      have : x - u = (x - pPlus) + (pPlus - u) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  · intro x hx
    rw [mem_ball_iff_norm]
    have h1 : ‖x - pMinus‖ ≤ r_in / 8 := mem_closedBall_iff_norm.mp hx
    have htri : ‖x - u‖ ≤ ‖x - pMinus‖ + ‖pMinus - u‖ := by
      have : x - u = (x - pMinus) + (pMinus - u) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  · rw [Set.disjoint_left]
    intro x hxu hxp
    have h1 : ‖x - u‖ ≤ r_in / 4 := mem_closedBall_iff_norm.mp hxu
    have h2 : ‖pPlus - x‖ ≤ r_in / 8 := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp hxp
    have htri : ‖pPlus - u‖ ≤ ‖pPlus - x‖ + ‖x - u‖ := by
      have : pPlus - u = (pPlus - x) + (x - u) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  · rw [Set.disjoint_left]
    intro x hxu hxm
    have h1 : ‖x - u‖ ≤ r_in / 4 := mem_closedBall_iff_norm.mp hxu
    have h2 : ‖pMinus - x‖ ≤ r_in / 8 := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp hxm
    have htri : ‖pMinus - u‖ ≤ ‖pMinus - x‖ + ‖x - u‖ := by
      have : pMinus - u = (pMinus - x) + (x - u) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  · rw [Set.disjoint_left]
    intro x hxp hxm
    have h1 : ‖pPlus - x‖ ≤ r_in / 8 := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp hxp
    have h2 : ‖x - pMinus‖ ≤ r_in / 8 := mem_closedBall_iff_norm.mp hxm
    have htri : ‖pPlus - pMinus‖ ≤ ‖pPlus - x‖ + ‖x - pMinus‖ := by
      have : pPlus - pMinus = (pPlus - x) + (x - pMinus) := by abel
      rw [this]; exact norm_add_le _ _
    linarith

private lemma swMultiGlue02_norm_add_lt_of_closedBall_sub {c : Euc 2} {ρ R : ℝ}
    (hρ : 0 < ρ) (hSub : closedBall c ρ ⊆ ball (0 : Euc 2) R) : ‖c‖ + ρ < R := by
  let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  let dir : Euc 2 := if c = 0 then e₀ else ‖c‖⁻¹ • c
  have hdir : ‖dir‖ = 1 := by
    dsimp only [dir]
    split_ifs with h0
    · exact he₀
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hmem : c + ρ • dir ∈ closedBall c ρ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hρ.le, hdir, mul_one]
  have hsum : ‖c + ρ • dir‖ = ‖c‖ + ρ := by
    dsimp only [dir]
    split_ifs with h0
    · rw [h0, zero_add, norm_zero, zero_add, norm_smul, Real.norm_of_nonneg hρ.le, he₀, mul_one]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
      have heq : c + ρ • (‖c‖⁻¹ • c) = (1 + ρ * ‖c‖⁻¹) • c := by rw [smul_smul, add_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  exact hsum ▸ mem_ball_zero_iff.mp (hSub hmem)

/-- Promotes **within-ball** disjointness of flank punctures and wall-patch guard balls inside `N`
pairwise-disjoint crossing balls `closedBall (u i) (r i) ⊆ ball 0 (1/2)` to **global** pairwise
disjointness, `Sub24_07B` puncture bounds (`‖p j‖ + δ j < 1/2` and `δ j₁ + δ j₂ < ‖p j₁ - p j₂‖`),
and `SwMultiGlue_01B` guard-ball separation. -/
theorem swMultiGlue02_lift_local_guards_to_global {N g : ℕ}
    (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r i₁)) (closedBall (u i₂) (r i₂)))
    (w : Fin N → Euc 2) (R_w : Fin N → ℝ)
    (hW_in : ∀ i, closedBall (w i) (R_w i) ⊆ ball (u i) (r_in i))
    (owner : Fin g → Fin N)
    (p : Fin g → Euc 2) (δ R_p : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hδ_lt : ∀ j, δ j < R_p j)
    (hP_in : ∀ j, closedBall (p j) (R_p j) ⊆ ball (u (owner j)) (r_in (owner j)))
    (hP_local_disj : ∀ j₁ j₂, j₁ ≠ j₂ → owner j₁ = owner j₂ →
      Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)))
    (hPW_local_disj : ∀ j, Disjoint (closedBall (p j) (R_p j)) (closedBall (w (owner j)) (R_w (owner j)))) :
    (∀ j, ‖p j‖ + δ j < 1 / 2) ∧
    (Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖p j₁ - p j₂‖) ∧
    (∀ j, closedBall (p j) (R_p j) ⊆ ball (0 : Euc 2) 1) ∧
    (Pairwise fun j₁ j₂ => Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂))) ∧
    (∀ i, closedBall (w i) (R_w i) ⊆ ball (0 : Euc 2) 1) ∧
    (Pairwise fun i₁ i₂ => Disjoint (closedBall (w i₁) (R_w i₁)) (closedBall (w i₂) (R_w i₂))) ∧
    (∀ j i, Disjoint (closedBall (p j) (R_p j)) (closedBall (w i) (R_w i))) := by
  have hSub_u (i : Fin N) : ball (u i) (r_in i) ⊆ closedBall (u i) (r i) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_lt i).le)
  have hP_half (j : Fin g) : closedBall (p j) (R_p j) ⊆ ball (0 : Euc 2) (1 / 2) :=
    (hP_in j).trans ((hSub_u (owner j)).trans (hBall_half (owner j)))
  have hP_one (j : Fin g) : closedBall (p j) (R_p j) ⊆ ball (0 : Euc 2) 1 :=
    (hP_half j).trans (ball_subset_ball (by norm_num))
  have hW_one (i : Fin N) : closedBall (w i) (R_w i) ⊆ ball (0 : Euc 2) 1 :=
    (hW_in i).trans ((hSub_u i).trans ((hBall_half i).trans (ball_subset_ball (by norm_num))))
  have hP_disj : Pairwise fun j₁ j₂ => Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)) := by
    intro j₁ j₂ hne
    by_cases hown : owner j₁ = owner j₂
    · exact hP_local_disj j₁ j₂ hne hown
    · exact (hU_disj hown).mono ((hP_in j₁).trans (hSub_u _)) ((hP_in j₂).trans (hSub_u _))
  have hW_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (w i₁) (R_w i₁)) (closedBall (w i₂) (R_w i₂)) :=
    fun i₁ i₂ hne => (hU_disj hne).mono ((hW_in i₁).trans (hSub_u _)) ((hW_in i₂).trans (hSub_u _))
  have hPW_disj : ∀ j i, Disjoint (closedBall (p j) (R_p j)) (closedBall (w i) (R_w i)) := by
    intro j i
    by_cases hown : owner j = i
    · subst hown; exact hPW_local_disj j
    · exact (hU_disj hown).mono ((hP_in j).trans (hSub_u _)) ((hW_in i).trans (hSub_u _))
  have hp_lt_half : ∀ j, ‖p j‖ + δ j < 1 / 2 := fun j =>
    swMultiGlue02_norm_add_lt_of_closedBall_sub (hδ0 j)
      ((closedBall_subset_closedBall (hδ_lt j).le).trans (hP_half j))
  have hp_sep : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖p j₁ - p j₂‖ := by
    intro j₁ j₂ hne
    by_contra hle; push Not at hle
    have hsum_pos : 0 < δ j₁ + δ j₂ := add_pos (hδ0 j₁) (hδ0 j₂)
    let t : ℝ := δ j₁ / (δ j₁ + δ j₂)
    let z : Euc 2 := p j₁ + t • (p j₂ - p j₁)
    have ht_nn : 0 ≤ t := div_nonneg (hδ0 j₁).le hsum_pos.le
    have h1t_eq : 1 - t = δ j₂ / (δ j₁ + δ j₂) := by
      dsimp only [t]; field_simp [hsum_pos.ne']; ring
    have h1t_nn : 0 ≤ 1 - t := by rw [h1t_eq]; exact div_nonneg (hδ0 j₂).le hsum_pos.le
    have hz1 : z ∈ closedBall (p j₁) (R_p j₁) := by
      rw [mem_closedBall_iff_norm]
      have hsub : z - p j₁ = t • (p j₂ - p j₁) := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_nn, norm_sub_rev]
      have hle' : t * ‖p j₁ - p j₂‖ ≤ δ j₁ := by
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
        nlinarith [hδ0 j₁]
      linarith [hδ_lt j₁]
    have hz2 : z ∈ closedBall (p j₂) (R_p j₂) := by
      rw [mem_closedBall_iff_norm]
      have hsub : z - p j₂ = (1 - t) • (p j₁ - p j₂) := by
        dsimp only [z]
        rw [sub_smul, one_smul, show p j₂ - p j₁ = -(p j₁ - p j₂) by abel, smul_neg]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg h1t_nn]
      have hle' : (1 - t) * ‖p j₁ - p j₂‖ ≤ δ j₂ := by
        rw [h1t_eq, div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
        nlinarith [hδ0 j₂]
      linarith [hδ_lt j₂]
    exact Set.disjoint_left.mp (hP_disj hne) hz1 hz2
  exact ⟨hp_lt_half, hp_sep, hP_one, hP_disj, hW_one, hW_disj, hPW_disj⟩

end TwoFlankSublayout

/-! ## Section 2: Global Self-Injectivity & Multi-Branch Body Pairwise Disjointness -/

section GlobalInjectivityAndMultiBranch

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Punctured-base global `InjOn` and exact image decomposition for a `Fin N` composite framed disc
`W_N` (handling both distinct crossings and self-hits simultaneously via fixed `OldBase` vs
localized `Finger i`). -/
theorem swMultiGlue02_punctured_base_global_inj {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ W_N : CInfFramedDisc b)
    {N g : ℕ} (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r i₁)) (closedBall (u i₂) (r i₂)))
    (W_step : Fin N → CInfFramedDisc b)
    (hWN_in : ∀ i (z : Euc4), ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → W_N.extMap z = (W_step i).extMap z)
    (hWN_out : ∀ z : Euc4, (∀ i, r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖) → W_N.extMap z = W₀.extMap z)
    (owner : Fin g → Fin N)
    (p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hP_in : ∀ j, closedBall (p j) (δ j) ⊆ ball (u (owner j)) (r_in (owner j)))
    (hOld_inj : InjOn W₀.extMap (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}))
    (hStep_inj : ∀ i, InjOn (W_step i).extMap
      (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
    (hStep_off_old : ∀ i, Disjoint
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      (W₀.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (hStep_pw : Pairwise fun i₁ i₂ => Disjoint
      ((W_step i₁).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₁‖ < r_in i₁ ∧
        ∀ j, owner j = i₁ → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      ((W_step i₂).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₂‖ < r_in i₂ ∧
        ∀ j, owner j = i₂ → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))) :
    InjOn W_N.extMap (handleToEuc4 '' {q : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(q.1 : Euc 2) - p j‖}) ∧
    W_N.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(q.1 : Euc 2) - p j‖}) =
      W₀.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}) ∪
      ⋃ i : Fin N, (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}) := by
  have hSub_u (i : Fin N) : ball (u i) (r_in i) ⊆ closedBall (u i) (r i) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_lt i).le)
  have hBall_uniq : ∀ (i₁ i₂ : Fin N) (w : Euc 2),
      ‖w - u i₁‖ < r_in i₁ → ‖w - u i₂‖ < r_in i₂ → i₁ = i₂ := fun i₁ i₂ w h1 h2 => by
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj hne)
      (hSub_u i₁ (mem_ball_iff_norm.mpr h1)) (hSub_u i₂ (mem_ball_iff_norm.mpr h2))
  constructor
  · rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hEq
    by_cases h1 : ∃ i₁, ‖(q₁.1 : Euc 2) - u i₁‖ < r_in i₁ <;>
      by_cases h2 : ∃ i₂, ‖(q₂.1 : Euc 2) - u i₂‖ < r_in i₂
    · obtain ⟨i₁, hi₁⟩ := h1; obtain ⟨i₂, hi₂⟩ := h2
      have hWN1 : W_N.extMap (handleToEuc4 q₁) = (W_step i₁).extMap (handleToEuc4 q₁) :=
        hWN_in i₁ _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi₁.trans (hr_lt i₁))
      have hWN2 : W_N.extMap (handleToEuc4 q₂) = (W_step i₂).extMap (handleToEuc4 q₂) :=
        hWN_in i₂ _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi₂.trans (hr_lt i₂))
      rw [hWN1, hWN2] at hEq
      by_cases hi : i₁ = i₂
      · subst hi
        exact hStep_inj i₁ ⟨q₁, ⟨hi₁, fun j _ => hq₁ j⟩, rfl⟩ ⟨q₂, ⟨hi₂, fun j _ => hq₂ j⟩, rfl⟩ hEq
      · exfalso
        exact Set.disjoint_left.mp (hStep_pw hi)
          ⟨handleToEuc4 q₁, ⟨q₁, ⟨hi₁, fun j _ => hq₁ j⟩, rfl⟩, rfl⟩
          ⟨handleToEuc4 q₂, ⟨q₂, ⟨hi₂, fun j _ => hq₂ j⟩, rfl⟩, hEq.symm⟩
    · obtain ⟨i₁, hi₁⟩ := h1; push Not at h2
      have hWN1 : W_N.extMap (handleToEuc4 q₁) = (W_step i₁).extMap (handleToEuc4 q₁) :=
        hWN_in i₁ _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi₁.trans (hr_lt i₁))
      have hWN2 : W_N.extMap (handleToEuc4 q₂) = W₀.extMap (handleToEuc4 q₂) :=
        hWN_out _ (fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2 k)
      rw [hWN1, hWN2] at hEq
      exfalso
      exact Set.disjoint_left.mp (hStep_off_old i₁)
        ⟨handleToEuc4 q₁, ⟨q₁, ⟨hi₁, fun j _ => hq₁ j⟩, rfl⟩, rfl⟩
        ⟨handleToEuc4 q₂, ⟨q₂, h2, rfl⟩, hEq.symm⟩
    · push Not at h1; obtain ⟨i₂, hi₂⟩ := h2
      have hWN1 : W_N.extMap (handleToEuc4 q₁) = W₀.extMap (handleToEuc4 q₁) :=
        hWN_out _ (fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1 k)
      have hWN2 : W_N.extMap (handleToEuc4 q₂) = (W_step i₂).extMap (handleToEuc4 q₂) :=
        hWN_in i₂ _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi₂.trans (hr_lt i₂))
      rw [hWN1, hWN2] at hEq
      exfalso
      exact Set.disjoint_left.mp (hStep_off_old i₂)
        ⟨handleToEuc4 q₂, ⟨q₂, ⟨hi₂, fun j _ => hq₂ j⟩, rfl⟩, rfl⟩
        ⟨handleToEuc4 q₁, ⟨q₁, h1, rfl⟩, hEq⟩
    · push Not at h1 h2
      have hWN1 : W_N.extMap (handleToEuc4 q₁) = W₀.extMap (handleToEuc4 q₁) :=
        hWN_out _ (fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1 k)
      have hWN2 : W_N.extMap (handleToEuc4 q₂) = W₀.extMap (handleToEuc4 q₂) :=
        hWN_out _ (fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2 k)
      rw [hWN1, hWN2] at hEq
      exact hOld_inj ⟨q₁, h1, rfl⟩ ⟨q₂, h2, rfl⟩ hEq
  · ext y; constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      by_cases hin : ∃ i, ‖(q.1 : Euc 2) - u i‖ < r_in i
      · obtain ⟨i, hi⟩ := hin
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, handleToEuc4 q, ⟨q, ⟨hi, fun j _ => hq j⟩, rfl⟩, ?_⟩)
        exact (hWN_in i _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi.trans (hr_lt i))).symm
      · push Not at hin
        refine Or.inl ⟨handleToEuc4 q, ⟨q, hin, rfl⟩, ?_⟩
        exact (hWN_out _ (fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hin k)).symm
    · rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hy)
      · have hqp : ∀ j : Fin g, δ j ≤ ‖(q.1 : Euc 2) - p j‖ := fun j => by
          by_contra hlt; push Not at hlt
          have hmem : (q.1 : Euc 2) ∈ ball (u (owner j)) (r_in (owner j)) :=
            hP_in j (mem_closedBall_iff_norm.mpr hlt.le)
          exact not_lt_of_ge (hq (owner j)) (mem_ball_iff_norm.mp hmem)
        refine ⟨handleToEuc4 q, ⟨q, hqp, rfl⟩, ?_⟩
        exact hWN_out _ (fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq k)
      · rcases Set.mem_iUnion.mp hy with ⟨i, _, ⟨q, ⟨hi, hq⟩, rfl⟩, rfl⟩
        have hqp : ∀ j : Fin g, δ j ≤ ‖(q.1 : Euc 2) - p j‖ := fun j => by
          by_cases hown : owner j = i
          · exact hq j hown
          · by_contra hlt; push Not at hlt
            have hmem : (q.1 : Euc 2) ∈ ball (u (owner j)) (r_in (owner j)) :=
              hP_in j (mem_closedBall_iff_norm.mpr hlt.le)
            exact hown (hBall_uniq (owner j) i q.1 (mem_ball_iff_norm.mp hmem) hi)
        refine ⟨handleToEuc4 q, ⟨q, hqp, rfl⟩, ?_⟩
        exact hWN_in i _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi.trans (hr_lt i))

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Global pairwise disjointness of all `.parallelTorus` Stage-2 bodies across distinct branches
`x ≠ y`, assembled directly from `OldBase`, per-crossing `Finger`, and donor-handle `TorusU`. -/
theorem swMultiGlue02_multiBranch_bodies_pairwise_disjoint {Idx : Type*}
    {N : Idx → ℕ}
    (OldBase : Idx → Set M)
    (Finger : ∀ x : Idx, Fin (N x) → Set M)
    (TorusU : Idx → Set M)
    (hOld_pw : Pairwise fun x y => Disjoint (OldBase x) (OldBase y))
    (hFinger_old : ∀ x i y, x ≠ y → Disjoint (Finger x i) (OldBase y))
    (hFinger_pw : ∀ x i y j, x ≠ y → Disjoint (Finger x i) (Finger y j))
    (hTor_old : ∀ x y, x ≠ y → Disjoint (TorusU x) (OldBase y))
    (hTor_finger : ∀ x y j, x ≠ y → Disjoint (TorusU x) (Finger y j))
    (hTor_pw : Pairwise fun x y => Disjoint (TorusU x) (TorusU y)) :
    Pairwise fun x y : Idx =>
      Disjoint ((OldBase x ∪ ⋃ i, Finger x i) ∪ TorusU x)
               ((OldBase y ∪ ⋃ j, Finger y j) ∪ TorusU y) := by
  intro x y hne
  have h1 : Disjoint (OldBase x) ((OldBase y ∪ ⋃ j, Finger y j) ∪ TorusU y) :=
    Disjoint.union_right
      (Disjoint.union_right (hOld_pw hne)
        (disjoint_iUnion_right.mpr fun j => (hFinger_old y j x hne.symm).symm))
      (hTor_old y x hne.symm).symm
  have h2 : Disjoint (⋃ i, Finger x i) ((OldBase y ∪ ⋃ j, Finger y j) ∪ TorusU y) :=
    disjoint_iUnion_left.mpr fun i =>
      Disjoint.union_right
        (Disjoint.union_right (hFinger_old x i y hne)
          (disjoint_iUnion_right.mpr fun j => hFinger_pw x i y j hne))
        (hTor_finger y x i hne.symm).symm
  have h3 : Disjoint (TorusU x) ((OldBase y ∪ ⋃ j, Finger y j) ∪ TorusU y) :=
    Disjoint.union_right
      (Disjoint.union_right (hTor_old x y hne)
        (disjoint_iUnion_right.mpr fun j => hTor_finger x y j hne))
      (hTor_pw hne)
  exact Disjoint.union_left (Disjoint.union_left h1 h2) h3

end GlobalInjectivityAndMultiBranch

/-! ## Section 3: 1-Call Multi-Crossing 2-Flank `SmoothModelSurfaceStage4D` & `CdxAstraV3BStagePaths` Assembler -/

section StageAssembler

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **1-Call Multi-Crossing 2-Flank `V3B` Stage Assembler (`swMultiGlue02_fin_twoFlank_stage_and_v3bStagePaths`)**:
Composes `N` source-local regular crossing steps (annulus-only `hStep_eq`, 100% self-hit safe!) with
`g ≥ 1` within-ball flank punctures `(p j, δ j, R_p j)` and `N` isolated wall-patch guard balls
`(w i, R_w i)` inside `ball 0 (1/2)`, runs compiled `Sub24_07B.sub24_07B_ofMultiPuncturedBase_outerAnnulus`
(at `R_src = R_out = 1/2`) and compiled `SwRootWire_04.swRootWire_stagePaths_of_sub24_07B`, and returns
a literal `S : SmoothModelSurfaceStage4D b` carrying BOTH `Sub24V3BStageClearAt S (1/2) K_bB` AND
`CdxAstraV3BStagePaths S K_bB` with exact body decomposition! -/
theorem swMultiGlue02_fin_twoFlank_stage_and_v3bStagePaths {K : Set M} {b : FramedDiskBoundary M K}
    (C₀ : SmoothCap4D b)
    {N g : ℕ} (hg : 1 ≤ g)
    (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r i₁)) (closedBall (u i₂) (r i₂)))
    (W_step : Fin N → CInfFramedDisc b)
    (hStep_bij : ∀ i (q : StandardHandle), Bijective
      (fderiv ℝ (chartAt Euc4 ((W_step i).extMap (handleToEuc4 q)) ∘ (W_step i).extMap) (handleToEuc4 q)))
    (hStep_eq : ∀ i (z : Euc4), r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖ →
      ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → (W_step i).extMap z = C₀.disc.extMap z)
    (hStep_open_bdy : ∀ i, Disjoint
      ((W_step i).framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ ball (u i) (r_in i)})
      (Set.range b.map))
    (w : Fin N → Euc 2) (R_w : Fin N → ℝ)
    (hW_in : ∀ i, closedBall (w i) (R_w i) ⊆ ball (u i) (r_in i))
    (owner : Fin g → Fin N)
    (p : Fin g → Euc 2) (δ R_p : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hδ_lt : ∀ j, δ j < R_p j)
    (hP_in : ∀ j, closedBall (p j) (R_p j) ⊆ ball (u (owner j)) (r_in (owner j)))
    (hP_local_disj : ∀ j₁ j₂, j₁ ≠ j₂ → owner j₁ = owner j₂ →
      Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)))
    (hPW_local_disj : ∀ j, Disjoint (closedBall (p j) (R_p j)) (closedBall (w (owner j)) (R_w (owner j))))
    (hOld_inj : InjOn C₀.disc.extMap (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}))
    (hStep_inj : ∀ i, InjOn (W_step i).extMap
      (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
    (hStep_off_old : ∀ i, Disjoint
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (hStep_pw : Pairwise fun i₁ i₂ => Disjoint
      ((W_step i₁).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₁‖ < r_in i₁ ∧
        ∀ j, owner j = i₁ → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      ((W_step i₂).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₂‖ < r_in i₂ ∧
        ∀ j, owner j = i₂ → δ j ≤ ‖(q.1 : Euc 2) - p j‖})))
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (q : attachingRegion),
      (W_step (owner j)).extMap (handleToEuc4 (⟨p j + δ j • (q.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        have hlt : ‖p j‖ + δ j < 1 / 2 :=
          swMultiGlue02_norm_add_lt_of_closedBall_sub (hδ0 j)
            ((closedBall_subset_closedBall (hδ_lt j).le).trans
              ((hP_in j).trans (ball_subset_closedBall.trans
                ((closedBall_subset_closedBall (hr_lt _).le).trans (hBall_half _)))))
        calc ‖p j + δ j • (q.1.1 : Euc 2)‖ ≤ ‖p j‖ + ‖δ j • (q.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖p j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp q.2, mul_one]
          _ ≤ 1 := by linarith⟩, q.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨q.1.1.1, q.2⟩).1.1.1 (seamParam j ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1))
    (htor_off_old : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D)
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (htor_off_otherFinger : ∀ j i, i ≠ owner j → Disjoint (torusMap j '' modelPuncturedTorus4D)
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ l, owner l = i → δ l ≤ ‖(q.1 : Euc 2) - p l‖})))
    (htor_inter_ownFinger : ∀ j,
      ((W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle |
          ‖(q.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
          ∀ l, owner l = owner j → δ l ≤ ‖(q.1 : Euc 2) - p l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      (W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (q : StandardHandle),
      ‖(q.1 : Euc 2) - p j‖ = δ j → (q.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ (W_step (owner j)).extMap (handleToEuc4 q) ∈ W ∧
        W ⊆ (W_step (owner j)).extMap '' (handleToEuc4 '' (handleInterior ∩
              {q' : StandardHandle | ‖(q'.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
                ∀ l, owner l = owner j → δ l < ‖(q'.1 : Euc 2) - p l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            (W_step (owner j)).extMap '' (handleToEuc4 ''
              ({q' : StandardHandle | ‖(q'.1 : Euc 2) - p j‖ = δ j} ∩ {q' : StandardHandle | (q'.2 : Euc 2) ∈ OpenD2})))
    {K_bB : Set M}
    (hTor_clear : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K_bB)
    (hW₀_bB : ∀ (z : Euc 2) (v : ClosedD2), ‖z‖ < 1 → C₀.disc.extMap (euc2ProdToEuc4 (z, v.1)) ∉ K_bB)
    (hStep_bB_out : ∀ i (z : Euc 2) (v : ClosedD2), ‖z‖ < 1 → z ∉ ball (w i) (R_w i) →
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) ∉ K_bB)
    (hStep_fiber : ∀ i (z : Euc 2), z ∈ ball (w i) (R_w i) → ∀ v : ClosedD2,
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) ∈ K_bB ↔
      (W_step i).extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB)
    (hLocalExit : ∀ i, ∀ z ∈ ball (w i) (R_w i), (W_step i).extMap (euc2ProdToEuc4 (z, 0)) ∉ K_bB →
      ∃ y ∈ sphere (w i) (R_w i),
        JoinedIn (closedBall (w i) (R_w i) \
          {z' ∈ ball (w i) (R_w i) | (W_step i).extMap (euc2ProdToEuc4 (z', 0)) ∈ K_bB}) z y) :
    ∃ (C_N : SmoothCap4D b) (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
      (∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → C_N.disc.framing q = C₀.disc.framing q) ∧
      Sub24V3BStageClearAt S (1 / 2) K_bB ∧
      CdxAstraV3BStagePaths S K_bB ∧
      S.toThickened.thickening =
        (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}) ∪
          ⋃ i : Fin N, (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
            ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖})) ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin g) (q : attachingRegion),
        (S.toThickened.basisA (j.cast hG.symm)).map q = torusMap j (torusBasisAMap q)) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        (S.toThickened.basisB (j.cast hG.symm)).map q = torusMap j (torusBasisBMap q)) := by
  obtain ⟨W_N, hWN_bij, hWN_in, hWN_out, _, hWN_half⟩ :=
    swMultiGlue_fin_crossing_induction C₀.disc C₀.bij_fderiv u r_in r hr_lt hBall_half hU_disj
      W_step hStep_bij hStep_eq
  have hWN_open_bdy : Disjoint (W_N.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hb
    by_cases hin : ∃ i, ‖(q.1 : Euc 2) - u i‖ < r_in i
    · obtain ⟨i, hi⟩ := hin
      have hEq : W_N.framing q = (W_step i).framing q := by
        rw [← W_N.extMap_eq q, ← (W_step i).extMap_eq q]
        exact hWN_in i _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi.trans (hr_lt i))
      rw [hEq] at hb
      exact Set.disjoint_left.mp (hStep_open_bdy i) ⟨q, mem_ball_iff_norm.mpr hi, rfl⟩ hb
    · push Not at hin
      have hEq : W_N.framing q = C₀.disc.framing q := by
        rw [← W_N.extMap_eq q, ← C₀.disc.extMap_eq q]
        exact hWN_out _ (fun i => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hin i)
      rw [hEq] at hb
      exact Set.disjoint_left.mp C₀.open_disj_bdy ⟨q, hq, rfl⟩ hb
  let C_N : SmoothCap4D b :=
    { disc := W_N, bij_fderiv := hWN_bij, open_disj_bdy := hWN_open_bdy }
  obtain ⟨hp_half, hp_sep, hP_one, hP_disj, hW_one, hW_disj, hPW_disj⟩ :=
    swMultiGlue02_lift_local_guards_to_global u r_in r hr_lt hBall_half hU_disj
      w R_w hW_in owner p δ R_p hδ0 hδ_lt hP_in hP_local_disj hPW_local_disj
  have hP_in_δ (j : Fin g) : closedBall (p j) (δ j) ⊆ ball (u (owner j)) (r_in (owner j)) :=
    (closedBall_subset_closedBall (hδ_lt j).le).trans (hP_in j)
  obtain ⟨hWN_inj, hWN_img⟩ :=
    swMultiGlue02_punctured_base_global_inj C₀.disc W_N u r_in r hr_lt hU_disj W_step
      hWN_in hWN_out owner p δ hP_in_δ hOld_inj hStep_inj hStep_off_old hStep_pw
  have hSeam_in_r (j : Fin g) (z : Euc 2) (hz : ‖z - p j‖ = δ j) : ‖z - u (owner j)‖ < r (owner j) :=
    (mem_ball_iff_norm.mp (hP_in_δ j (mem_closedBall_iff_norm.mpr hz.le))).trans (hr_lt _)
  have hWN_seam_eq (j : Fin g) :
      W_N.extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j}) =
      (W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j}) := by
    ext y; constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, ?_⟩
      exact (hWN_in (owner j) _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hSeam_in_r j q.1 hq)).symm
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, ?_⟩
      exact hWN_in (owner j) _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hSeam_in_r j q.1 hq)
  have hWN_seam_glue (j : Fin g) (q : attachingRegion) :
      W_N.extMap (handleToEuc4 (⟨p j + δ j • (q.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖p j + δ j • (q.1.1 : Euc 2)‖ ≤ ‖p j‖ + ‖δ j • (q.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖p j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp q.2, mul_one]
          _ ≤ 1 := by linarith [hp_half j]⟩, q.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨q.1.1.1, q.2⟩).1.1.1 (seamParam j ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1) := by
    have hdist : ‖(p j + δ j • (q.1.1 : Euc 2)) - p j‖ = δ j := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le,
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    rw [hWN_in (owner j) _ (by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hSeam_in_r j _ hdist)]
    exact hseam_glue j q
  have hWN_inter_tor (j : Fin g) :
      (W_N.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(q.1 : Euc 2) - p l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      W_N.extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j}) := by
    rw [hWN_img, hWN_seam_eq j, Set.union_inter_distrib_right,
      (htor_off_old j).symm.inter_eq, Set.empty_union, Set.iUnion_inter]
    ext y; constructor
    · rintro hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      by_cases hown : i = owner j
      · subst hown; rwa [htor_inter_ownFinger j] at hi
      · exfalso; exact Set.disjoint_left.mp (htor_off_otherFinger j i hown) hi.2 hi.1
    · intro hy
      rw [← htor_inter_ownFinger j] at hy
      exact Set.mem_iUnion.mpr ⟨owner j, hy⟩
  have hWN_seam_open (j : Fin g) (q : StandardHandle) (hq : ‖(q.1 : Euc 2) - p j‖ = δ j)
      (hq2 : (q.2 : Euc 2) ∈ OpenD2) :
      ∃ W : Set M, IsOpen W ∧ W_N.extMap (handleToEuc4 q) ∈ W ∧
        W ⊆ W_N.extMap '' (handleToEuc4 '' (handleInterior ∩ {q' : StandardHandle | ∀ l : Fin g, δ l < ‖(q'.1 : Euc 2) - p l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            W_N.extMap '' (handleToEuc4 '' ({q' : StandardHandle | ‖(q'.1 : Euc 2) - p j‖ = δ j} ∩ {q' : StandardHandle | (q'.2 : Euc 2) ∈ OpenD2})) := by
    obtain ⟨W, hW_open, hWq, hW_sub⟩ := hseam_open j q hq hq2
    refine ⟨W, hW_open, ?_, hW_sub.trans (union_subset_union (union_subset_union_left _ ?_) ?_)⟩
    · rwa [hWN_in (owner j) _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hSeam_in_r j q.1 hq)]
    · rintro _ ⟨_, ⟨q', ⟨hq'int, hq'in, hq'own⟩, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 q', ⟨q', ⟨hq'int, fun l => ?_⟩, rfl⟩, ?_⟩
      · by_cases hown : owner l = owner j
        · exact hq'own l hown
        · by_contra hle; push Not at hle
          have hmem : (q'.1 : Euc 2) ∈ closedBall (u (owner l)) (r (owner l)) :=
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_lt _).le))
              (hP_in_δ l (mem_closedBall_iff_norm.mpr hle))
          have hmem2 : (q'.1 : Euc 2) ∈ closedBall (u (owner j)) (r (owner j)) :=
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_lt _).le))
              (mem_ball_iff_norm.mpr hq'in)
          exact Set.disjoint_left.mp (hU_disj hown) hmem hmem2
      · exact hWN_in (owner j) _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq'in.trans (hr_lt _))
    · rintro _ ⟨_, ⟨q', ⟨hq's, hq'2⟩, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 q', ⟨q', ⟨hq's, hq'2⟩, rfl⟩, ?_⟩
      exact hWN_in (owner j) _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hSeam_in_r j q'.1 hq's)
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C_N.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {q : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(q.1 : Euc 2) - p j‖} ⊆ U_bij := by
    rintro _ ⟨q, _, rfl⟩; exact hUbij_sub ⟨q, trivial, rfl⟩
  have hWN_K : Disjoint (W_N.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(q.1 : Euc 2) - p j‖})) K := by
    refine W_N.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩; exact ⟨q, (W_N.extMap_eq q).symm⟩
  have hWN_b : ∀ q : attachingRegion, W_N.extMap (handleToEuc4 q.1) = b.map q := fun q =>
    (W_N.extMap_eq q.1).trans (W_N.agrees_boundary q)
  let S_sub := sub24_07B_ofMultiPuncturedBase_outerAnnulus hg (R_src := 1 / 2) (R_out := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    p δ hδ0 hp_half hp_sep
    W_N.extMap U_bij hUbij_open W_N.contMDiff_extMap.contMDiffOn hUbij hDom hWN_inj hWN_K hWN_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hWN_seam_glue hWN_inter_tor hWN_seam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG, ψ, hψ_fix, hψ_outer, hψ_map, hBase_eq, hTor_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ := S_sub.property
  have hBox_sub_u (i : Fin N) : ball (w i) (R_w i) ⊆ ball (u i) (r_in i) :=
    ball_subset_closedBall.trans (hW_in i)
  obtain ⟨_, hOut_pre, hConf_pre, hFib_pre, _⟩ :=
    swMultiGlue_fin_crossing_invariants C₀.disc W_N hWN_bij u r_in r hr_lt hBall_half W_step
      hWN_in hWN_out (Set.disjoint_empty _) (fun _ => Set.disjoint_empty _)
      (fun i => ball (w i) (R_w i)) hBox_sub_u hW₀_bB hStep_bB_out hStep_fiber
  have hConf_w : ∀ z : Euc 2, ‖z‖ < 1 → W_N.extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB →
      ∃ i, z ∈ ball (w i) (R_w i) := fun z hz hhit =>
    hConf_pre z ⟨0, mem_closedBall_self zero_le_one⟩ hz hhit
  have hExit_WN : ∀ i, ∀ z ∈ ball (w i) (R_w i), W_N.extMap (euc2ProdToEuc4 (z, 0)) ∉ K_bB →
      ∃ y ∈ sphere (w i) (R_w i),
        JoinedIn (closedBall (w i) (R_w i) \ {z' ∈ ball (w i) (R_w i) | W_N.extMap (euc2ProdToEuc4 (z', 0)) ∈ K_bB}) z y := by
    intro i z hz hzb
    have hEq_set : {z' ∈ ball (w i) (R_w i) | W_N.extMap (euc2ProdToEuc4 (z', 0)) ∈ K_bB} =
        {z' ∈ ball (w i) (R_w i) | (W_step i).extMap (euc2ProdToEuc4 (z', 0)) ∈ K_bB} := by
      ext z'; constructor
      · rintro ⟨hz', hm⟩
        have hlt : ‖z' - u i‖ < r i := (mem_ball_iff_norm.mp (hBox_sub_u i hz')).trans (hr_lt i)
        rw [hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)] at hm
        exact ⟨hz', hm⟩
      · rintro ⟨hz', hm⟩
        have hlt : ‖z' - u i‖ < r i := (mem_ball_iff_norm.mp (hBox_sub_u i hz')).trans (hr_lt i)
        refine ⟨hz', ?_⟩
        rwa [hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)]
    rw [hEq_set]
    apply hLocalExit i z hz
    have hlt : ‖z - u i‖ < r i := (mem_ball_iff_norm.mp (hBox_sub_u i hz)).trans (hr_lt i)
    rwa [← hWN_in i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)]
  have hV3B_half : Sub24V3BStageClearAt S (1 / 2) K_bB :=
    sub24_07B_v3bStageClear_of_outerAnnulus hg (by norm_num) (by norm_num) p δ hδ0 W_N.extMap torusMap
      S hG ψ hψ_fix hψ_outer hψ_map hBase_eq hTor_eq hTor_clear hOut_pre
      (fun z hz _ v => hFib_pre z hz v)
      (fun z₀ z₁ hz₀ hz₁ hzp₀ hzp₁ hzb₀ hzb₁ =>
        swMultiGlue_fin_crossing_hPath_clear_of_localExit W_N p δ R_p hδ_lt hP_one hP_disj
          w R_w hW_one hW_disj hPW_disj hConf_w hExit_WN hz₀ hz₁ hzp₀ hzp₁ hzb₀ hzb₁)
  refine ⟨C_N, S, hG, hWN_half, hV3B_half,
    swRootWire_stagePaths_of_sub24_07B (by norm_num) hV3B_half,
    hThick_eq.trans (by rw [hWN_img]), hBasisA_eq, hBasisB_eq⟩

/-- **Real Corner-Chart Convex Signed-Wall Specialization (`swMultiGlue02_fin_twoFlank_stage_of_convexRealWall`)**:
Automatically discharges BOTH `hStep_fiber` (via compiled `SwCaseAAlt_05.swCaseAAlt_realChart_signedWall_hFiber_iff`)
AND `hLocalExit` (via compiled `SwMultiGlue_01B.swMultiGlue_convex_ray_exit`) from pointwise real corner-chart
signed-wall formulas with convex projected hit sets on each wall-patch ball `ball (w i) (R_w i)`! -/
theorem swMultiGlue02_fin_twoFlank_stage_of_convexRealWall
    [SecondCountableTopology M]
    {r_rad : M → HalfLine} {K_in : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r_rad (p1aPieceInputRadius η) K_in ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K : Set M} {b : FramedDiskBoundary M K}
    (C₀ : SmoothCap4D b)
    {N g : ℕ} (hg : 1 ≤ g)
    (u : Fin N → Euc 2) (r_in r : Fin N → ℝ)
    (hr_lt : ∀ i, r_in i < r i)
    (hBall_half : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) (1 / 2))
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r i₁)) (closedBall (u i₂) (r i₂)))
    (W_step : Fin N → CInfFramedDisc b)
    (hStep_bij : ∀ i (q : StandardHandle), Bijective
      (fderiv ℝ (chartAt Euc4 ((W_step i).extMap (handleToEuc4 q)) ∘ (W_step i).extMap) (handleToEuc4 q)))
    (hStep_eq : ∀ i (z : Euc4), r_in i ≤ ‖(euc4ToEuc2Prod z).1 - u i‖ →
      ‖(euc4ToEuc2Prod z).1 - u i‖ < r i → (W_step i).extMap z = C₀.disc.extMap z)
    (hStep_open_bdy : ∀ i, Disjoint
      ((W_step i).framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ ball (u i) (r_in i)})
      (Set.range b.map))
    (w : Fin N → Euc 2) (R_w : Fin N → ℝ)
    (hW_in : ∀ i, closedBall (w i) (R_w i) ⊆ ball (u i) (r_in i))
    (owner : Fin g → Fin N)
    (p : Fin g → Euc 2) (δ R_p : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hδ_lt : ∀ j, δ j < R_p j)
    (hP_in : ∀ j, closedBall (p j) (R_p j) ⊆ ball (u (owner j)) (r_in (owner j)))
    (hP_local_disj : ∀ j₁ j₂, j₁ ≠ j₂ → owner j₁ = owner j₂ →
      Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)))
    (hPW_local_disj : ∀ j, Disjoint (closedBall (p j) (R_p j)) (closedBall (w (owner j)) (R_w (owner j))))
    (hOld_inj : InjOn C₀.disc.extMap (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}))
    (hStep_inj : ∀ i, InjOn (W_step i).extMap
      (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
    (hStep_off_old : ∀ i, Disjoint
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (hStep_pw : Pairwise fun i₁ i₂ => Disjoint
      ((W_step i₁).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₁‖ < r_in i₁ ∧
        ∀ j, owner j = i₁ → δ j ≤ ‖(q.1 : Euc 2) - p j‖}))
      ((W_step i₂).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i₂‖ < r_in i₂ ∧
        ∀ j, owner j = i₂ → δ j ≤ ‖(q.1 : Euc 2) - p j‖})))
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (q : attachingRegion),
      (W_step (owner j)).extMap (handleToEuc4 (⟨p j + δ j • (q.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        have hlt : ‖p j‖ + δ j < 1 / 2 :=
          swMultiGlue02_norm_add_lt_of_closedBall_sub (hδ0 j)
            ((closedBall_subset_closedBall (hδ_lt j).le).trans
              ((hP_in j).trans (ball_subset_closedBall.trans
                ((closedBall_subset_closedBall (hr_lt _).le).trans (hBall_half _)))))
        calc ‖p j + δ j • (q.1.1 : Euc 2)‖ ≤ ‖p j‖ + ‖δ j • (q.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖p j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp q.2, mul_one]
          _ ≤ 1 := by linarith⟩, q.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨q.1.1.1, q.2⟩).1.1.1 (seamParam j ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1))
    (htor_off_old : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D)
      (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ k, r_in k ≤ ‖(q.1 : Euc 2) - u k‖})))
    (htor_off_otherFinger : ∀ j i, i ≠ owner j → Disjoint (torusMap j '' modelPuncturedTorus4D)
      ((W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - u i‖ < r_in i ∧
        ∀ l, owner l = i → δ l ≤ ‖(q.1 : Euc 2) - p l‖})))
    (htor_inter_ownFinger : ∀ j,
      ((W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle |
          ‖(q.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
          ∀ l, owner l = owner j → δ l ≤ ‖(q.1 : Euc 2) - p l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      (W_step (owner j)).extMap '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - p j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (q : StandardHandle),
      ‖(q.1 : Euc 2) - p j‖ = δ j → (q.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ (W_step (owner j)).extMap (handleToEuc4 q) ∈ W ∧
        W ⊆ (W_step (owner j)).extMap '' (handleToEuc4 '' (handleInterior ∩
              {q' : StandardHandle | ‖(q'.1 : Euc 2) - u (owner j)‖ < r_in (owner j) ∧
                ∀ l, owner l = owner j → δ l < ‖(q'.1 : Euc 2) - p l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            (W_step (owner j)).extMap '' (handleToEuc4 ''
              ({q' : StandardHandle | ‖(q'.1 : Euc 2) - p j‖ = δ j} ∩ {q' : StandardHandle | (q'.2 : Euc 2) ∈ OpenD2})))
    (hTor_clear : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (hW₀_bB : ∀ (z : Euc 2) (v : ClosedD2), ‖z‖ < 1 → C₀.disc.extMap (euc2ProdToEuc4 (z, v.1)) ∉ v6StepDKbB Qv)
    (hStep_bB_out : ∀ i (z : Euc 2) (v : ClosedD2), ‖z‖ < 1 → z ∉ ball (w i) (R_w i) →
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) ∉ v6StepDKbB Qv)
    (l_of : Fin N → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin N → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin N → Euc 2 → ℝ)
    (hru_pos : ∀ i z, z ∈ ball (w i) (R_w i) → 0 < ru_of i z)
    (hru_le : ∀ i z, z ∈ ball (w i) (R_w i) → ru_of i z ≤ 3 / 2)
    (hw_le : ∀ i z, z ∈ ball (w i) (R_w i) → |w_of i z| ≤ 2)
    (hPatch_realChart : ∀ i z, z ∈ ball (w i) (R_w i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i z, w_of i z, n.1 0, n.1 1]))
    (hConvex : ∀ i, Convex ℝ
      {z ∈ ball (w i) (R_w i) | ru_of i z = 1 ∧ w_of i z ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}) :
    ∃ (C_N : SmoothCap4D b) (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
      (∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → C_N.disc.framing q = C₀.disc.framing q) ∧
      Sub24V3BStageClearAt S (1 / 2) (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths S (v6StepDKbB Qv) ∧
      S.toThickened.thickening =
        (C₀.disc.extMap '' (handleToEuc4 '' {q : StandardHandle | ∀ i, r_in i ≤ ‖(q.1 : Euc 2) - u i‖}) ∪
          ⋃ i : Fin N, (W_step i).extMap '' (handleToEuc4 '' {q : StandardHandle |
            ‖(q.1 : Euc 2) - u i‖ < r_in i ∧ ∀ j, owner j = i → δ j ≤ ‖(q.1 : Euc 2) - p j‖})) ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin g) (q : attachingRegion),
        (S.toThickened.basisA (j.cast hG.symm)).map q = torusMap j (torusBasisAMap q)) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        (S.toThickened.basisB (j.cast hG.symm)).map q = torusMap j (torusBasisBMap q)) := by
  let v₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hFib : ∀ i (z : Euc 2), z ∈ ball (w i) (R_w i) → ∀ v : ClosedD2,
      (W_step i).extMap (euc2ProdToEuc4 (z, v.1)) ∈ v6StepDKbB Qv ↔
      (W_step i).extMap (euc2ProdToEuc4 (z, 0)) ∈ v6StepDKbB Qv := fun i z hz v => by
    obtain ⟨nv, hnv⟩ := hPatch_realChart i z hz v
    obtain ⟨n0, hn0⟩ := hPatch_realChart i z hz v₀
    rw [hnv, show (0 : Euc 2) = v₀.1 from rfl, hn0,
      swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
        (hθ_of i) (he_of i) (hru_pos i z hz) (hru_le i z hz) (hw_le i z hz) nv,
      swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
        (hθ_of i) (he_of i) (hru_pos i z hz) (hru_le i z hz) (hw_le i z hz) n0]
  have hExit : ∀ i, ∀ z ∈ ball (w i) (R_w i), (W_step i).extMap (euc2ProdToEuc4 (z, 0)) ∉ v6StepDKbB Qv →
      ∃ y ∈ sphere (w i) (R_w i),
        JoinedIn (closedBall (w i) (R_w i) \
          {z' ∈ ball (w i) (R_w i) | (W_step i).extMap (euc2ProdToEuc4 (z', 0)) ∈ v6StepDKbB Qv}) z y := by
    intro i z hz hzb
    have hSetEq : {z' ∈ ball (w i) (R_w i) | (W_step i).extMap (euc2ProdToEuc4 (z', 0)) ∈ v6StepDKbB Qv} =
        {z' ∈ ball (w i) (R_w i) | ru_of i z' = 1 ∧ w_of i z' ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1} := by
      ext z'; constructor
      · rintro ⟨hz', hm⟩
        refine ⟨hz', ?_⟩
        obtain ⟨n0, hn0⟩ := hPatch_realChart i z' hz' v₀
        rw [show (0 : Euc 2) = v₀.1 from rfl, hn0] at hm
        exact (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i) (he_of i) (hru_pos i z' hz') (hru_le i z' hz') (hw_le i z' hz') n0).mp hm
      · rintro ⟨hz', hm⟩
        refine ⟨hz', ?_⟩
        obtain ⟨n0, hn0⟩ := hPatch_realChart i z' hz' v₀
        rw [show (0 : Euc 2) = v₀.1 from rfl, hn0]
        exact (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i) (he_of i) (hru_pos i z' hz') (hru_le i z' hz') (hw_le i z' hz') n0).mpr hm
    exact swMultiGlue_convex_ray_exit (w i) (hSetEq ▸ hConvex i) hz (fun h => hzb h.2)
  exact swMultiGlue02_fin_twoFlank_stage_and_v3bStagePaths C₀ hg u r_in r hr_lt hBall_half hU_disj
    W_step hStep_bij hStep_eq hStep_open_bdy w R_w hW_in owner p δ R_p hδ0 hδ_lt hP_in
    hP_local_disj hPW_local_disj hOld_inj hStep_inj hStep_off_old hStep_pw
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue htor_off_old htor_off_otherFinger htor_inter_ownFinger hseam_open
    hTor_clear hW₀_bB hStep_bB_out hFib hExit

end StageAssembler

#print axioms swMultiGlue02_canonical_twoFlank_sublayout
#print axioms swMultiGlue02_lift_local_guards_to_global
#print axioms swMultiGlue02_punctured_base_global_inj
#print axioms swMultiGlue02_multiBranch_bodies_pairwise_disjoint
#print axioms swMultiGlue02_fin_twoFlank_stage_and_v3bStagePaths
#print axioms swMultiGlue02_fin_twoFlank_stage_of_convexRealWall

end Poincare4DModern.Core
