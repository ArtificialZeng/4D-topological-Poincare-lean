/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_CrossAB_BaseDisjInOut4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_03_CanonicalQvParamsAndPoleData4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_OutEnv`: Static Zero-Circularity Pole/Box Envelope (`Z_out_env`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D`)

Compact (`≤ 25 KB`), zero-extra-hypothesis static envelope engine breaking the `InstB ↔ InstC`
quantifier circularity (`#517`) and incorporating `#521` Catches #2 (`ε_post`) & #3 (`r_exp`):

1. **`swFinalOutEnv_retCyl`** & **`swFinalOutEnv_retCyl_at_rho_clear_all`**:
   For any strict retained-base disk `closedBall x₀.1 r_u` (`‖x₀.1‖ + r_u ≤ S1.B.a l`,
   `∀ j, (S1.δ l).1 j + r_u < ‖x₀.1 - (S1.C l).u j‖`), proves that the compact cylinder
   `K_ret l x₀ r_u (S1.ρ l).1` lies in `S1.B.swarmRetainedBase S1.ρ l`, sits inside every owning
   branch room `swFinalRoom01_N_br Sel R (owner i)` (`partnerBase i.2 = l`), and clears ALL
   Stage-1 tori, ALL `G.C y` cores, ALL `extra05E_sub25_parBdry y`, ALL `swFinalTopAll`, and ALL
   foreign `(S1.T m)`.
2. **`swFinalOutEnv_compact_radial_thicken`** & **`swFinalOutEnv_exists_rimCollar_rExp`**:
   Pure radial-projection compactness lemmas yielding post-`S1` `ε_post l ∈ (0, 1/2)` (without
   shrinking `S1.ρ l` below `r_zone1 i`!) and delayed donor rim-collar radius `r_exp i ∈ (r_lo, 1/4)`.
3. **`swFinalOutEnv_staticEnvelope_exists`**:
   Unconditionally on `(hFull, hGood)` constructs purely static `(x₀, r_u, ε_post, d_thin, r_exp)`
   and the compact locally-finite per-slot static envelope `K_out_env i` with closed union
   **`Z_out_env := ⋃ i, K_out_env i`** clearing ALL `G.C y` cores, ALL Stage-1 tori, and ALL
   `extra05E_sub25_parBdry y`, containing `swFinalThinDonor R i`, sitting in `swFinalRoom01_N_br`,
   and automatically containing EVERY future `SwFinal_InstCross` collar shell (`R_hi ≤ 1 + ε_post`)
   and EVERY future `SwP1MidJ_02D` / `#521` delayed-`r_exp` outgoing tube `A_out i` regardless of
   `(b_pole, flipW, b_u, R_0, R_hi, ρ_w)`!
4. **`swFinalOutEnv_disj_base_closes_32_38_and_collar`**:
   1-line closer turning `InstA(Z_out_env)`'s `Disjoint (BasePunc C x) Z_out_env` directly into
   `#32 hOut_disj_allBase`, `#38 hD_disj_allBase`, and `SwFinal_InstCross`'s `hCyl_base`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

section CompactProjectionHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Compact Whitney cylinder `W.extMap '' {z | ‖fst z - x₀.1‖ ≤ r_u ∧ ‖snd z‖ ≤ ρ_v}`. -/
def swFinalOutEnv_retCyl
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (l : Qv.Q.S.κ) (x₀ : ClosedD2) (r_u ρ_v : ℝ) : Set M :=
  (Qv.Q.S.whitney l).extMap ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - x₀.1‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_v}

private lemma swOutEnv_norm_sub_z0 (u₀ : Euc 2) (z : Euc4) :
    ‖z - euc2ProdToEuc4 (u₀, 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have hsub : z - euc2ProdToEuc4 (u₀, 0) =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
    calc z - euc2ProdToEuc4 (u₀, 0)
        = euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM (u₀, 0) := by
            rw [show euc2ProdToEuc4CLM (euc4ToEuc2Prod z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]; rfl
      _ = euc2ProdToEuc4CLM (euc4ToEuc2Prod z - (u₀, 0)) := (map_sub _ _ _).symm
      _ = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
            simp only [Prod.sub_def, sub_zero]; rfl
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)‖ ^ 2 =
      ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)),
    norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), norm_nonneg (euc4ToEuc2Prod z).2]

private lemma swOutEnv_isCompact_eucBox (u₀ : Euc 2) (r_u ρ_v : ℝ) :
    IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_v} := by
  have hcl : IsClosed {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_v} :=
    (isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  have hsub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_v} ⊆
      Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) (r_u + ρ_v) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [swOutEnv_norm_sub_z0 u₀ z, hz.1, hz.2]
  exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub

lemma swFinalOutEnv_retCyl_isCompact
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (l : Qv.Q.S.κ) (x₀ : ClosedD2) (r_u ρ_v : ℝ) :
    IsCompact (swFinalOutEnv_retCyl Qv l x₀ r_u ρ_v) :=
  (swOutEnv_isCompact_eucBox x₀.1 r_u ρ_v).image (Qv.Q.S.whitney l).contMDiff_extMap.continuous

private lemma swOutEnv_norm_euc4_sub_snd (u v₁ v₂ : Euc 2) :
    ‖euc2ProdToEuc4 (u, v₁) - euc2ProdToEuc4 (u, v₂)‖ = ‖v₁ - v₂‖ := by
  have hsub : euc2ProdToEuc4 (u, v₁) - euc2ProdToEuc4 (u, v₂) = euc2ProdToEuc4 (0, v₁ - v₂) := by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (0, v₁ - v₂)‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, v₁ - v₂)), norm_nonneg (v₁ - v₂)]

private lemma swOutEnv_norm_euc4_sub_fst (u₁ u₂ v : Euc 2) :
    ‖euc2ProdToEuc4 (u₁, v) - euc2ProdToEuc4 (u₂, v)‖ = ‖u₁ - u₂‖ := by
  have hsub : euc2ProdToEuc4 (u₁, v) - euc2ProdToEuc4 (u₂, v) = euc2ProdToEuc4 (u₁ - u₂, 0) := by
    ext k; fin_cases k <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u₁ - u₂, 0)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u₁ - u₂, 0)), norm_nonneg (u₁ - u₂)]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Pure compactness radial-thickening lemma (`#521` Catch #2):
if `U` is open and contains `f '' {‖fst z - u₀‖ ≤ r_u ∧ ‖snd z‖ ≤ ρ₀}` (`ρ₀ > 0`), there exists
`ε ∈ (0, 1/2)` such that `f '' {‖fst z - u₀‖ ≤ r_u ∧ ‖snd z‖ ≤ (1 + ε) * ρ₀} ⊆ U`! -/
theorem swFinalOutEnv_compact_radial_thicken
    {f : Euc4 → M} (hf : Continuous f) (u₀ : Euc 2) {r_u ρ₀ : ℝ} (hρ0 : 0 < ρ₀)
    {U : Set M} (hU : IsOpen U)
    (hK : f '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ₀} ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      f '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (1 + ε) * ρ₀} ⊆ U := by
  classical
  let K₀ : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ₀}
  have hK₀_cpt : IsCompact K₀ := swOutEnv_isCompact_eucBox u₀ r_u ρ₀
  have hV_open : IsOpen (f ⁻¹' U) := hU.preimage hf
  have hK₀_sub : K₀ ⊆ f ⁻¹' U := image_subset_iff.mp hK
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK₀_cpt.exists_thickening_subset_open hV_open hK₀_sub
  let ε : ℝ := min (1 / 4) (δ / (2 * ρ₀))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ0 (by positivity))
  have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε, hε0, hε_lt, ?_⟩
  rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
  by_cases hv0 : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ₀
  · exact hK₀_sub ⟨hu, hv0⟩
  · push Not at hv0
    have hv_pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := hρ0.trans hv0
    let s : ℝ := ρ₀ / ‖(euc4ToEuc2Prod z).2‖
    let z' : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2)
    have hz'_K : z' ∈ K₀ := by
      refine ⟨by simpa [z', euc4ToEuc2Prod_euc2ProdToEuc4] using hu, ?_⟩
      rw [show (euc4ToEuc2Prod z').2 = s • (euc4ToEuc2Prod z).2 from by simp [z', euc4ToEuc2Prod_euc2ProdToEuc4],
        norm_smul, Real.norm_of_nonneg (div_pos hρ0 hv_pos).le, div_mul_cancel₀ _ hv_pos.ne']
    have hdist : dist z z' < δ := by
      rw [dist_eq_norm]
      have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
        (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq, swOutEnv_norm_euc4_sub_snd]
      have hsub_v : (euc4ToEuc2Prod z).2 - s • (euc4ToEuc2Prod z).2 = (1 - s) • (euc4ToEuc2Prod z).2 := by
        rw [sub_smul, one_smul]
      have hs_le1 : s ≤ 1 := (div_le_one hv_pos).mpr hv0.le
      rw [hsub_v, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_le1), sub_mul, one_mul,
        div_mul_cancel₀ _ hv_pos.ne']
      have hε_le : ε ≤ δ / (2 * ρ₀) := min_le_right _ _
      have hmul : ε * ρ₀ ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le hρ0.le
        rwa [show δ / (2 * ρ₀) * ρ₀ = δ / 2 by field_simp [hρ0.ne']] at this
      linarith
    exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨z', hz'_K, hdist⟩)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Pure compactness delayed rim-collar lemma (`#521` Catch #3):
if `U` is open and contains `f '' {‖fst w‖ = 1/4 ∧ ‖snd w‖ ≤ 1}` (continuous on `{‖fst‖ ≤ 1/4, ‖snd‖ ≤ 1}`),
then for any `r_lo < 1/4`, there exists `r_exp ∈ (r_lo, 1/4)` such that
`f '' {r_exp ≤ ‖fst w‖ ≤ 1/4 ∧ ‖snd w‖ ≤ 1} ⊆ U`! -/
theorem swFinalOutEnv_exists_rimCollar_rExp
    {f : Euc4 → M}
    (hf : ContinuousOn f {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})
    {r_lo : ℝ} (hrlo : r_lo < 1 / 4)
    {U : Set M} (hU : IsOpen U)
    (hBdry : f '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ U) :
    ∃ r_exp : ℝ, r_lo < r_exp ∧ r_exp < 1 / 4 ∧
      f '' {w : Euc4 | r_exp ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ U := by
  classical
  let B : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}
  let BdryK : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}
  have hB_cpt : IsCompact B := by
    simpa [B] using swOutEnv_isCompact_eucBox 0 (1 / 4) 1
  have hBdryK_cl : IsClosed BdryK :=
    (isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  have hBdryK_cpt : IsCompact BdryK := hB_cpt.of_isClosed_subset hBdryK_cl fun _ hw => ⟨hw.1.le, hw.2⟩
  have hBad_cl : IsClosed (B ∩ f ⁻¹' Uᶜ) :=
    hf.preimage_isClosed_of_isClosed hB_cpt.isClosed hU.isClosed_compl
  have hV_open : IsOpen (B ∩ f ⁻¹' Uᶜ)ᶜ := hBad_cl.isOpen_compl
  have hBdryK_sub : BdryK ⊆ (B ∩ f ⁻¹' Uᶜ)ᶜ := fun w hw hbad =>
    hbad.2 (hBdry ⟨w, hw, rfl⟩)
  obtain ⟨δ, hδ0, hδ_sub⟩ := hBdryK_cpt.exists_thickening_subset_open hV_open hBdryK_sub
  let r_exp : ℝ := max ((r_lo + 1 / 4) / 2) (max (1 / 8) (1 / 4 - δ / 2))
  have hr_gt : r_lo < r_exp := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt : r_exp < 1 / 4 := max_lt (by linarith) (max_lt (by norm_num) (by linarith))
  have hr_pos : 0 < r_exp := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨r_exp, hr_gt, hr_lt, ?_⟩
  rintro _ ⟨w, ⟨hw_lo, hw_hi, hw_v⟩, rfl⟩
  by_contra hnotU
  have hq_pos : 0 < ‖(euc4ToEuc2Prod w).1‖ := hr_pos.trans_le hw_lo
  let s : ℝ := (1 / 4 : ℝ) / ‖(euc4ToEuc2Prod w).1‖
  let w' : Euc4 := euc2ProdToEuc4 (s • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  have hw'_BdryK : w' ∈ BdryK := by
    refine ⟨?_, by simpa [w', euc4ToEuc2Prod_euc2ProdToEuc4] using hw_v⟩
    rw [show (euc4ToEuc2Prod w').1 = s • (euc4ToEuc2Prod w).1 from by simp [w', euc4ToEuc2Prod_euc2ProdToEuc4],
      norm_smul, Real.norm_of_nonneg (div_pos (by norm_num) hq_pos).le, div_mul_cancel₀ _ hq_pos.ne']
  have hdist : dist w w' < δ := by
    rw [dist_eq_norm]
    have hw_eq : w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
    rw [hw_eq, swOutEnv_norm_euc4_sub_fst]
    have hsub_q : (euc4ToEuc2Prod w).1 - s • (euc4ToEuc2Prod w).1 = -(s - 1) • (euc4ToEuc2Prod w).1 := by
      rw [neg_smul, sub_smul, one_smul]; abel
    have hs_ge1 : 1 ≤ s := (one_le_div hq_pos).mpr hw_hi
    rw [hsub_q, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hs_ge1), sub_mul, one_mul,
      div_mul_cancel₀ _ hq_pos.ne']
    have hr_ge : 1 / 4 - δ / 2 ≤ r_exp := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨w', hw'_BdryK, hdist⟩) ⟨⟨hw_hi, hw_v⟩, hnotU⟩

end CompactProjectionHelpers

/-! ## Section 1: Retained-Base Cylinder Clearance & Static Zero-Circularity Envelope `Z_out_env` -/

section StaticEnvelope

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
  {b_clif : Qv.Q.S.κ → ℝ}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "I_pos" => SwFinalGroupFPosIdx Sel
local notation "J_don" => Bool × S2BPuncIdx Sel

/-- **Retained-Base Cylinder Clearance (`swFinalOutEnv_retCyl_at_rho_clear_all`)**:
On any strict retained-base disk `closedBall x₀.1 r_u`, `swFinalOutEnv_retCyl Qv l x₀ r_u (S1.ρ l).1`
lies inside `S1.B.swarmRetainedBase S1.ρ l` and every owning `swFinalRoom01_N_br`, and clears ALL
Stage-1 tori, ALL `G.C y` cores, ALL `extra05E_sub25_parBdry y`, ALL `swFinalTopAll`, and ALL foreign `S1.T m`! -/
theorem swFinalOutEnv_retCyl_at_rho_clear_all
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (l : Qv.Q.S.κ) (x₀ : ClosedD2) {r_u : ℝ}
    (ha : ‖(x₀ : Euc 2)‖ + r_u ≤ S1.B.a l)
    (hstrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + r_u < ‖(x₀ : Euc 2) - (S1.C l).u j‖) :
    let K₀ := swFinalOutEnv_retCyl Qv l x₀ r_u (S1.ρ l).1
    K₀ ⊆ S1.B.swarmRetainedBase S1.ρ l ∧
    (∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint K₀ ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
    Disjoint K₀ (⋃ y : I_par, Set.range (G.C y).disc.core) ∧
    Disjoint K₀ (⋃ y : I_par, Set.range (extra05E_sub25_parBdry y).map) ∧
    Disjoint K₀ (swFinalTopAll CA_ext CB_ext) ∧
    (∀ m : Qv.Q.S.κ, m ≠ l → Disjoint K₀ (S1.T m).stage.toThickened.thickening) ∧
    (∀ i : J_don, cdxAstra25_partnerBase Sel i.2 = l →
      K₀ ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) := by
  intro K₀
  have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have ha1 : S1.B.a l < 1 := by linarith [(S1.B.a_room l).2, (S1.B.a_room l).1, Qv.Q.bandStart_pos l]
  have hPt (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1 - x₀.1‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (S1.ρ l).1) :
      let u : Euc 2 := (euc4ToEuc2Prod z).1
      let v_u : Euc 2 := ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2
      ‖u‖ ≤ S1.B.a l ∧ ‖v_u‖ ≤ 1 ∧ (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ∧
      (Qv.Q.S.whitney l).extMap z = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v_u)) := by
    intro u v_u
    have hu_a : ‖u‖ ≤ S1.B.a l := by
      have htri := norm_add_le x₀.1 (u - x₀.1); rw [add_sub_cancel] at htri; linarith [hz.1]
    have hv_1 : ‖v_u‖ ≤ 1 := by
      dsimp only [v_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
      exact (inv_mul_le_iff₀ hρ0).mpr (by linarith [hz.2])
    have hu_str : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖ := fun j => by
      have htri := norm_add_le (u - (S1.C l).u j) (x₀.1 - u)
      have hrew : u - (S1.C l).u j + (x₀.1 - u) = x₀.1 - (S1.C l).u j := by abel
      rw [hrew, norm_sub_rev x₀.1 u] at htri
      linarith [hstrict j, hz.1]
    have hEq : (Qv.Q.S.whitney l).extMap z = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v_u)) := by
      rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l hu_a]
      congr 1
      rw [show (S1.ρ l).1 • v_u = (euc4ToEuc2Prod z).2 by
        dsimp only [v_u]; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]]
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    exact ⟨hu_a, hv_1, hu_str, hEq⟩
  have hK₀_ret : K₀ ⊆ S1.B.swarmRetainedBase S1.ρ l := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hu_a, hv_1, hu_str, hEq⟩ := hPt z hz
    rw [hEq]
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (hu_a.trans ha1.le)⟩,
       ⟨((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv_1⟩)
    exact ⟨handleToEuc4 p, ⟨p, fun j => (hu_str j).le, rfl⟩, rfl⟩
  have hK₀_S1 : K₀ ⊆ (S1.T l).stage.toThickened.thickening :=
    hK₀_ret.trans (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
  have hK₀_tor : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      Disjoint K₀ ((S1.t k).torusMap j '' modelPuncturedTorus4D) := by
    intro k j
    by_cases hkl : k = l
    · subst hkl
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ htor
      obtain ⟨hu_a, hv_1, hu_str, hEq⟩ := hPt z hz
      have hret_z : (Qv.Q.S.whitney k).extMap z ∈ S1.B.swarmRetainedBase S1.ρ k := hK₀_ret ⟨z, hz, rfl⟩
      have hinter : (Qv.Q.S.whitney k).extMap z ∈ (S1.B.base k).F (S1.ρ k) ''
          (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := by
        rw [← (S1.t k).hbase_inter_torus j]; exact ⟨hret_z, htor⟩
      rcases hinter with ⟨_, ⟨p', hp'_eq, rfl⟩, hFp'⟩
      change ‖(p'.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j at hp'_eq
      have hp'_ret : p' ∈ {q : StandardHandle | ∀ j' : Fin (S1.C k).g, (S1.δ k).1 j' ≤ ‖(q.1 : Euc 2) - (S1.C k).u j'‖} := by
        intro j'
        by_cases hjj : j' = j
        · subst hjj; exact hp'_eq.ge
        · have hsep := (S1.C k).gap (Ne.symm hjj)
          have hlt1 : (S1.δ k).1 j ≤ (S1.C k).radiusMax j := ((S1.δ k).2 j).2
          have hlt2 : (S1.δ k).1 j' ≤ (S1.C k).radiusMax j' := ((S1.δ k).2 j').2
          have htri := norm_sub_le ((S1.C k).u j - p'.1.1) ((S1.C k).u j' - p'.1.1)
          have hrew : (S1.C k).u j - p'.1.1 - ((S1.C k).u j' - p'.1.1) = (S1.C k).u j - (S1.C k).u j' := by abel
          rw [hrew, norm_sub_rev ((S1.C k).u j) p'.1.1, norm_sub_rev ((S1.C k).u j') p'.1.1, hp'_eq] at htri
          linarith
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (hu_a.trans ha1.le)⟩,
         ⟨((S1.ρ k).1)⁻¹ • (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv_1⟩)
      have hInj := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
      have hE := hInj ⟨p', hp'_ret, rfl⟩ ⟨p, fun j' => (hu_str j').le, rfl⟩ (hFp'.trans hEq)
      have hp1 : (p'.1 : Euc 2) = (euc4ToEuc2Prod z).1 := by
        simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hE
      rw [hp1] at hp'_eq; linarith [hu_str j]
    · exact ((S1.torus_disj_foreign_base k l hkl).symm.mono_left hK₀_ret).mono_right
        (Set.subset_iUnion (fun j' => (S1.t k).torusMap j' '' modelPuncturedTorus4D) j)
  have hK₀_bdry : Disjoint K₀ (⋃ y : I_par, Set.range (extra05E_sub25_parBdry y).map) := by
    refine Set.disjoint_iUnion_right.mpr fun y => Set.disjoint_right.mpr ?_
    rintro _ ⟨q, rfl⟩ hy
    rcases y with ⟨k, ⟨j | j, hp⟩⟩
    · exact Set.disjoint_left.mp (hK₀_tor k (j.cast (sep.hG_eq k))) hy
        ((S1.t k).torusMap (j.cast (sep.hG_eq k)) '' modelPuncturedTorus4D |> fun _ =>
          ⟨torusBasisAMap q, (torusBasis_mem_and_not_bdry.1 q).1, rfl⟩)
    · exact Set.disjoint_left.mp (hK₀_tor k (j.cast (sep.hG_eq k))) hy
        ⟨torusBasisBMap q, (torusBasis_mem_and_not_bdry.2 q).1, rfl⟩
  have hK₀_cores : Disjoint K₀ (⋃ y : I_par, Set.range (G.C y).disc.core) := by
    refine Set.disjoint_iUnion_right.mpr fun y => Set.disjoint_right.mpr ?_
    rintro _ ⟨u, rfl⟩ hy
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact G.open_disj y u hu (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hK₀_S1 hy⟩)))
    · have hu1 : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (not_lt.mp (by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using hu))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hcore_eq : (G.C y).disc.core u = (extra05E_sub25_parBdry y).map q := (G.C y).disc.agrees_boundary q
      exact Set.disjoint_left.mp hK₀_bdry hy (Set.mem_iUnion.mpr ⟨y, ⟨q, hcore_eq.symm⟩⟩)
  have hK₀_top : Disjoint K₀ (swFinalTopAll CA_ext CB_ext) :=
    Set.disjoint_iUnion_right.mpr fun i =>
      (((hGood.h04A.hDon i).2.2.2.2.2.2.2.2.2.1.symm.mono_left
        (Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) l |> fun h =>
          h.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))).mono_left hK₀_S1)
  have hK₀_for : ∀ m : Qv.Q.S.κ, m ≠ l → Disjoint K₀ (S1.T m).stage.toThickened.thickening :=
    fun m hml => (S1.stage1_pw hml.symm).mono_left hK₀_S1
  have hK₀_N : ∀ i : J_don, cdxAstra25_partnerBase Sel i.2 = l →
      K₀ ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) := fun i hi => by
    rcases i with ⟨b, ⟨x_val, u⟩⟩
    exact hK₀_S1.trans (hi ▸ (swFinalRoom01_N_br_props Sel R).2.2.2.2.2.1
      ⟨x_val, Finset.ne_empty_of_mem u.2⟩ u)
  exact ⟨hK₀_ret, hK₀_tor, hK₀_cores, hK₀_bdry, hK₀_top, hK₀_for, hK₀_N⟩

private lemma swOutEnv_scale_torusChordMap {d : ℝ} {z : Euc4}
    (hq : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusNormalScale d (torusChordMap z) =
      torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2)) := by
  have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 := by
    have h0 : |(euc4ToEuc2Prod z).1 0| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0
    linarith
  have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 := by
    have h1 : |(euc4ToEuc2Prod z).1 1| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1
    linarith
  unfold torusChordMap
  rw [torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hv,
    euc4ToEuc2Prod_euc2ProdToEuc4]

/-- **Unconditional Static Zero-Circularity Envelope (`swFinalOutEnv_staticEnvelope_exists`)**:
Directly from `(hFull, hGood)` with ZERO dependence on `(C, A_in, A_out, b_pole, flipW, R_0, R_hi, ρ_w)`,
constructs `(x₀, r_u, ε_post, d_thin, r_exp)` and the compact locally-finite per-slot static envelope
`K_out_env i` with closed union **`Z_out_env := ⋃ i, K_out_env i`** clearing ALL `G.C y` cores,
ALL Stage-1 tori, and ALL `extra05E_sub25_parBdry y`, containing `swFinalThinDonor R i`, sitting in
`swFinalRoom01_N_br Sel R (owner i)`, and containing EVERY future collar shell & `SwP1MidJ_02D` /
`#521` delayed-`r_exp` outgoing tube! -/
theorem swFinalOutEnv_staticEnvelope_exists
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (r_lo : Qv.Q.S.κ → ℝ) (hrlo : ∀ l, r_lo l < 1 / 4) :
    ∃ (x₀ : Qv.Q.S.κ → ClosedD2) (r_u ε_post : Qv.Q.S.κ → ℝ)
      (d_thin r_exp : J_don → ℝ) (K_out_env : J_don → Set M),
      let Z_out_env : Set M := ⋃ i : J_don, K_out_env i
      (∀ l, (Qv.Q.S.whitney l).core (x₀ l) = Qv.Q.q l ∧ 0 < r_u l ∧ 0 < ε_post l ∧ ε_post l < 1 / 2) ∧
      (∀ i, let l := cdxAstra25_partnerBase Sel i.2
        0 < d_thin i ∧ d_thin i ≤ 1 / 2 ∧ d_thin i / 2 < b_clif l ∧ r_lo l < r_exp i ∧ r_exp i < 1 / 4) ∧
      -- Exact 4-piece static definition of `K_out_env i`
      (∀ i, let l := cdxAstra25_partnerBase Sel i.2
        let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
        K_out_env i =
          swFinalOutEnv_retCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ∪
          H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin i} ∪
          H_don '' {w : Euc4 | r_exp i ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
            ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ∪
          swFinalThinDonor R i) ∧
      -- Compactness, LF, closedness, room containment, and full `InstA(Z_out_env)` clearances
      (∀ i, IsCompact (K_out_env i)) ∧
      LocallyFinite K_out_env ∧
      IsClosed Z_out_env ∧
      (∀ i, K_out_env i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
      (∀ i, swFinalThinDonor R i ⊆ K_out_env i) ∧
      Disjoint Z_out_env (⋃ y : I_par, Set.range (G.C y).disc.core) ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint Z_out_env ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
      Disjoint Z_out_env (⋃ y : I_par, Set.range (extra05E_sub25_parBdry y).map) ∧
      (∀ i : J_don, let l := cdxAstra25_partnerBase Sel i.2
        Disjoint (swFinalOutEnv_retCyl Qv l (x₀ l) (r_u l)
          ((1 + ε_post l) * (S1.ρ l).1)) (swFinalTopAll CA_ext CB_ext)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hGraph (l : Qv.Q.S.κ) := s2b_exactNeck_local_graph_in_whitney Qv hLift l
  choose x₀ δ₀ _ρ_g _a_k hx₀_q _hx₀_p _hx₀_b hδ₀_pos _hρg0 _hρg12 hx₀_4δ hx₀_punc _ _ _ using hGraph
  let r_u : Qv.Q.S.κ → ℝ := fun l => 2 * δ₀ l
  -- Global closed unions: `AllCores`, `AllTori`, `TopAll`
  let AllCores : Set M := ⋃ y : I_par, Set.range (G.C y).disc.core
  have hAllCores_cl : IsClosed AllCores :=
    (G.lf.subset fun y => (G.C y).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y).disc.core.continuous).isClosed
  let AllTori : Set M := ⋃ k : Qv.Q.S.κ, ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
  have hAllTori_cl : IsClosed AllTori :=
    ((s2b_stage1_thickening_lf S1).subset fun k => by
      rw [S1.stage1_thickening_eq]; exact subset_union_right).isClosed_iUnion fun k =>
      isClosed_iUnion_of_finite fun j =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed
  have hTopAll_cl : IsClosed (swFinalTopAll CA_ext CB_ext) :=
    (swV3BSub32_04B_topAll_isClosed_and_clear hGood.h04A).1
  -- Step 1: Post-`S1` thickening `ε_post l ∈ (0, 1/2)` per corner `l`
  have hEps_ex (l : Qv.Q.S.κ) :
      ∃ ε_p : ℝ, 0 < ε_p ∧ ε_p < 1 / 2 ∧
        let K_e := swFinalOutEnv_retCyl Qv l (x₀ l) (r_u l) ((1 + ε_p) * (S1.ρ l).1)
        Disjoint K_e AllCores ∧ Disjoint K_e AllTori ∧ Disjoint K_e (swFinalTopAll CA_ext CB_ext) ∧
        (∀ i : J_don, cdxAstra25_partnerBase Sel i.2 = l →
          K_e ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) := by
    have ha_l : ‖(x₀ l : Euc 2)‖ + r_u l ≤ S1.B.a l := by
      dsimp only [r_u]; linarith [hx₀_4δ l, (S1.B.a_room l).1, hδ₀_pos l]
    have hstr_l : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + r_u l < ‖(x₀ l : Euc 2) - (S1.C l).u j‖ := fun j => by
      dsimp only [r_u]; linarith [hx₀_punc l j, ((S1.δ l).2 j).2, hδ₀_pos l]
    obtain ⟨_, hK0_tor, hK0_cores, _, hK0_top, _, hK0_N⟩ :=
      swFinalOutEnv_retCyl_at_rho_clear_all hGood l (x₀ l) ha_l hstr_l
    have hFin_l : Finite {i : J_don // cdxAstra25_partnerBase Sel i.2 = l} := by
      have hfp : Set.Finite {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = l} := partnerBase_finite Sel l
      have hfb : Set.Finite {i : J_don | cdxAstra25_partnerBase Sel i.2 = l} := by
        have hsub : {i : J_don | cdxAstra25_partnerBase Sel i.2 = l} ⊆
            (Set.univ : Set Bool) ×ˢ {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = l} :=
          fun i hi => ⟨trivial, hi⟩
        exact (Set.finite_univ.prod hfp).subset hsub
      exact hfb.to_subtype
    let N_l : Set M := ⋂ i : {i : J_don // cdxAstra25_partnerBase Sel i.2 = l},
      swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i.1)
    have hNl_open : IsOpen N_l := isOpen_iInter_of_finite fun i => (swFinalRoom01_N_br_props Sel R).1 _
    let U_l : Set M := AllCoresᶜ ∩ AllToriᶜ ∩ (swFinalTopAll CA_ext CB_ext)ᶜ ∩ N_l
    have hUl_open : IsOpen U_l :=
      ((hAllCores_cl.isOpen_compl.inter hAllTori_cl.isOpen_compl).inter hTopAll_cl.isOpen_compl).inter hNl_open
    have hK0_U : swFinalOutEnv_retCyl Qv l (x₀ l) (r_u l) (S1.ρ l).1 ⊆ U_l := fun y hy =>
      ⟨⟨⟨Set.disjoint_left.mp hK0_cores hy,
        fun hT => by
          rcases Set.mem_iUnion.mp hT with ⟨k, hk⟩
          rcases Set.mem_iUnion.mp hk with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hK0_tor k j) hy hj⟩,
        Set.disjoint_left.mp hK0_top hy⟩,
        Set.mem_iInter.mpr fun i => hK0_N i.1 i.2 hy⟩
    obtain ⟨ε_p, hε0, hε12, hKe_sub⟩ :=
      swFinalOutEnv_compact_radial_thicken (Qv.Q.S.whitney l).contMDiff_extMap.continuous
        (x₀ l).1 (S1.ρ l).2.1 hUl_open hK0_U
    refine ⟨ε_p, hε0, hε12,
      Set.disjoint_left.mpr fun _ hy => (hKe_sub hy).1.1.1,
      Set.disjoint_left.mpr fun _ hy => (hKe_sub hy).1.1.2,
      Set.disjoint_left.mpr fun _ hy => (hKe_sub hy).1.2,
      fun i hi y hy => Set.mem_iInter.mp (hKe_sub hy).2 ⟨i, hi⟩⟩
  choose ε_post hε_pos hε_lt hRet_cores hRet_tori hRet_top hRet_N using hEps_ex
  -- Step 2: Delayed rim-collar radius `r_exp i ∈ (r_lo l, 1/4)` per slot `i`
  let d_thin : J_don → ℝ := fun i => min (1 / 2) (b_clif (cdxAstra25_partnerBase Sel i.2))
  have hd_pos (i : J_don) : 0 < d_thin i := lt_min (by norm_num) (hGood.hb_clif_pos _)
  have hd_le (i : J_don) : d_thin i ≤ 1 / 2 := min_le_left _ _
  have hd_half (i : J_don) : d_thin i / 2 < b_clif (cdxAstra25_partnerBase Sel i.2) := by
    have h1 : d_thin i ≤ b_clif (cdxAstra25_partnerBase Sel i.2) := min_le_right _ _
    linarith [hGood.hb_clif_pos (cdxAstra25_partnerBase Sel i.2)]
  have hHdon_cont (i : J_don) :
      ContinuousOn ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    have hSub_dom : {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆
        {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      fun _ hw => ⟨hw.1.trans (by norm_num), hw.2⟩
    have hcm_cont : ContinuousOn torusChordMap
        {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      (contDiffOn_torusChordMap.continuousOn).mono fun w hw => by
        show ‖(euc4ToEuc2Prod w).1‖ < 2; linarith [hw.1]
    have hsc_cont : ContinuousOn (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2))
        swarmFullThickTorus4D :=
      (((R i.1).torus i.2).htor_cd.continuousOn.mono ((R i.1).torus i.2).htor_dom_full).comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono
          (fun _ hx => (swarmFullThickTorus4D_subset_openDom hx).1))
        fun x hx => by
          rcases hx with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
          rw [torusNormalScale_torusThickMap hθ hφ hv]
          exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg v], rfl⟩
    exact hsc_cont.comp hcm_cont fun w hw => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hSub_dom hw).1 (hSub_dom hw).2
  have hBdry_sub_thin (i : J_don) :
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆
        swFinalThinDonor R i := by
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
    have hq0 : |(euc4ToEuc2Prod w).1 0| ≤ 2 := by
      have h0 : |(euc4ToEuc2Prod w).1 0| ≤ ‖(euc4ToEuc2Prod w).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod w).1 0
      linarith
    have hq1 : |(euc4ToEuc2Prod w).1 1| ≤ 2 := by
      have h1 : |(euc4ToEuc2Prod w).1 1| ≤ ‖(euc4ToEuc2Prod w).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod w).1 1
      linarith
    refine ⟨torusChordMap w, ?_, rfl⟩
    refine ⟨((⟨chordS1 ((euc4ToEuc2Prod w).1 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
      ⟨chordS1 ((euc4ToEuc2Prod w).1 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hv⟩), ?_, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖chordS1 ((euc4ToEuc2Prod w).1 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 ((euc4ToEuc2Prod w).1 1) - torusBaseE0‖ ^ 2 ∧ True
    rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
    have hsq : (euc4ToEuc2Prod w).1 0 ^ 2 + (euc4ToEuc2Prod w).1 1 ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 := by
      have h := (EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod w).1).symm
      rw [Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hsq, hq]; norm_num
  have hThin_tori (i : J_don) : Disjoint (swFinalThinDonor R i) AllTori := by
    have hst := (hGood.h04A.hDon i).2.2.2.2.2.1
    refine hst.mono_right ?_
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
    exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, by rw [S1.stage1_thickening_eq k]; exact Or.inr hk⟩))
  have hRexp_ex (i : J_don) :
      ∃ r_e : ℝ, r_lo (cdxAstra25_partnerBase Sel i.2) < r_e ∧ r_e < 1 / 4 ∧
        Disjoint (((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
          {w : Euc4 | r_e ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧
            ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) AllTori := by
    obtain ⟨r_e, hlo, hhi, hsub⟩ := swFinalOutEnv_exists_rimCollar_rExp (hHdon_cont i)
      (hrlo (cdxAstra25_partnerBase Sel i.2)) hAllTori_cl.isOpen_compl
      ((hBdry_sub_thin i).trans (Set.disjoint_left.mp (hThin_tori i)))
    exact ⟨r_e, hlo, hhi, Set.disjoint_left.mpr fun _ hy => hsub hy⟩
  choose r_exp hr_lo hr_hi hRim_tori using hRexp_ex
  -- Step 3: Assemble the 4-piece compact static envelope `K_out_env i`
  let K_thin (i : J_don) : Set M :=
    ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
      {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin i}
  let K_rim (i : J_don) : Set M :=
    ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
      {w : Euc4 | r_exp i ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1}
  let K_out_env (i : J_don) : Set M :=
    let l := cdxAstra25_partnerBase Sel i.2
    swFinalOutEnv_retCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ∪
      K_thin i ∪ K_rim i ∪ swFinalThinDonor R i
  have hKthin_sub_punc (i : J_don) : K_thin i ⊆ sub24_08F2_donorPuncBox ((R i.1).torus i.2) := by
    have hSub := sub24_08F2_thinChordBox_subset_donorPuncBox ((R i.1).torus i.2) (d := 1 / 2)
      (by norm_num) (by norm_num)
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
    exact hSub ⟨w, ⟨hq, hv.trans ((hd_le i).trans (by norm_num))⟩, rfl⟩
  have hKrim_sub_punc (i : J_don) : K_rim i ⊆ sub24_08F2_donorPuncBox ((R i.1).torus i.2) := by
    have hSub := sub24_08F2_thinChordBox_subset_donorPuncBox ((R i.1).torus i.2) (d := 1 / 2)
      (by norm_num) (by norm_num)
    rintro _ ⟨w, ⟨_, hq, hv⟩, rfl⟩
    exact hSub ⟨w, ⟨hq, hv⟩, rfl⟩
  have hKthin_tori (i : J_don) : Disjoint (K_thin i) AllTori := by
    have hsub_sc : K_thin i ⊆ ((R i.1).torus i.2).torusMap ''
        (torusNormalScale (d_thin i / 2) '' swarmFullThickTorus4D) := by
      rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
      have hd0 := hd_pos i
      let w' : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (d_thin i)⁻¹ • (euc4ToEuc2Prod w).2)
      have hw'_q : ‖(euc4ToEuc2Prod w').1‖ ≤ 1 := by
        rw [show (euc4ToEuc2Prod w').1 = (euc4ToEuc2Prod w).1 from by simp [w', euc4ToEuc2Prod_euc2ProdToEuc4]]
        linarith
      have hw'_v : ‖(euc4ToEuc2Prod w').2‖ ≤ 1 := by
        rw [show (euc4ToEuc2Prod w').2 = (d_thin i)⁻¹ • (euc4ToEuc2Prod w).2 from by simp [w', euc4ToEuc2Prod_euc2ProdToEuc4],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le)]
        exact (inv_mul_le_iff₀ hd0).mpr (by linarith)
      refine ⟨torusNormalScale (d_thin i / 2) (torusChordMap w'), ⟨torusChordMap w', ?_, rfl⟩, ?_⟩
      · rw [← euc2ProdToEuc4_euc4ToEuc2Prod w']
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D hw'_q hw'_v
      · change ((R i.1).torus i.2).torusMap (torusNormalScale (d_thin i / 2) (torusChordMap w')) =
          ((R i.1).torus i.2).torusMap (torusNormalScale (1 / 2) (torusChordMap w))
        rw [swOutEnv_scale_torusChordMap hw'_q hw'_v,
          swOutEnv_scale_torusChordMap (hq.trans (by norm_num)) (hv.trans ((hd_le i).trans (by norm_num)))]
        congr 2
        refine congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)
        · simp [w', euc4ToEuc2Prod_euc2ProdToEuc4]
        · simp only [w', euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
          rw [show d_thin i / 2 * (d_thin i)⁻¹ = 1 / 2 by field_simp [hd0.ne']]
    exact (hGood.hThinFull_clear_s1NoBase i (half_pos (hd_pos i)).le (hd_half i)
      (by linarith [hd_le i])).mono hsub_sc (subset_union_left.trans subset_union_left)
  have hKout_cpt (i : J_don) : IsCompact (K_out_env i) := by
    let l := cdxAstra25_partnerBase Sel i.2
    have hc1 := swFinalOutEnv_retCyl_isCompact Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)
    have hc2 : IsCompact (K_thin i) :=
      ((by simpa using swOutEnv_isCompact_eucBox 0 (1 / 4) (d_thin i) :
        IsCompact {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin i}).image_of_continuousOn
        ((hHdon_cont i).mono fun _ hw => ⟨hw.1, hw.2.trans ((hd_le i).trans (by norm_num))⟩))
    have hc3 : IsCompact (K_rim i) := by
      have hcl : IsClosed {w : Euc4 | r_exp i ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
        (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
          ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      have hbox : IsCompact {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
        simpa using swOutEnv_isCompact_eucBox 0 (1 / 4) 1
      exact (hbox.of_isClosed_subset hcl fun _ hw => ⟨hw.2.1, hw.2.2⟩).image_of_continuousOn
        ((hHdon_cont i).mono fun _ hw => ⟨hw.2.1, hw.2.2⟩)
    have hc4 : IsCompact (swFinalThinDonor R i) :=
      s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((R i.1).torus i.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          fun _ hz => ((R i.1).torus i.2).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))
    exact ((hc1.union hc2).union hc3).union hc4
  have hKout_N (i : J_don) : K_out_env i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) := by
    have hPunc_N : sub24_08F2_donorPuncBox ((R i.1).torus i.2) ⊆
        swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) :=
      (swFinalC1_puncBox_sub_cornerOpenBall_and_clears hFull hGood.h04A hGood.hTop_clear_puncBox).2.2.2.2.2.1 i |>.trans
        (((Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall_subset_imgBall).trans
          (swFinalRoom01_cornerBall_sub_ownerN_br Sel R i))
    have hThin_N : swFinalThinDonor R i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) := by
      obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
      rcases hEq with rfl
      rw [swFinalGroupF_owner_slot]
      exact (swFinalRoom01_N_br_props Sel R).2.2.1 x j
    exact union_subset (union_subset (union_subset (hRet_N _ i rfl)
      ((hKthin_sub_punc i).trans hPunc_N)) ((hKrim_sub_punc i).trans hPunc_N)) hThin_N
  have hKout_lf : LocallyFinite K_out_env := (swFinalRoom01_ownerN_br_lf Sel R).subset hKout_N
  have hZ_cl : IsClosed (⋃ i : J_don, K_out_env i) := hKout_lf.isClosed_iUnion fun i => (hKout_cpt i).isClosed
  have hZ_cores : Disjoint (⋃ i : J_don, K_out_env i) AllCores := by
    refine Set.disjoint_iUnion_left.mpr fun i => ?_
    have hFull_c : Disjoint (swFinalE1FullDonor R i) AllCores := (hGood.h04A.hDon i).2.2.2.2.2.2.1
    exact ((hRet_cores _).union_left (hFull_c.mono_left ((hKthin_sub_punc i).trans (sub24_08F2_donorPuncBox_subset_full _)))).union_left
      (hFull_c.mono_left ((hKrim_sub_punc i).trans (sub24_08F2_donorPuncBox_subset_full _))) |>.union_left
      (hFull_c.mono_left (swFinalRoom01_thinDonor_sub_full R i))
  have hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      Disjoint (⋃ i : J_don, K_out_env i) ((S1.t k).torusMap j '' modelPuncturedTorus4D) := by
    intro k j
    have hsubT : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ AllTori := fun _ hy =>
      Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, hy⟩⟩
    exact (Set.disjoint_iUnion_left.mpr fun i =>
      (((hRet_tori _).union_left (hKthin_tori i)).union_left (hRim_tori i)).union_left (hThin_tori i)).mono_right hsubT
  have hZ_bdry : Disjoint (⋃ i : J_don, K_out_env i) (⋃ y : I_par, Set.range (extra05E_sub25_parBdry y).map) := by
    refine Set.disjoint_iUnion_right.mpr fun y => Set.disjoint_right.mpr ?_
    rintro _ ⟨q, rfl⟩ hy
    rcases y with ⟨k, ⟨j | j, hp⟩⟩
    · exact Set.disjoint_left.mp (hZ_tori k (j.cast (sep.hG_eq k))) hy
        ⟨torusBasisAMap q, (torusBasis_mem_and_not_bdry.1 q).1, rfl⟩
    · exact Set.disjoint_left.mp (hZ_tori k (j.cast (sep.hG_eq k))) hy
        ⟨torusBasisBMap q, (torusBasis_mem_and_not_bdry.2 q).1, rfl⟩
  refine ⟨x₀, r_u, ε_post, d_thin, r_exp, K_out_env,
    fun l => ⟨hx₀_q l, by dsimp only [r_u]; linarith [hδ₀_pos l], hε_pos l, hε_lt l⟩,
    fun i => ⟨hd_pos i, hd_le i, hd_half i, hr_lo i, hr_hi i⟩,
    fun _ => rfl, hKout_cpt, hKout_lf, hZ_cl, hKout_N,
    fun _ => subset_union_right, hZ_cores, hZ_tori, hZ_bdry, fun i => hRet_top _⟩

/-- **1-Line Containment & Disjointness Closer (`swFinalOutEnv_disj_base_closes_32_38_and_collar`)**:
From Step-1 `InstA(Z_out_env)`'s `∀ x, Disjoint (BasePunc C x) Z_out_env`, IMMEDIATELY closes:
- **`#38 hD_disj_allBase`** (all thin donors `swFinalThinDonor R i`),
- **`hCyl_base`** (every `SwFinal_InstCross` collar shell with `‖z_p - x₀‖ + r_shell ≤ r_u` & `R_hi ≤ 1 + ε_post`),
- **`#32 hOut_disj_allBase`** (every future `A_out i ⊆ K_out_env i`, regardless of `(b_pole, flipW, R_0, R_hi, ρ_w)`)! -/
theorem swFinalOutEnv_disj_base_closes_32_38_and_collar
    {C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {x₀ : Qv.Q.S.κ → ClosedD2} {r_u ε_post : Qv.Q.S.κ → ℝ}
    {K_out_env : J_don → Set M}
    (hK_ret : ∀ i : J_don, let l := cdxAstra25_partnerBase Sel i.2
      swFinalOutEnv_retCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ⊆ K_out_env i)
    (hK_thin : ∀ i : J_don, swFinalThinDonor R i ⊆ K_out_env i)
    (hBase_disj : ∀ x : I_pos, Disjoint (swFinalBasePunc C u δ x) (⋃ i : J_don, K_out_env i)) :
    (∀ i x, Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)) ∧
    (∀ {z_p : J_don → ClosedD2} {r_shell R_0 R_hi : J_don → ℝ},
      (∀ i, ‖(z_p i).1 - (x₀ (cdxAstra25_partnerBase Sel i.2)).1‖ + r_shell i ≤
        r_u (cdxAstra25_partnerBase Sel i.2)) →
      (∀ i, R_hi i ≤ 1 + ε_post (cdxAstra25_partnerBase Sel i.2)) →
      ∀ i x, Disjoint (swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2)
        (z_p i) (r_shell i) (R_0 i) (R_hi i)) (swFinalBasePunc C u δ x)) ∧
    (∀ {A_out : J_don → Cdx25B2RegularAnnulus M},
      (∀ i, (A_out i).F '' cdx25B_annulus ⊆ K_out_env i) →
      ∀ i x, Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) := by
  have hK_base (i : J_don) (x : I_pos) : Disjoint (K_out_env i) (swFinalBasePunc C u δ x) :=
    (hBase_disj x).symm.mono_left (Set.subset_iUnion K_out_env i)
  refine ⟨fun i x => (hK_base i x).mono_left (hK_thin i),
    fun {z_p r_shell R_0 R_hi} hz hR i x => ?_,
    fun {A_out} hOut i x => (hK_base i x).mono_left (hOut i)⟩
  have hsub : swFinalInstCross_collarShell S1 (cdxAstra25_partnerBase Sel i.2)
      (z_p i) (r_shell i) (R_0 i) (R_hi i) ⊆
      swFinalOutEnv_retCyl Qv (cdxAstra25_partnerBase Sel i.2)
        (x₀ (cdxAstra25_partnerBase Sel i.2)) (r_u (cdxAstra25_partnerBase Sel i.2))
        ((1 + ε_post (cdxAstra25_partnerBase Sel i.2)) * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1) := by
    rintro _ ⟨z, ⟨hu, _, hv⟩, rfl⟩
    refine ⟨z, ⟨?_, ?_⟩, rfl⟩
    · have htri := norm_add_le ((euc4ToEuc2Prod z).1 - (z_p i).1)
        ((z_p i).1 - (x₀ (cdxAstra25_partnerBase Sel i.2)).1)
      rw [sub_add_sub_cancel] at htri
      linarith [hz i]
    · nlinarith [hR i, (S1.ρ (cdxAstra25_partnerBase Sel i.2)).2.1]
  exact (hK_base i x).mono_left (hsub.trans (hK_ret i))

end StaticEnvelope

#print axioms Poincare4DModern.Core.swFinalOutEnv_retCyl_isCompact
#print axioms Poincare4DModern.Core.swFinalOutEnv_compact_radial_thicken
#print axioms Poincare4DModern.Core.swFinalOutEnv_exists_rimCollar_rExp
#print axioms Poincare4DModern.Core.swFinalOutEnv_retCyl_at_rho_clear_all
#print axioms Poincare4DModern.Core.swFinalOutEnv_staticEnvelope_exists
#print axioms Poincare4DModern.Core.swFinalOutEnv_disj_base_closes_32_38_and_collar

end Poincare4DModern.Core
