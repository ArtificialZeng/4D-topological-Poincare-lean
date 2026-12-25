/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Empty-Band Real-Wall 4D Dock Boxes Clearing ALL Stage-1 Thickenings, Donors, `P₁`/`P₂` Obstacles & Pairwise Crossings (`Sub24Seal_07`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_07_EmptyBandRealWallDocks4D`)

Closes the global multi-crossing & Stage-1 collision gap on `GPT-V3B-39` (`#317`) offset real-wall
charts strictly over already-compiled `.olean`s (`SwCaseAAlt_05`, `SwM1Donor_03`):

1. **`sub24Seal07_antipodalAngle_clear`** & **`sub24Seal07_realWallModel_radialGap_and_angularReserve`**:
   For ANY `0 < α ≤ 1 / 200`, `θ = Real.arcsin (-(8 * α))`, `|e| ≤ α`, ANY `θ₀ : ℝ` with
   `1 / 16 ≤ ‖rotAngle2D θ₀ torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖` (e.g., `θ₀ = swarmParBeta + π`),
   ANY `w : ℝ`, and ANY `n : ClosedD2`, proves the `r_u = 1` real-chart signed-wall slice satisfies:
   - exact two-sided Clifford radial-gap bounds
     `Real.sin ((7 / 8) * α) / 32 ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ Real.sin ((9 / 8) * α) / 32`,
   - `z ∈ sub24ModelNarrowClosedShellC (1 / 512)`, AND
   - **`z ∈ cdxUltra25B_angularReserveShell`**!
2. **`sub24Seal07_realWallChart_slice_avoids_all_obstacles`**:
   Because the `r_u = 1` slice lies inside `cdxUltra25B_angularReserveShell`, under
   `V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1` and `SwM1DonorSepExtra sep`,
   ANY empty-band offset `α` avoiding all Stage-1 `.parallelTorus` bands at `l_y` simultaneously clears:
   - **ALL Stage-1 thickenings `⋃ k', (S1.T k').stage.toThickened.thickening`** (every retained base,
     every `.localFill`, every neck, AND every `.parallelTorus` handle at ALL corners — automatically
     preserving `hSeam`, `parBody_disj_foreign_stage1`, AND B-self-hit `open_disj_bdy`!),
   - **ALL `swM1Donor_staticObs Qv S1`** (Stage-1 thickenings, `s24cLocalFillUnion S1 ⊇ s2bLocalFillGropeUnion S1`,
     and ALL own & foreign `outerCollar`),
   - **ALL `stage3WhitneyObstacle`, `extra05E_crescentUnion`, `M_A1` cores, and `swarmRound2ExactDualCore`**!
3. **`sub24Seal07_exists_corner_minStage1Alpha`**:
   Uses `s2b_stage1_thickening_lf S1` and compactness of `(Qv.Q.cornerChart l).chart.scaledEmbed '' closedBall 0 4`
   to prove there are only finitely many Stage-1 `.parallelTorus` handles landing at each corner `l`,
   producing an explicit positive floor `0 < α_min l ≤ 1 / 200`.
4. **`sub24Seal07_exists_simultaneous_emptyBand_realWallDocks`**:
   For ANY finite-per-corner crossing index `lab : J → Qv.Q.S.κ` (e.g., `S2BPuncIdx Sel`) and ANY
   per-corner donor lower floor `α_forb : Qv.Q.S.κ → ℝ`, assigns strictly separated geometric offsets
   `α_dock p` (`e_dock p = α_dock p / 2`) inside disjoint open radial-gap bands
   `(sin((3/4) α_dock p) / 32, sin((5/4) α_dock p) / 32)` and independent radial box widths `δ_r p ∈ (0, 1/4)`,
   delivering **simultaneous, pairwise-disjoint, locally finite 4D closed real-wall dock boxes**
   clearing **ALL of `swM1Donor_staticObs Qv S1`, `stage3WhitneyObstacle`, `extra05E_crescentUnion`,
   `M_A1`, `swarmRound2ExactDualCore`, AND EVERY reserved donor in both banks `D` & `E`**, while
   retaining the exact full-width `v6StepDKbB Qv` membership iff `r_u = 1 ∧ w² + sin² θ ≤ 1` across `ClosedD2`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private childALead_uPunc childALead_puncDiffeoMargin childALead_puncDiffeoMargin_spec
  childALead_puncShiftMargin_le from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02A_Prop162ParallelCopiesAndTagging4D

/-! ## Section 1: Exact Two-Sided Radial-Gap Bounds & `cdxUltra25B_angularReserveShell` Inclusion -/

section RealWallRadialGapAndReserve

private lemma sub24Seal07_norm_rotBase (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; exact norm_torusBaseE0

private lemma sub24Seal07_rotBase_sub_le (a b : ℝ) :
    ‖rotAngle2D (a + b) torusBaseE0 - rotAngle2D a torusBaseE0‖ ≤ 2 * |b| := by
  have hsin : |Real.sin (a + b) - Real.sin a| ≤ |b| := by
    have h := Real.abs_sin_sub_sin_le (a + b) a
    simpa only [add_sub_cancel_left] using h
  have hcos : |Real.cos (a + b) - Real.cos a| ≤ |b| := by
    have h := Real.abs_sin_sub_sin_le (a + b + Real.pi / 2) (a + Real.pi / 2)
    rw [Real.sin_add_pi_div_two, Real.sin_add_pi_div_two] at h
    have hsub : (a + b + Real.pi / 2) - (a + Real.pi / 2) = b := by ring
    rwa [hsub] at h
  have hsq : ‖rotAngle2D (a + b) torusBaseE0 - rotAngle2D a torusBaseE0‖ ^ 2 ≤ (2 * |b|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs]
    have h1 : |Real.cos (a + b) - Real.cos a| ^ 2 ≤ |b| ^ 2 := by
      nlinarith [abs_nonneg (Real.cos (a + b) - Real.cos a), abs_nonneg b]
    have h2 : |Real.sin (a + b) - Real.sin a| ^ 2 ≤ |b| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (a + b) - Real.sin a), abs_nonneg b]
    nlinarith [sq_nonneg |b|]
  nlinarith [norm_nonneg (rotAngle2D (a + b) torusBaseE0 - rotAngle2D a torusBaseE0), abs_nonneg b]

/-- Explicit antipodal target angle `θ₀ = swarmParBeta + π` at distance `2 ≥ 1/16` from the
puncture image `rotAngle2D swarmParBeta torusBaseE0`. -/
theorem sub24Seal07_antipodalAngle_clear :
    (1 / 16 : ℝ) ≤
      ‖rotAngle2D (swarmParBeta + Real.pi) torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖ := by
  have hneg : rotAngle2D (swarmParBeta + Real.pi) torusBaseE0 =
      -(rotAngle2D swarmParBeta torusBaseE0) := by
    ext i; fin_cases i <;>
      simp [rotAngle2D_torusBaseE0, Real.cos_add_pi, Real.sin_add_pi]
  rw [hneg]
  have hsub : -(rotAngle2D swarmParBeta torusBaseE0) - rotAngle2D swarmParBeta torusBaseE0 =
      (-2 : ℝ) • rotAngle2D swarmParBeta torusBaseE0 := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hsub, norm_smul, Real.norm_eq_abs, sub24Seal07_norm_rotBase]
  norm_num

/-- **Exact Two-Sided Radial-Gap Bounds & `cdxUltra25B_angularReserveShell` Inclusion**:
For ANY `0 < α ≤ 1 / 200`, `θ = Real.arcsin (-(8 * α))`, `|e| ≤ α`, ANY `θ₀` with
`1 / 16 ≤ ‖rotAngle2D θ₀ torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖`, ANY `w : ℝ`,
and ANY `n : ClosedD2`, the `r_u = 1` real-wall slice `z = swCaseAAltRealWallModel θ θ₀ e ![1, w, n₀, n₁]`
has radial gap strictly trapped in `[sin((7/8) α) / 32, sin((9/8) α) / 32]` AND lies inside
BOTH `sub24ModelNarrowClosedShellC (1 / 512)` AND `cdxUltra25B_angularReserveShell`! -/
theorem sub24Seal07_realWallModel_radialGap_and_angularReserve
    {α θ₀ e w : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (he : |e| ≤ α)
    (hθ₀ : (1 / 16 : ℝ) ≤ ‖rotAngle2D θ₀ torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖)
    (n : ClosedD2) :
    let θ := Real.arcsin (-(8 * α))
    let z := swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1])
    Real.sin ((7 / 8 : ℝ) * α) / 32 ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ Real.sin ((9 / 8 : ℝ) * α) / 32 ∧
    (63 / 64 : ℝ) < ‖euc4FstCLM z‖ ∧
    ‖euc4SndCLM z‖ < (63 / 64 : ℝ) ∧
    z ∈ sub24ModelNarrowClosedShellC (1 / 512) ∧
    z ∈ cdxUltra25B_angularReserveShell := by
  intro θ z
  have hpi := Real.pi_gt_three
  have hsinθ : Real.sin θ = -(8 * α) := Real.sin_arcsin (by linarith) (by linarith)
  have hn0 : |n.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 0).trans (mem_closedBall_zero_iff.mp n.2)
  have hn1 : |n.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans (mem_closedBall_zero_iff.mp n.2)
  have he0 : |e * n.1 0| ≤ α := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg e) hn0).trans he
  have he1 : |e * n.1 1| ≤ α := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg e) hn1).trans he
  set ψ : ℝ := θ + e * n.1 1
  have hsin_diff : |Real.sin ψ - Real.sin θ| ≤ α :=
    (Real.abs_sin_sub_sin_le ψ θ).trans (by simpa [ψ] using he1)
  have hsinψ_lo : -(9 * α) ≤ Real.sin ψ := by linarith [(abs_le.mp hsin_diff).1, hsinθ]
  have hsinψ_hi : Real.sin ψ ≤ -(7 * α) := by linarith [(abs_le.mp hsin_diff).2, hsinθ]
  set y : ℝ := Real.sin ψ / 8
  have hny_lo : (7 / 8 : ℝ) * α ≤ -y := by dsimp only [y]; linarith
  have hny_hi : -y ≤ (9 / 8 : ℝ) * α := by dsimp only [y]; linarith
  have hny_pos : 0 < -y := by linarith
  have hny_small : -y ≤ 9 / 1600 := by linarith
  have ha_pos : 0 < 1 - (Real.cos y + Real.sin y) / 64 := by
    linarith [Real.cos_le_one y, Real.sin_le_one y]
  have hb_pos : 0 < 1 - (Real.cos y - Real.sin y) / 64 := by
    linarith [Real.cos_le_one y, (abs_le.mp (Real.abs_sin_le_one y)).1]
  let u_vec : Euc 2 := rotAngle2D (θ₀ + e * n.1 0) torusBaseE0
  have hz_eq : z = euc2ProdToEuc4
      ((1 - (Real.cos y + Real.sin y) / 64) •
          rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0,
        (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_vec)) := by
    dsimp only [z, swCaseAAltRealWallModel, y, ψ, θ, u_vec]
    unfold swarmMeridianBExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul]
  have hfst_norm : ‖euc4FstCLM z‖ = 1 - (Real.cos y + Real.sin y) / 64 := by
    rw [hz_eq]
    have h1 : euc4FstCLM (euc2ProdToEuc4
        ((1 - (Real.cos y + Real.sin y) / 64) •
            rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0,
          (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_vec))) =
        (1 - (Real.cos y + Real.sin y) / 64) •
          rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0 := by
      simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, norm_smul, Real.norm_of_nonneg ha_pos.le, sub24Seal07_norm_rotBase, mul_one]
  have hsnd_norm : ‖euc4SndCLM z‖ = 1 - (Real.cos y - Real.sin y) / 64 := by
    rw [hz_eq]
    have h2 : euc4SndCLM (euc2ProdToEuc4
        ((1 - (Real.cos y + Real.sin y) / 64) •
            rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0,
          (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_vec))) =
        (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_vec) := by
      simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h2, norm_smul, Real.norm_of_nonneg hb_pos.le, norm_swarmDiskShift2D, norm_neg,
      sub24Seal07_norm_rotBase, mul_one]
  have hdiff_eq : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ = Real.sin (-y) / 32 := by
    rw [hfst_norm, hsnd_norm, Real.sin_neg]; ring
  have hgap_lo : Real.sin ((7 / 8 : ℝ) * α) / 32 ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ := by
    rw [hdiff_eq]
    have hm := Real.strictMonoOn_sin.monotoneOn
      (show (7 / 8 : ℝ) * α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
      (show -y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith) hny_lo
    linarith
  have hgap_hi : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ Real.sin ((9 / 8 : ℝ) * α) / 32 := by
    rw [hdiff_eq]
    have hm := Real.strictMonoOn_sin.monotoneOn
      (show -y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith)
      (show (9 / 8 : ℝ) * α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith) hny_hi
    linarith
  have hsin_ny_pos : 0 < Real.sin (-y) :=
    Real.sin_pos_of_pos_of_lt_pi hny_pos (by linarith)
  have hsin_y_neg : Real.sin y < 0 := by rw [← neg_neg y, Real.sin_neg]; linarith
  have hcs_add_lt : Real.cos y + Real.sin y < 1 := by linarith [Real.cos_le_one y]
  have hcs_sub_gt : 1 < Real.cos y - Real.sin y := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := y)
    have hs := Real.sin_gt_sub_cube hny_pos
    rw [Real.sin_neg] at hs
    have hy2 : y ^ 2 ≤ (-y) / 100 := by nlinarith
    have hy3 : (-y) ^ 3 ≤ (-y) / 10000 := by nlinarith
    linarith
  have hfst_gt : (63 / 64 : ℝ) < ‖euc4FstCLM z‖ := by rw [hfst_norm]; linarith
  have hsnd_lt : ‖euc4SndCLM z‖ < (63 / 64 : ℝ) := by rw [hsnd_norm]; linarith
  have hdiff_512 : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 512 := by
    have h1 : Real.sin ((9 / 8 : ℝ) * α) ≤ (9 / 8 : ℝ) * α := Real.sin_le (by linarith)
    linarith
  have hrho : SwarmV5Geom.cliffRhoSq z = SwarmV5Geom.cliffR0 ^ 2 := by
    unfold SwarmV5Geom.cliffRhoSq SwarmV5Geom.cliffR0
    rw [hfst_norm, hsnd_norm, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs2 := Real.cos_sq_add_sin_sq y
    nlinarith
  have hz_nar512 : z ∈ sub24ModelNarrowClosedShellC (1 / 512) :=
    ⟨⟨hrho.le, (hsnd_lt.trans hfst_gt).le, hfst_gt.le⟩, hdiff_512⟩
  have hz_nar256 : z ∈ sub24ModelNarrowClosedShell :=
    ⟨hz_nar512.1, hdiff_512.trans (by norm_num)⟩
  have hz_ang : z ∈ cdxUltra25B_angularReserveShell := by
    refine ⟨hz_nar256, Or.inr ?_⟩
    have hsnd_unit : ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z = swarmAngleShift2D (-u_vec) := by
      have hsnd_eq : euc4SndCLM z = (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_vec) := by
        rw [hz_eq]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsnd_norm, hsnd_eq, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
      exact swarmDiskShift2D_on_sphere (by rw [norm_neg]; exact sub24Seal07_norm_rotBase _)
    rw [hsnd_unit]
    have hu_close : ‖u_vec - rotAngle2D θ₀ torusBaseE0‖ ≤ 2 * α :=
      (sub24Seal07_rotBase_sub_le θ₀ (e * n.1 0)).trans (by linarith)
    have htri : ‖rotAngle2D θ₀ torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖ ≤
        ‖u_vec - rotAngle2D swarmParBeta torusBaseE0‖ + ‖u_vec - rotAngle2D θ₀ torusBaseE0‖ := by
      calc ‖rotAngle2D θ₀ torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖
          = ‖(u_vec - rotAngle2D swarmParBeta torusBaseE0) - (u_vec - rotAngle2D θ₀ torusBaseE0)‖ := by
              congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hdist_u : childALead_puncDiffeoMargin ≤ ‖u_vec - childALead_uPunc‖ := by
      have hup : childALead_uPunc = rotAngle2D swarmParBeta torusBaseE0 := by
        unfold childALead_uPunc; exact swarmPuncDiskDiffeo2D_baseE0
      rw [hup]
      linarith [childALead_puncDiffeoMargin_spec.2.1]
    exact childALead_puncShiftMargin_le (sub24Seal07_norm_rotBase _) hdist_u
  exact ⟨hgap_lo, hgap_hi, hfst_gt, hsnd_lt, hz_nar512, hz_ang⟩

end RealWallRadialGapAndReserve

/-! ## Section 2: Full Stage-1, `staticObs`, `P₁`/`P₂` & Parallel-Torus Avoidance on Empty-Band Slices -/

section SliceObstacleClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Unified closed obstacle bundle for `Sub24Seal_07`: ALL `swM1Donor_staticObs Qv S1` (Stage-1
thickenings `⋃ k, (S1.T k)`, closed `.localFill` balls `s24cLocalFillUnion S1`, ALL own & foreign
outer collars), PLUS `stage3WhitneyObstacle`, `extra05E_crescentUnion`, ALL `M_A1` cores, and ALL
`swarmRound2ExactDualCore Qv m (sep.M_B1 m)`. -/
def sub24Seal07AllDockObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) : Set M :=
  swM1Donor_staticObs Qv S1 ∪
    stage3WhitneyObstacle P Qv.Q.S.F' ∪
    extra05E_crescentUnion Qv ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

lemma sub24Seal07_isClosed_allDockObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :
    IsClosed (sub24Seal07AllDockObstacles sep) :=
  (((swM1Donor_staticObs_isClosed Qv S1).union Qv.Q.S.isClosed_obstacleW).union
    (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
    (s2b_isClosed_iUnion_MA1_exactDualCore sep)

/-- Any corner-chart point `scaledEmbed z` (`z ∈ ball 0 4`) whose radial gap `‖fst z‖ - ‖snd z‖`
avoids `[sin(a - 2v)/32, sin(a + 2v)/32]` (or lies in another corner `m ≠ l_y`) is 100% disjoint
from `(swarmLiftParTorus Qv hLift m sgn a v).torusMap '' swarmFullThickTorus4D`. -/
lemma sub24Seal07_cornerPt_not_mem_parTorus_of_gap
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {l_y m : Qv.Q.S.κ} {z : Euc4} (hz4 : z ∈ Metric.closedBall (0 : Euc4) 4)
    {sgn : Bool} {a v : ℝ} (ha0 : 0 < a) (ha200 : a ≤ 1 / 200) (hv0 : 0 < v) (hv8 : v ≤ a / 8)
    {ha16 : |a| ≤ 1 / 16} {hv32 : v ≤ 1 / 32}
    (hGap : m = l_y →
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < Real.sin (a - 2 * v) / 32 ∨
      Real.sin (a + 2 * v) / 32 < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) :
    (Qv.Q.cornerChart l_y).chart.scaledEmbed z ∉
      (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha16 hv0 hv32).torusMap '' swarmFullThickTorus4D := by
  rintro ⟨w, hw, hEq⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift m sgn ha16 hv0 hv32).torusMap_eq w] at hEq
  have hw4 : swarmParTorusMap sgn a v w ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn ha16 hv0 hv32 hw)
  by_cases hml : m = l_y
  · have hGap' := hGap hml
    subst hml
    have hzw := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      hw4 hz4 hEq
    have hb := swarmParTorusMap_norm_bounds sgn ha0 ha200 hv0 hv8 hw
    dsimp only at hb
    rw [hzw] at hb
    rcases hGap' with hlt | hgt <;> linarith [hb.1, hb.2.1]
  · have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, hw4, rfl⟩
    have h2 := (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
      ⟨_, hz4, rfl⟩
    exact Set.disjoint_left.mp (hCorner_pw hml) h1 (hEq ▸ h2)

/-- **Full All-Obstacles Clearance on Any Empty-Band `r_u = 1` Real-Wall Slice**:
Under `hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1` and
`hExtra : SwM1DonorSepExtra sep`, ANY `α ∈ (0, 1 / 200]` avoiding all Stage-1 `.parallelTorus`
bands at corner `l_y` (with `|e| ≤ α` and `θ₀` off the puncture image) clears EVERY obstacle in
`sub24Seal07AllDockObstacles sep` (ALL `(S1.T k').stage.toThickened.thickening`, ALL `.localFill`,
ALL `outerCollar`, `stage3WhitneyObstacle`, `extra05E_crescentUnion`, `M_A1`, `swarmRound2ExactDualCore`)! -/
theorem sub24Seal07_realWallChart_slice_avoids_all_obstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (l_y : Qv.Q.S.κ) {α θ₀ e w : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (he : |e| ≤ α)
    (hθ₀ : (1 / 16 : ℝ) ≤ ‖rotAngle2D θ₀ torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖)
    (hAvoidPar : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (h : S1.isParTorus k j),
      S1.parTorusLabel k j h = l_y →
        (9 / 8 : ℝ) * α < S1.parTorusAlpha k j h - 2 * S1.parTorusRho k j h ∨
        S1.parTorusAlpha k j h + 2 * S1.parTorusRho k j h < (7 / 8 : ℝ) * α)
    (n : ClosedD2) :
    swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α))) θ₀ e
        (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1]) ∉
      sub24Seal07AllDockObstacles sep := by
  let θ := Real.arcsin (-(8 * α))
  let z := swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1])
  let x := (Qv.Q.cornerChart l_y).chart.scaledEmbed z
  obtain ⟨hgap_lo, hgap_hi, hfst_gt, hsnd_lt, hz_nar512, hz_ang⟩ :=
    sub24Seal07_realWallModel_radialGap_and_angularReserve (w := w) hα0 hα he hθ₀ n
  have hz_ball2 : z ∈ Metric.ball (0 : Euc4) 2 := s24cModelParTorusShell_subset_ball2 hz_nar512.1
  have hz_ball4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_ball2)
  have hx_ang : x ∈ cdxUltra25B_angularReserveUnion Qv := Set.mem_iUnion.mpr ⟨l_y, z, hz_ang, rfl⟩
  have hx_nar : x ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) := Set.mem_iUnion.mpr ⟨l_y, z, hz_nar512, rfl⟩
  have hx_car : x ∈ Qv.swarmClosedTorusCarrier l_y :=
    s24cParTorusShell_sub_carrier Qv hLift l_y ⟨z, hz_nar512.1, rfl⟩
  have hx_img : x ∈ (Qv.Q.cornerChart l_y).chart.imgBall :=
    (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
      ⟨z, hz_ball4, rfl⟩
  have hInj4 := (Qv.Q.cornerChart l_y).chart.scaledEmbed_injOn (Qv.Q.cornerChart l_y).scale_four.le
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  have hpi := Real.pi_gt_three
  change x ∉ sub24Seal07AllDockObstacles sep
  rintro (((hStat | hK) | hCr) | hM1)
  · rcases hStat with (hS1 | hLoc) | hCol
    · rcases Set.mem_iUnion.mp hS1 with ⟨k, hk_mem⟩
      rw [S1.stage1_thickening_eq] at hk_mem
      rcases hk_mem with hBase | hTor
      · exact Set.disjoint_left.mp (hClear.1.1.2.2.2.2.1 k) hBase (Or.inr hx_ang)
      · rcases Set.mem_iUnion.mp hTor with ⟨j, hj_mem⟩
        have hk := hClear.1.1.2.2.2.1 k j
        have hkKind := hClear.1.1.2.2.1 k j
        cases hkind : S1.kind k j with
        | localFill V fill ht hlr hlot hloc hfor hsm =>
          rw [hkind] at hk
          exact Set.disjoint_left.mp hk.2 hj_mem (Or.inl (Or.inl (Or.inr hx_ang)))
        | parallelTorus m s a v hab hv hv' hA hB =>
          rw [hkind] at hk hkKind
          obtain ⟨N, _, hSub, hN⟩ := hk
          rcases hSub hj_mem with hNmem | hPmem
          · exact Set.disjoint_left.mp hN hNmem (Or.inl (Or.inl (Or.inr hx_ang)))
          · have hiss : S1.isParTorus k j := by
              unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus; rw [hkind]; trivial
            obtain ⟨hlab, _, hαeq, hρeq⟩ := S1.parTorus_eq_of_kind k j hkind hiss
            exact sub24Seal07_cornerPt_not_mem_parTorus_of_gap hCorner_pw hz_ball4
              hkKind.1 hkKind.2.1 hv hkKind.2.2.1 (fun hml => by
                have hAv := hAvoidPar k j hiss (hlab.trans hml)
                rw [hαeq, hρeq] at hAv
                rcases hAv with hlt | hgt
                · left
                  have hsin := Real.strictMonoOn_sin
                    ⟨by linarith, by linarith⟩
                    ⟨by linarith [hkKind.1, hkKind.2.2.1], by linarith [hkKind.2.1, hv]⟩ hlt
                  linarith
                · right
                  have hsin := Real.strictMonoOn_sin
                    ⟨by linarith [hkKind.1, hkKind.2.2.1], by linarith [hkKind.2.1, hkKind.2.2.1]⟩
                    ⟨by linarith, by linarith⟩ hgt
                  linarith) hPmem
    · rcases Set.mem_iUnion.mp hLoc with ⟨k, hk_loc⟩
      rcases Set.mem_iUnion.mp hk_loc with ⟨j, hj_loc⟩
      have hk := hClear.1.1.2.2.2.1 k j
      cases hkind : S1.kind k j with
      | parallelTorus => simp only [hkind] at hj_loc; exact hj_loc
      | localFill =>
        rw [hkind] at hk; simp only [hkind] at hj_loc
        exact Set.disjoint_left.mp hk.1 hj_loc (Or.inl (Or.inl (Or.inr hx_ang)))
    · obtain ⟨_, _, hAng_col⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull
      rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (hAng_col m) hm hx_ang
  · exact Set.disjoint_left.mp
      (Disjoint.union_left (Qv.Q.transverseSurface l_y).body.disjoint_K
        (Qv.Q.torusPuncture l_y).disjoint_K) hx_car hK
  · rcases Set.mem_iUnion.mp hCr with ⟨m, w_c, hw_c, hEq⟩
    have hwc4 : w_c ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelArchedCrescent_bounds hw_c).2.2.2.2.2.1)
    by_cases hml : m = l_y
    · subst hml
      have hzw := hInj4 hwc4 hz_ball4 hEq
      have hle := (v0ModelArchedCrescent_bounds hw_c).2.1
      rw [hzw] at hle; linarith
    · exact Set.disjoint_left.mp (hCorner_pw hml)
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨w_c, hwc4, rfl⟩) (hEq ▸ hx_img)
  · rcases Set.mem_iUnion.mp hM1 with ⟨m, hMA | hMB⟩
    · rcases hMA with ⟨u, huEq⟩
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global m).1
          ⟨u, hu_half, huEq⟩ hx_nar
      · have hu_ge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := le_of_not_gt hu_half
        have hcol : (sep.M_A1 m).disc.core u = (oc.toF3S2.clean.capA m).disc.core u :=
          sep.hMA1_collar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu_ge
        rw [hcol] at huEq
        by_cases hu_open : (u : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (m, false) l_y)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, huEq⟩ hx_car
        · have hu1 : ‖(u : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2)
              (le_of_not_gt fun h => hu_open (mem_ball_zero_iff.mpr h))
          by_cases hml : m = l_y
          · subst hml
            let pa : attachingRegion :=
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
            have hcore_eq : (oc.toF3S2.clean.capA m).disc.core u =
                (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianA.framing pa.1) := by
              change (oc.toF3S2.clean.capA m).disc.framing pa.1 = _
              rw [(oc.toF3S2.clean.capA m).disc.agrees_boundary pa,
                hLift.basisA_map_eq m pa, swarmModelMeridianA.agrees_boundary pa]
            rw [hcore_eq] at huEq
            have hm4 : swarmModelMeridianA.framing pa.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianA_framing_subset_ball2 ⟨pa.1, rfl⟩))
            have hzw := hInj4 hm4 hz_ball4 huEq
            have hgt1 : 1 < ‖euc4SndCLM z‖ := by
              have h0 := swarmModelMeridianA_snd_norm_gt_one pa.1
              rw [hzw] at h0; exact h0
            linarith
          · rcases hx_car with hB | hP
            · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_foreign_body m l_y hml)
                ((oc.toF3S2.clean.capA m).disc.range_core_subset ⟨u, huEq⟩) hB
            · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_punc m l_y)
                ((oc.toF3S2.clean.capA m).disc.range_core_subset ⟨u, huEq⟩) hP
    · have hSlab_elim : x ∉ (sep.M_B1 m).disc.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
        rintro ⟨p, ⟨hp_half, hp_w1⟩, hpEq⟩
        by_cases hml : m = l_y
        · subst hml
          rw [sep.validMB1.hCollar m p hp_half] at hpEq
          have hm4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
          have hzw := hInj4 hm4 hz_ball4 hpEq
          have h63 := SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp_w1
          rw [hzw] at h63; linarith
        · let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
            Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
          rw [sep.validMB1.hCollar m p hp_half, ← Qv.capB_matches_model_collar m p hp_half] at hpEq
          exact Set.disjoint_left.mp
            (Disjoint.union_left (Qv.cap_foreign_body_clear m l_y hml jB).symm
              (Qv.cap_puncture_clear m l_y jB).symm) hx_car ⟨p, hpEq⟩
      rcases hMB with (hNeck | hSlab) | hCore
      · rcases hNeck with ⟨u, hu, huEq⟩
        by_cases hml : m = l_y
        · subst hml
          have hm4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
            · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelStage_thickening_subset_ball2 hB))
            · rw [← hp, ← swarmModelPuncture.extMap_eq]
              exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)))
          have hzw := hInj4 hm4 hz_ball4 huEq
          have hneck := swarmBlendNeckShifted_core_norms (1 / 16) hu
          have hle := swarmR1_le_swarmR2 hu
          rw [hzw] at hneck; linarith [hneck.1, hneck.2]
        · have hx_m : x ∈ Qv.swarmClosedTorusCarrier m := by
            rw [← huEq]
            rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
            · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hB, rfl⟩
            · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
          have hBP : Disjoint (Qv.swarmClosedTorusCarrier l_y) (Qv.swarmClosedTorusCarrier m) :=
            Disjoint.union_left
              (Disjoint.union_right (Qv.Q.body_pw (Ne.symm hml))
                ((Qv.torusPuncture_foreign_clear m l_y hml).mono_right subset_union_left).symm)
              (Qv.torusPuncture_foreign_clear l_y m (Ne.symm hml))
          exact Set.disjoint_left.mp hBP hx_car hx_m
      · exact hSlab_elim hSlab
      · rcases hCore with ⟨u, huEq⟩
        by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
        · exact Set.disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global m).2
            ⟨u, hu_half, huEq⟩ hx_nar
        · exact hSlab_elim ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨le_of_not_gt hu_half, rfl⟩, huEq⟩

end SliceObstacleClearance

/-! ## Section 3: Per-Corner Stage-1 Floor & Simultaneous Pairwise-Disjoint 4D Empty-Band Wall Docks -/

section SimultaneousEmptyBandDocks

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Compact 4D real-wall dock parameter box `{|r_u - 1| ≤ δ_r, |w| ≤ 2, (n₀, n₁) ∈ ClosedD2}`. -/
def sub24Seal07Box (δ_r : ℝ) : Set Euc4 :=
  {z : Euc4 | |z 0 - 1| ≤ δ_r ∧ |z 1| ≤ 2 ∧ (WithLp.toLp 2 ![z 2, z 3] : Euc 2) ∈ ClosedD2}

/-- **Finiteness & Positive Lower Floor of Stage-1 `.parallelTorus` Offsets at Each Corner**:
Because `s2b_stage1_thickening_lf S1` is locally finite and `scaledEmbed '' closedBall 0 4` is
compact, only finitely many Stage-1 parallel-torus handles `(k, j)` land at any corner `l`, giving
a strictly positive floor `0 < α_min ≤ 1 / 200` below ALL Stage-1 parallel tori at `l`. -/
theorem sub24Seal07_exists_corner_minStage1Alpha
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z S1)
    (l : Qv.Q.S.κ) :
    ∃ α_min : ℝ, 0 < α_min ∧ α_min ≤ 1 / 200 ∧
      ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (h : S1.isParTorus k j),
        S1.parTorusLabel k j h = l → α_min ≤ S1.parTorusAlpha k j h := by
  classical
  let K_c : Set M := (Qv.Q.cornerChart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hKc_cpt : IsCompact K_c :=
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le)
  have hK_fin : {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_c).Nonempty}.Finite :=
    (s2b_stage1_thickening_lf S1).finite_nonempty_inter_compact hKc_cpt
  let S_par : Set (Σ k : Qv.Q.S.κ, Fin (S1.C k).g) :=
    {x | ∃ h : S1.isParTorus x.1 x.2, S1.parTorusLabel x.1 x.2 h = l}
  have hSpar_sub : S_par ⊆
      ⋃ k ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_c).Nonempty},
        (fun j : Fin (S1.C k).g => (⟨k, j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g)) '' Set.univ := by
    rintro ⟨k, j⟩ ⟨hpar, hlab⟩
    refine Set.mem_biUnion ?_ ⟨j, Set.mem_univ j, rfl⟩
    let p₀ : attachingRegion :=
      ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    cases hk : S1.kind k j with
    | localFill =>
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus m sgn a v ha hv hv' hA hB =>
      obtain ⟨hml, _, _, _⟩ := S1.parTorus_eq_of_kind k j hk hpar
      have hm_eq : m = l := hml.symm.trans hlab
      subst hm_eq
      let q := swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half ha) hv hv' p₀
      refine ⟨(S1.t k).torusMap j (torusBasisBMap p₀), ?_, ?_⟩
      · rw [S1.stage1_thickening_eq]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, torusBasisBMap p₀, torusBasisBMap_mem_model p₀, rfl⟩)
      · have hEq : (S1.t k).torusMap j (torusBasisBMap p₀) =
            (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q.1) := by
          rw [hB p₀, ((Qv.capSmooth m (extra05_capBIdx Qv m)).swarmParSubCap sgn
            (extra05E_abs_neg_eight_le_half ha) hv hv').disc.agrees_boundary p₀]
          change (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map q = _
          rw [hLift.basisB_map_eq m q, ← swarmModelMeridianB.agrees_boundary q]
        rw [hEq]
        exact ⟨swarmModelMeridianB.framing q.1,
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩)), rfl⟩
  have hSpar_fin : S_par.Finite :=
    (hK_fin.biUnion fun _ _ => Set.finite_univ.image _).subset hSpar_sub
  let F : Finset (Σ k : Qv.Q.S.κ, Fin (S1.C k).g) := hSpar_fin.toFinset
  let aOf : (Σ k : Qv.Q.S.κ, Fin (S1.C k).g) → ℝ := fun x =>
    if h : S1.isParTorus x.1 x.2 then S1.parTorusAlpha x.1 x.2 h else 1 / 200
  by_cases hne : F.Nonempty
  · let α_min : ℝ := min (1 / 200) (F.inf' hne aOf)
    refine ⟨α_min, lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr fun x hx => ?_),
      min_le_left _ _, fun k j h hlab => ?_⟩
    · obtain ⟨hpar, _⟩ := (hSpar_fin.mem_toFinset).mp hx
      have hpos : 0 < S1.parTorusAlpha x.1 x.2 hpar := (hClear.1.1.1 ⟨x.1, ⟨x.2, hpar⟩⟩).1
      simpa only [aOf, dite_eq_left hpar] using hpos
    · have hmem : (⟨k, j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ F :=
        (hSpar_fin.mem_toFinset).mpr ⟨h, hlab⟩
      have hle : F.inf' hne aOf ≤ aOf ⟨k, j⟩ := Finset.inf'_le aOf hmem
      have hmin : α_min ≤ aOf ⟨k, j⟩ := (min_le_right _ _).trans hle
      simpa only [aOf, dite_eq_left h] using hmin
  · refine ⟨1 / 200, by norm_num, le_rfl, fun k j h hlab => ?_⟩
    exfalso
    exact hne ⟨⟨k, j⟩, (hSpar_fin.mem_toFinset).mpr ⟨h, hlab⟩⟩

private lemma sub24Seal07_tube_box_of_slice
    {X : Type} [TopologicalSpace X]
    (F : ℝ × (ℝ × (ℝ × ℝ)) → X) {U : Set X} (hU : IsOpen U)
    (hF_cont : ContinuousOn F (Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.univ))
    (hSlice : ∀ w ∈ Set.Icc (-2 : ℝ) 2, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 → F (1, (w, v)) ∈ U) :
    ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < 1 / 4 ∧
      ∀ r_u ∈ Set.Icc (1 - δ_r) (1 + δ_r), ∀ w ∈ Set.Icc (-2 : ℝ) 2,
        ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 → F (r_u, (w, v)) ∈ U := by
  let S_dom : Set (ℝ × (ℝ × (ℝ × ℝ))) := Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.univ
  have hPre_open : IsOpen (S_dom ∩ F ⁻¹' U) :=
    hF_cont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) hU
  let D2 : Set (ℝ × ℝ) := {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1}
  have hD2_cpt : IsCompact D2 :=
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun v hv => by
        change v.1 ^ 2 + v.2 ^ 2 ≤ 1 at hv
        exact ⟨⟨by nlinarith [sq_nonneg v.2], by nlinarith [sq_nonneg v.2]⟩,
          ⟨by nlinarith [sq_nonneg v.1], by nlinarith [sq_nonneg v.1]⟩⟩)
  let K_sl : Set (ℝ × (ℝ × ℝ)) := Set.Icc (-2 : ℝ) 2 ×ˢ D2
  have hK_cpt : IsCompact K_sl := isCompact_Icc.prod hD2_cpt
  have hSub : ({(1 : ℝ)} : Set ℝ) ×ˢ K_sl ⊆ S_dom ∩ F ⁻¹' U := by
    rintro ⟨r_u, w, v⟩ ⟨hr1, hw, hv⟩
    rw [Set.mem_singleton_iff] at hr1; subst hr1
    exact ⟨⟨⟨by norm_num, by norm_num⟩, trivial⟩, hSlice w hw v hv⟩
  obtain ⟨V₁, V₂, hV₁_open, _, h1V₁, hKV₂, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton hK_cpt hPre_open hSub
  obtain ⟨ε, hε0, hBall⟩ := Metric.isOpen_iff.mp hV₁_open (1 : ℝ) (h1V₁ rfl)
  let δ_r : ℝ := min (ε / 2) (1 / 8)
  refine ⟨δ_r, lt_min (half_pos hε0) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun r_u hr w hw v hv => ?_⟩
  have hrV₁ : r_u ∈ V₁ := hBall (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ : δ_r ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hr.1, hr.2])
  exact (hProd (show (r_u, (w, v)) ∈ V₁ ×ˢ V₂ from ⟨hrV₁, hKV₂ (show (w, v) ∈ K_sl from ⟨hw, hv⟩)⟩)).2

/-- **Simultaneous Pairwise-Disjoint Empty-Band 4D Real-Wall Dock Boxes**:
Given ANY finite-per-corner crossing family `lab : J → Qv.Q.S.κ` (e.g., `S2BPuncIdx Sel`),
ANY per-corner donor floor `α_forb : Qv.Q.S.κ → ℝ` (`0 < α_forb l`), and ANY puncture-clear
angles `θ₀ : J → ℝ` (e.g., `fun _ => swarmParBeta + Real.pi`), constructs simultaneous
empty-band real-wall parameters `(α_dock, e_dock, δ_r)` whose closed 4D dock boxes
`B_dock p := swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) '' sub24Seal07Box (δ_r p)`
are:
1. **pairwise disjoint** across all `p ≠ q : J` (even when `lab p = lab q`!) and **locally finite**,
2. contained inside `(Qv.Q.cornerChart (lab p)).chart.imgBall`,
3. **100% disjoint from `sub24Seal07AllDockObstacles sep`** (hence EVERY `(S1.T k').stage.toThickened.thickening`,
   EVERY `.localFill`, EVERY own & foreign `outerCollar`, EVERY branch's own `basisB`,
   `stage3WhitneyObstacle`, `extra05E_crescentUnion`, `M_A1`, and `swarmRound2ExactDualCore`!),
4. **100% disjoint from EVERY lifted parallel torus with `a ≥ α_forb (lab p)`** (hence BOTH
   reserved donor banks `D` & `E` from `SwM1Donor_03`!), AND
5. satisfy the **exact full-width `v6StepDKbB Qv` membership iff** across all `ClosedD2`! -/
theorem sub24Seal07_exists_simultaneous_emptyBand_realWallDocks
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    {J : Type} (lab : J → Qv.Q.S.κ) (hFinLab : ∀ l, {p : J | lab p = l}.Finite)
    (α_forb : Qv.Q.S.κ → ℝ) (hαforb : ∀ l, 0 < α_forb l)
    (θ₀ : J → ℝ)
    (hθ₀ : ∀ p, (1 / 16 : ℝ) ≤ ‖rotAngle2D (θ₀ p) torusBaseE0 - rotAngle2D swarmParBeta torusBaseE0‖)
    (sgn_e : J → Bool) :
    ∃ (α_dock e_dock δ_r : J → ℝ),
      (∀ p, 0 < α_dock p ∧ α_dock p ≤ 1 / 200) ∧
      (∀ p, e_dock p = if sgn_e p then -(α_dock p / 2) else α_dock p / 2) ∧
      (∀ p, 0 < δ_r p ∧ δ_r p < 1 / 4) ∧
      let B_dock := fun p : J =>
        swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) ''
          sub24Seal07Box (δ_r p)
      Pairwise (fun p q : J => Disjoint (B_dock p) (B_dock q)) ∧
      LocallyFinite B_dock ∧
      (∀ p, B_dock p ⊆ (Qv.Q.cornerChart (lab p)).chart.imgBall) ∧
      (∀ p, Disjoint (B_dock p) (sub24Seal07AllDockObstacles sep)) ∧
      (∀ p m sgn a v, 0 < a → a ≤ 1 / 200 → ∀ (hv0 : 0 < v), v ≤ a / 8 →
        ∀ (ha16 : |a| ≤ 1 / 16) (hv32 : v ≤ 1 / 32),
        (m = lab p → α_forb m ≤ a) →
        Disjoint (B_dock p)
          ((SwarmV5.swarmLiftParTorus Qv hLift m sgn ha16 hv0 hv32).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p (r_u w : ℝ) (n : ClosedD2), |r_u - 1| ≤ δ_r p → |w| ≤ 2 →
        (swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p)
            (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∈ v6StepDKbB Qv ↔
          r_u = 1 ∧ w ^ 2 + Real.sin (Real.arcsin (-(8 * α_dock p))) ^ 2 ≤ 1)) := by
  classical
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  have hpi := Real.pi_gt_three
  -- Step 1: Per-corner Stage-1 floor and finite per-corner indexing into `ℕ`.
  choose α_min hαmin0 hαmin200 hαmin_le using fun l => sub24Seal07_exists_corner_minStage1Alpha hClear l
  let M_base : Qv.Q.S.κ → ℝ := fun l => min (min (α_min l) (α_forb l)) (1 / 200)
  have hM_pos (l : Qv.Q.S.κ) : 0 < M_base l :=
    lt_min (lt_min (hαmin0 l) (hαforb l)) (by norm_num)
  have hM_le200 (l : Qv.Q.S.κ) : M_base l ≤ 1 / 200 := min_le_right _ _
  have hM_leS1 (l : Qv.Q.S.κ) : M_base l ≤ α_min l := (min_le_left _ _).trans (min_le_left _ _)
  have hM_leF (l : Qv.Q.S.κ) : M_base l ≤ α_forb l := (min_le_left _ _).trans (min_le_right _ _)
  have hIdx_exists : ∀ l : Qv.Q.S.κ, ∃ f : {p : J // lab p = l} → ℕ, Function.Injective f := fun l => by
    have : Finite {p : J // lab p = l} := (hFinLab l).to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : J // lab p = l}
    exact ⟨fun x => (e x).val, Fin.val_injective.comp e.injective⟩
  choose fIdx hfIdx using hIdx_exists
  let idx : J → ℕ := fun p => fIdx (lab p) ⟨p, rfl⟩
  have hidx_inj : ∀ {p q : J}, lab p = lab q → idx p = idx q → p = q := by
    intro p q hlab hEq
    have h : ∀ {l₁ l₂ : Qv.Q.S.κ} (_hl : l₁ = l₂) (a : {x : J // lab x = l₁})
        (b : {x : J // lab x = l₂}), fIdx l₁ a = fIdx l₂ b → a.1 = b.1 := by
      rintro l _ rfl a b hab; exact congrArg Subtype.val (hfIdx l hab)
    exact h hlab ⟨p, rfl⟩ ⟨q, rfl⟩ hEq
  -- Step 2: Geometric empty-band offsets `α_dock p = M_base (lab p) / 2 ^ (idx p + 2)`.
  let α_dock : J → ℝ := fun p => M_base (lab p) / (2 : ℝ) ^ (idx p + 2)
  let e_dock : J → ℝ := fun p => if sgn_e p then -(α_dock p / 2) else α_dock p / 2
  have hpow_ge4 (p : J) : (4 : ℝ) ≤ (2 : ℝ) ^ (idx p + 2) := by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (idx p + 2) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    norm_num at h1; exact h1
  have hα_pos (p : J) : 0 < α_dock p := div_pos (hM_pos (lab p)) (by positivity)
  have hα_le_quarter (p : J) : α_dock p ≤ M_base (lab p) / 4 :=
    div_le_div_of_nonneg_left (hM_pos (lab p)).le (by norm_num) (hpow_ge4 p)
  have hα_le200 (p : J) : α_dock p ≤ 1 / 200 :=
    (hα_le_quarter p).trans (by linarith [hM_le200 (lab p)])
  have he_abs (p : J) : |e_dock p| ≤ α_dock p := by
    dsimp only [e_dock]
    cases sgn_e p <;> simp [abs_of_pos (half_pos (hα_pos p))] <;> linarith [hα_pos p]
  have hα_avoid_S1 (p : J) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (h : S1.isParTorus k j)
      (hlab : S1.parTorusLabel k j h = lab p) :
      (9 / 8 : ℝ) * α_dock p < S1.parTorusAlpha k j h - 2 * S1.parTorusRho k j h ∨
      S1.parTorusAlpha k j h + 2 * S1.parTorusRho k j h < (7 / 8 : ℝ) * α_dock p := by
    left
    have ha_ge : M_base (lab p) ≤ S1.parTorusAlpha k j h :=
      (hM_leS1 (lab p)).trans (hαmin_le (lab p) k j h hlab)
    have hρ8 : S1.parTorusRho k j h ≤ S1.parTorusAlpha k j h / 8 :=
      (hClear.1.1.1 ⟨k, ⟨j, h⟩⟩).2.2.1
    linarith [hα_le_quarter p, hM_pos (lab p)]
  -- Step 3: Per-crossing radial box thickness `δ_r p ∈ (0, 1/4)` staying inside open radial band `I_p`
  -- AND avoiding `sub24Seal07AllDockObstacles sep`.
  have hObs_cl : IsClosed (sub24Seal07AllDockObstacles sep) :=
    sub24Seal07_isClosed_allDockObstacles hFull sep
  have hBox_ex (p : J) :
      ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < 1 / 4 ∧
        ∀ z ∈ sub24Seal07Box δ_r,
          let zm := swCaseAAltRealWallModel (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) z
          zm ∈ Metric.ball (0 : Euc4) 4 ∧
          Real.sin ((3 / 4 : ℝ) * α_dock p) / 32 < ‖euc4FstCLM zm‖ - ‖euc4SndCLM zm‖ ∧
          ‖euc4FstCLM zm‖ - ‖euc4SndCLM zm‖ < Real.sin ((5 / 4 : ℝ) * α_dock p) / 32 ∧
          swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) z ∉
            sub24Seal07AllDockObstacles sep := by
    let θ := Real.arcsin (-(8 * α_dock p))
    let pack : ℝ × (ℝ × (ℝ × ℝ)) → Euc4 := fun t => WithLp.toLp 2 ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hpack_cont : Continuous pack :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_fst.comp continuous_snd
          · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
          · exact continuous_snd.comp (continuous_snd.comp continuous_snd))
    let Fm : ℝ × (ℝ × (ℝ × ℝ)) → Euc4 := fun t => swCaseAAltRealWallModel θ (θ₀ p) (e_dock p) (pack t)
    have hFm_cont : Continuous Fm :=
      (swCaseAAltRealWallModel_contDiff θ (θ₀ p) (e_dock p)).continuous.comp hpack_cont
    let Fc : ℝ × (ℝ × (ℝ × ℝ)) → M := fun t => (Qv.Q.cornerChart (lab p)).chart.scaledEmbed (Fm t)
    have hFc_cont : ContinuousOn Fc (Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.univ) :=
      ((Qv.Q.cornerChart (lab p)).chart.scaledEmbed_continuousOn
        (Qv.Q.cornerChart (lab p)).scale_four.le).comp hFm_cont.continuousOn
        (fun t ht => Metric.ball_subset_closedBall
          (swCaseAAltRealWallModel_mem_ball4 θ (θ₀ p) (e_dock p) (pack t) (by
            change |t.1| ≤ 3 / 2
            rw [abs_of_pos (by linarith [ht.1.1])]; exact ht.1.2.le)))
    let F : ℝ × (ℝ × (ℝ × ℝ)) → Euc4 × M := fun t => (Fm t, Fc t)
    let U_gap : Set Euc4 :=
      Metric.ball (0 : Euc4) 4 ∩
        {zm : Euc4 | Real.sin ((3 / 4 : ℝ) * α_dock p) / 32 < ‖euc4FstCLM zm‖ - ‖euc4SndCLM zm‖ ∧
          ‖euc4FstCLM zm‖ - ‖euc4SndCLM zm‖ < Real.sin ((5 / 4 : ℝ) * α_dock p) / 32}
    have hUgap_open : IsOpen U_gap :=
      Metric.isOpen_ball.inter
        ((isOpen_lt continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
          (isOpen_lt (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const))
    let U : Set (Euc4 × M) := U_gap ×ˢ (sub24Seal07AllDockObstacles sep)ᶜ
    have hU_open : IsOpen U := hUgap_open.prod hObs_cl.isOpen_compl
    have hSlice : ∀ w ∈ Set.Icc (-2 : ℝ) 2, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 → F (1, (w, v)) ∈ U := by
      intro w _ v hv
      have hv_ball : (WithLp.toLp 2 ![v.1, v.2] : Euc 2) ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![v.1, v.2] : Euc 2)‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![v.1, v.2] : Euc 2)]
      let n : ClosedD2 := ⟨WithLp.toLp 2 ![v.1, v.2], hv_ball⟩
      obtain ⟨hgl, hgh, _, _, hnar, _⟩ :=
        sub24Seal07_realWallModel_radialGap_and_angularReserve (w := w)
          (hα_pos p) (hα_le200 p) (he_abs p) (hθ₀ p) n
      have hsin_lo : Real.sin ((3 / 4 : ℝ) * α_dock p) < Real.sin ((7 / 8 : ℝ) * α_dock p) :=
        Real.strictMonoOn_sin ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩
          ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩ (by linarith [hα_pos p])
      have hsin_hi : Real.sin ((9 / 8 : ℝ) * α_dock p) < Real.sin ((5 / 4 : ℝ) * α_dock p) :=
        Real.strictMonoOn_sin ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩
          ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩ (by linarith [hα_pos p])
      have hpack_n : pack (1, (w, v)) = WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1] := by
        ext i; fin_cases i <;> rfl
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · dsimp only [F, Fm, θ]; rw [hpack_n]
        exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hnar.1)
      · dsimp only [F, Fm, θ]; rw [hpack_n]; linarith
      · dsimp only [F, Fm, θ]; rw [hpack_n]; linarith
      · dsimp only [F, Fc, Fm, θ]; rw [hpack_n]
        exact sub24Seal07_realWallChart_slice_avoids_all_obstacles hFull hClear hExtra
          (lab p) (hα_pos p) (hα_le200 p) (he_abs p) (hθ₀ p) (hα_avoid_S1 p) n
    obtain ⟨δ_r, hδ0, hδ14, hBox⟩ :=
      sub24Seal07_tube_box_of_slice F hU_open (hFm_cont.continuousOn.prodMk hFc_cont) hSlice
    refine ⟨δ_r, hδ0, hδ14, fun z hz => ?_⟩
    have hz_eq : pack (z 0, (z 1, (z 2, z 3))) = z := by
      ext i; fin_cases i <;> rfl
    have hr_mem : z 0 ∈ Set.Icc (1 - δ_r) (1 + δ_r) := by
      rcases abs_le.mp hz.1 with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have hw_mem : z 1 ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hz.2.1
    have hv_sq : z 2 ^ 2 + z 3 ^ 2 ≤ 1 := by
      have hn : ‖(WithLp.toLp 2 ![z 2, z 3] : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.2.2
      have hsq : ‖(WithLp.toLp 2 ![z 2, z 3] : Euc 2)‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2, z 3] : Euc 2)]
    rcases hBox (z 0) hr_mem (z 1) hw_mem (z 2, z 3) hv_sq with ⟨⟨hB4, hG1, hG2⟩, hObs⟩
    dsimp only [F, Fm, Fc] at hB4 hG1 hG2 hObs
    rw [hz_eq] at hB4 hG1 hG2 hObs
    exact ⟨hB4, hG1, hG2, hObs⟩
  choose δ_r hδ0 hδ14 hBox_prop using hBox_ex
  let B_dock : J → Set M := fun p =>
    swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) ''
      sub24Seal07Box (δ_r p)
  have hB_sub_img (p : J) : B_dock p ⊆ (Qv.Q.cornerChart (lab p)).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart (lab p)).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart (lab p)).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (hBox_prop p z hz).1, rfl⟩
  -- Step 4: Pairwise disjointness across ALL `p ≠ q : J` (via disjoint open bands `I_p`!).
  have hPw : Pairwise (fun p q : J => Disjoint (B_dock p) (B_dock q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro y ⟨zp, hzp, rfl⟩ ⟨zq, hzq, hEq⟩
    by_cases hlab : lab p = lab q
    · have hne_idx : idx p ≠ idx q := fun h => hpq (hidx_inj hlab h)
      have hpr := hBox_prop p zp hzp
      have hqr := hBox_prop q zq hzq
      have hzm_eq :
          swCaseAAltRealWallModel (Real.arcsin (-(8 * α_dock q))) (θ₀ q) (e_dock q) zq =
          swCaseAAltRealWallModel (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) zp := by
        have hEq' : (Qv.Q.cornerChart (lab p)).chart.scaledEmbed
              (swCaseAAltRealWallModel (Real.arcsin (-(8 * α_dock q))) (θ₀ q) (e_dock q) zq) =
            (Qv.Q.cornerChart (lab p)).chart.scaledEmbed
              (swCaseAAltRealWallModel (Real.arcsin (-(8 * α_dock p))) (θ₀ p) (e_dock p) zp) := by
          unfold swCaseAAltRealWallChart at hEq
          rw [← hlab] at hEq
          exact hEq
        exact (Qv.Q.cornerChart (lab p)).chart.scaledEmbed_injOn
          (Qv.Q.cornerChart (lab p)).scale_four.le
          (Metric.ball_subset_closedBall hqr.1) (Metric.ball_subset_closedBall hpr.1) hEq'
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have h2le : (2 : ℝ) ^ (idx p + 2) * 2 ≤ (2 : ℝ) ^ (idx q + 2) := by
          calc (2 : ℝ) ^ (idx p + 2) * 2 = (2 : ℝ) ^ (idx p + 3) := by rw [← pow_succ]
            _ ≤ (2 : ℝ) ^ (idx q + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hα_half : α_dock q ≤ α_dock p / 2 := by
          dsimp only [α_dock]; rw [← hlab, div_div]
          exact div_le_div_of_nonneg_left (hM_pos (lab p)).le (by positivity) h2le
        have hsin_lt : Real.sin ((5 / 4 : ℝ) * α_dock q) < Real.sin ((3 / 4 : ℝ) * α_dock p) :=
          Real.strictMonoOn_sin ⟨by linarith [hα_pos q], by linarith [hα_le200 q]⟩
            ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩ (by linarith [hα_pos p])
        rw [hzm_eq] at hqr
        linarith [hpr.2.1, hqr.2.2.1]
      · have h2le : (2 : ℝ) ^ (idx q + 2) * 2 ≤ (2 : ℝ) ^ (idx p + 2) := by
          calc (2 : ℝ) ^ (idx q + 2) * 2 = (2 : ℝ) ^ (idx q + 3) := by rw [← pow_succ]
            _ ≤ (2 : ℝ) ^ (idx p + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hα_half : α_dock p ≤ α_dock q / 2 := by
          dsimp only [α_dock]; rw [hlab, div_div]
          exact div_le_div_of_nonneg_left (hM_pos (lab q)).le (by positivity) h2le
        have hsin_lt : Real.sin ((5 / 4 : ℝ) * α_dock p) < Real.sin ((3 / 4 : ℝ) * α_dock q) :=
          Real.strictMonoOn_sin ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩
            ⟨by linarith [hα_pos q], by linarith [hα_le200 q]⟩ (by linarith [hα_pos q])
        rw [hzm_eq] at hqr
        linarith [hqr.2.1, hpr.2.2.1]
    · exact Set.disjoint_left.mp (hCorner_pw hlab)
        (hB_sub_img p ⟨zp, hzp, rfl⟩) (hEq ▸ hB_sub_img q ⟨zq, hzq, rfl⟩)
  -- Step 5: Local finiteness via `hFull.cornerChart_lf` + `hFinLab`.
  have hLF : LocallyFinite B_dock := fun x => by
    obtain ⟨U, hU, hfin⟩ := hFull.cornerChart_lf x
    refine ⟨U, hU, (hfin.biUnion fun l _ => hFinLab l).subset ?_⟩
    rintro p ⟨y, hyB, hyU⟩
    exact Set.mem_biUnion ⟨y, hB_sub_img p hyB, hyU⟩ rfl
  -- Step 6: Combine all 7 properties!
  refine ⟨α_dock, e_dock, δ_r, fun p => ⟨hα_pos p, hα_le200 p⟩, fun _ => rfl,
    fun p => ⟨hδ0 p, hδ14 p⟩, hPw, hLF, hB_sub_img, ?_, ?_, ?_⟩
  · intro p
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hbad
    exact (hBox_prop p z hz).2.2.2 hbad
  · intro p m sgn a v ha0 ha200 hv0 hv8 ha16 hv32 hforb
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hbad
    have hp := hBox_prop p z hz
    exact sub24Seal07_cornerPt_not_mem_parTorus_of_gap hCorner_pw
      (Metric.ball_subset_closedBall hp.1) ha0 ha200 hv0 hv8 (fun hml => by
        left
        have hage : M_base (lab p) ≤ a := (hM_leF (lab p)).trans (by rw [← hml]; exact hforb hml)
        have hlt : (5 / 4 : ℝ) * α_dock p < a - 2 * v := by
          linarith [hα_le_quarter p, hM_pos (lab p)]
        have hsin := Real.strictMonoOn_sin
          ⟨by linarith [hα_pos p], by linarith [hα_le200 p]⟩
          ⟨by linarith, by linarith⟩ hlt
        linarith [hp.2.2.1]) hbad
  · intro p r_u w n hr hw
    have hθ_abs : |Real.arcsin (-(8 * α_dock p))| ≤ 3 / 4 := by
      have hsinθ : Real.sin (Real.arcsin (-(8 * α_dock p))) = -(8 * α_dock p) :=
        Real.sin_arcsin (by linarith [hα_pos p, hα_le200 p]) (by linarith [hα_pos p, hα_le200 p])
      have hmem : Real.arcsin (-(8 * α_dock p)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hsin34 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)
      apply abs_le.mpr; constructor
      · by_contra! h
        have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ h
        rw [Real.sin_neg, hsinθ] at ht; linarith [hα_le200 p]
      · by_contra! h
        have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem h
        rw [hsinθ] at ht; linarith [hα_pos p]
    have hr_pos : 0 < r_u := by linarith [(abs_le.mp hr).1, hδ14 p]
    have hr_le : r_u ≤ 3 / 2 := by linarith [(abs_le.mp hr).2, hδ14 p]
    exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (lab p)
      hθ_abs ((he_abs p).trans ((hα_le200 p).trans (by norm_num))) hr_pos hr_le hw n

end SimultaneousEmptyBandDocks

#print axioms sub24Seal07_antipodalAngle_clear
#print axioms sub24Seal07_realWallModel_radialGap_and_angularReserve
#print axioms sub24Seal07_realWallChart_slice_avoids_all_obstacles
#print axioms sub24Seal07_exists_corner_minStage1Alpha
#print axioms sub24Seal07_exists_simultaneous_emptyBand_realWallDocks

end Poincare4DModern.Core
