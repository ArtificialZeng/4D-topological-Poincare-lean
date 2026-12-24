/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Guided-Arc Tube Chart & Zero-ODE Two-Patch Real-Wall Finger Docking (`SwV3BGlue_04`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04_GuidedArcTubeChart4D`)

Compact top-level bridge importing compiled `SwV3BGlue_04A` (guided-tube rigid-box slide, `SwAlphaBody_05`
actual partner-cap guided slide, zero-ODE planar `SO(4)` rotation) and compiled `Sub24Seal_06`
(`sub24Seal06_realWallChart_regular_embedding`), and delivering:
- **`swV3BGlue04_realWallModel_shift_n1`**: exact algebraic `n₁`-shift identity `n₁ ↦ c_n + n₁` in
  `swCaseAAltRealWallModel`.
- **`swV3BGlue04Ramp`**: smooth symmetric cutoff equal to `1` on `|x| ≤ 1/8`, linear `1/2 ∓ (4/3)*(x ∓ 1/2)`
  on `±[3/16, 13/16]`, `0` on `|x| ≥ 7/8`, hitting `1/2` strictly at `x = ±1/2`.
- **`swV3BGlue04_realWall_twoPatch_finger_diffeo`**: compactly-supported global `SmoothDiffeo4D M` inside
  `swCaseAAltRealWallChart Qv l_y θ_y θ₀ e` (compatible verbatim with `GPT-V3B-39` / `SwRootWire_06` half-offset
  `θ_y = arcsin(-4 α), 0 < |e| ≤ α`!) pushing a wall-free flat 2-disc `{r_u = 1 - η}` across `{r_u = 1}`
  so that its ENTIRE `v6StepDKbB Qv` intersection lies in two disjoint round balls
  `closedBall ![0, ±1/2] (5/16)` with exact linear (`Convex ℝ`) `swCaseAAltRealWallChart (θ_y ± e/2)` 2D cores
  and 100% `v6StepDKbB`-free exterior & flanks!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Exact `n₁`-Shift Algebraic Identity**: shifting `n₁ ↦ c_n + n₁` in `swCaseAAltRealWallModel θ θ₀ e`
is IDENTICALLY equal to `swCaseAAltRealWallModel (θ + e * c_n) θ₀ e` with `w` rescaled by `cos (θ + e * c_n) / cos θ`. -/
theorem swV3BGlue04_realWallModel_shift_n1
    {θ θ₀ e c_n r_u w n₀ n₁ : ℝ} (hθ : |θ| < Real.pi / 2) (hθ' : |θ + e * c_n| < Real.pi / 2) :
    swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀, c_n + n₁]) =
      swCaseAAltRealWallModel (θ + e * c_n) θ₀ e
        (WithLp.toLp 2 ![r_u, w * (Real.cos (θ + e * c_n) / Real.cos θ), n₀, n₁]) := by
  have hc1 : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)).ne'
  have hc2 : Real.cos (θ + e * c_n) ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ')).ne'
  unfold swCaseAAltRealWallModel
  dsimp only
  congr 1; congr 1; apply Prod.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val]
  · ext i; fin_cases i
    · change w * (Real.cos (θ + e * (c_n + n₁)) / Real.cos θ) =
        w * (Real.cos (θ + e * c_n) / Real.cos θ) * (Real.cos (θ + e * c_n + e * n₁) / Real.cos (θ + e * c_n))
      have harg : θ + e * (c_n + n₁) = θ + e * c_n + e * n₁ := by ring
      rw [harg]; field_simp [hc1, hc2]
    · change Real.sin (θ + e * (c_n + n₁)) = Real.sin (θ + e * c_n + e * n₁)
      congr 1; ring

/-- Smooth symmetric ramp equal to `1` on `|x| ≤ 1/8`, linear `1/2 ∓ (4/3)*(x ∓ 1/2)` on `±[3/16, 13/16]`,
`0` on `|x| ≥ 7/8`, and hitting `1/2` strictly at `x = ±1/2`. -/
def swV3BGlue04RampPos (x : ℝ) : ℝ :=
  let b₁ := Real.smoothTransition ((x - 1 / 8) / (1 / 16))
  let b₂ := Real.smoothTransition ((x - 13 / 16) / (1 / 16))
  (1 - b₂) * ((1 - b₁) + b₁ * (1 / 2 - (4 / 3) * (x - 1 / 2)))

def swV3BGlue04Ramp (x : ℝ) : ℝ :=
  swV3BGlue04RampPos x * swV3BGlue04RampPos (-x)

private lemma swV3BGlue04RampPos_contDiff : ContDiff ℝ ∞ swV3BGlue04RampPos := by
  unfold swV3BGlue04RampPos
  have hb₁ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition ((x - 1 / 8) / (1 / 16))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hb₂ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition ((x - 13 / 16) / (1 / 16))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hL : ContDiff ℝ ∞ (fun x : ℝ => (1 / 2 : ℝ) - (4 / 3) * (x - 1 / 2)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (contDiff_const.sub hb₂).mul ((contDiff_const.sub hb₁).add (hb₁.mul hL))

lemma swV3BGlue04Ramp_contDiff : ContDiff ℝ ∞ swV3BGlue04Ramp :=
  swV3BGlue04RampPos_contDiff.mul (swV3BGlue04RampPos_contDiff.comp contDiff_neg)

private lemma swV3BGlue04RampPos_eq_one {x : ℝ} (hx : x ≤ 1 / 8) : swV3BGlue04RampPos x = 1 := by
  unfold swV3BGlue04RampPos; dsimp only
  have h1 : Real.smoothTransition ((x - 1 / 8) / (1 / 16)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition ((x - 13 / 16) / (1 / 16)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h1, h2]; ring

private lemma swV3BGlue04RampPos_eq_lin {x : ℝ} (h1 : 3 / 16 ≤ x) (h2 : x ≤ 13 / 16) :
    swV3BGlue04RampPos x = 1 / 2 - (4 / 3) * (x - 1 / 2) := by
  unfold swV3BGlue04RampPos; dsimp only
  have hb1 : Real.smoothTransition ((x - 1 / 8) / (1 / 16)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hb2 : Real.smoothTransition ((x - 13 / 16) / (1 / 16)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hb1, hb2]; ring

private lemma swV3BGlue04RampPos_eq_zero {x : ℝ} (hx : 7 / 8 ≤ x) : swV3BGlue04RampPos x = 0 := by
  unfold swV3BGlue04RampPos; dsimp only
  have hb2 : Real.smoothTransition ((x - 13 / 16) / (1 / 16)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hb2]; ring

private lemma swV3BGlue04RampPos_bounds (x : ℝ) : 0 ≤ swV3BGlue04RampPos x ∧ swV3BGlue04RampPos x ≤ 1 := by
  by_cases h1 : x ≤ 1 / 8
  · rw [swV3BGlue04RampPos_eq_one h1]; norm_num
  · by_cases h2 : 7 / 8 ≤ x
    · rw [swV3BGlue04RampPos_eq_zero h2]; norm_num
    · push Not at h1 h2
      unfold swV3BGlue04RampPos; dsimp only
      have hb10 := Real.smoothTransition.nonneg ((x - 1 / 8) / (1 / 16))
      have hb11 := Real.smoothTransition.le_one ((x - 1 / 8) / (1 / 16))
      have hb20 := Real.smoothTransition.nonneg ((x - 13 / 16) / (1 / 16))
      have hb21 := Real.smoothTransition.le_one ((x - 13 / 16) / (1 / 16))
      have hL0 : 0 ≤ 1 / 2 - (4 / 3 : ℝ) * (x - 1 / 2) := by linarith
      have hL1 : 1 / 2 - (4 / 3 : ℝ) * (x - 1 / 2) ≤ 1 := by linarith
      have hmid0 : 0 ≤ (1 - Real.smoothTransition ((x - 1 / 8) / (1 / 16))) +
          Real.smoothTransition ((x - 1 / 8) / (1 / 16)) * (1 / 2 - (4 / 3) * (x - 1 / 2)) := by nlinarith
      have hmid1 : (1 - Real.smoothTransition ((x - 1 / 8) / (1 / 16))) +
          Real.smoothTransition ((x - 1 / 8) / (1 / 16)) * (1 / 2 - (4 / 3) * (x - 1 / 2)) ≤ 1 := by nlinarith
      exact ⟨mul_nonneg (by linarith) hmid0, by nlinarith⟩

lemma swV3BGlue04Ramp_bounds (x : ℝ) : 0 ≤ swV3BGlue04Ramp x ∧ swV3BGlue04Ramp x ≤ 1 := by
  unfold swV3BGlue04Ramp
  have h1 := swV3BGlue04RampPos_bounds x
  have h2 := swV3BGlue04RampPos_bounds (-x)
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

lemma swV3BGlue04Ramp_eq_zero {x : ℝ} (hx : 7 / 8 ≤ |x|) : swV3BGlue04Ramp x = 0 := by
  unfold swV3BGlue04Ramp
  rcases le_abs.mp hx with h | h
  · rw [swV3BGlue04RampPos_eq_zero h, zero_mul]
  · have hneg : swV3BGlue04RampPos (-x) = 0 := swV3BGlue04RampPos_eq_zero (by linarith)
    rw [hneg, mul_zero]

lemma swV3BGlue04Ramp_eq_pos_lin {x : ℝ} (h1 : 3 / 16 ≤ x) (h2 : x ≤ 13 / 16) :
    swV3BGlue04Ramp x = 1 / 2 - (4 / 3) * (x - 1 / 2) := by
  unfold swV3BGlue04Ramp
  have hneg : swV3BGlue04RampPos (-x) = 1 := swV3BGlue04RampPos_eq_one (by linarith)
  rw [swV3BGlue04RampPos_eq_lin h1 h2, hneg, mul_one]

lemma swV3BGlue04Ramp_eq_neg_lin {x : ℝ} (h1 : -(13 / 16) ≤ x) (h2 : x ≤ -(3 / 16)) :
    swV3BGlue04Ramp x = 1 / 2 + (4 / 3) * (x + 1 / 2) := by
  unfold swV3BGlue04Ramp
  have hpos : swV3BGlue04RampPos x = 1 := swV3BGlue04RampPos_eq_one (by linarith)
  have hneg : swV3BGlue04RampPos (-x) = 1 / 2 - (4 / 3) * (-x - 1 / 2) :=
    swV3BGlue04RampPos_eq_lin (by linarith) (by linarith)
  rw [hpos, one_mul, hneg]; ring

lemma swV3BGlue04Ramp_eq_half_iff (x : ℝ) : swV3BGlue04Ramp x = 1 / 2 ↔ x = 1 / 2 ∨ x = -(1 / 2) := by
  constructor
  · intro h
    have hhalf_pos (y : ℝ) (hy0 : 0 ≤ y) (hpy : swV3BGlue04RampPos y = 1 / 2) : y = 1 / 2 := by
      by_cases h1 : y < 3 / 16
      · exfalso
        have hb2 : Real.smoothTransition ((y - 13 / 16) / (1 / 16)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        have hb10 := Real.smoothTransition.nonneg ((y - 1 / 8) / (1 / 16))
        have hb11 := Real.smoothTransition.le_one ((y - 1 / 8) / (1 / 16))
        have hL : (11 / 12 : ℝ) < 1 / 2 - (4 / 3) * (y - 1 / 2) := by linarith
        unfold swV3BGlue04RampPos at hpy; dsimp only at hpy; rw [hb2] at hpy; nlinarith
      · by_cases h2 : y ≤ 13 / 16
        · rw [swV3BGlue04RampPos_eq_lin (not_lt.mp h1) h2] at hpy; linarith
        · exfalso
          have hb1 : Real.smoothTransition ((y - 1 / 8) / (1 / 16)) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith)
          have hb20 := Real.smoothTransition.nonneg ((y - 13 / 16) / (1 / 16))
          have hb21 := Real.smoothTransition.le_one ((y - 13 / 16) / (1 / 16))
          have hL : 1 / 2 - (4 / 3 : ℝ) * (y - 1 / 2) < 1 / 12 := by linarith
          unfold swV3BGlue04RampPos at hpy; dsimp only at hpy; rw [hb1] at hpy
          by_cases h3 : 7 / 8 ≤ y
          · have hb2_1 : Real.smoothTransition ((y - 13 / 16) / (1 / 16)) = 1 :=
              Real.smoothTransition.one_of_one_le (by linarith)
            rw [hb2_1] at hpy; norm_num at hpy
          · have hL0 : 0 ≤ 1 / 2 - (4 / 3 : ℝ) * (y - 1 / 2) := by linarith
            nlinarith
    rcases le_total 0 x with hx | hx
    · left; unfold swV3BGlue04Ramp at h
      have hneg : swV3BGlue04RampPos (-x) = 1 := swV3BGlue04RampPos_eq_one (by linarith)
      rw [hneg, mul_one] at h
      exact hhalf_pos x hx h
    · right; unfold swV3BGlue04Ramp at h
      have hpos : swV3BGlue04RampPos x = 1 := swV3BGlue04RampPos_eq_one (by linarith)
      rw [hpos, one_mul] at h
      linarith [hhalf_pos (-x) (by linarith) h]
  · rintro (rfl | rfl)
    · rw [swV3BGlue04Ramp_eq_pos_lin (by norm_num) (by norm_num)]; norm_num
    · rw [swV3BGlue04Ramp_eq_neg_lin (by norm_num) (by norm_num)]; norm_num

private def swV3BGlue04Swap03 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 3, z 1, z 2, z 0]
      invFun := fun z => WithLp.toLp 2 ![z 3, z 1, z 2, z 0]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  contDiff_toFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)
  contDiff_invFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)

/-- **Zero-ODE Two-Patch Signed-Wall Finger Diffeomorphism (`swV3BGlue04_realWall_twoPatch_finger_diffeo`)**:
Inside `swCaseAAltRealWallChart Qv l_y θ_y θ₀ e` (`|θ_y| ≤ 5/8`, `e ≠ 0`, `|e| ≤ 1/4`, `0 < η ≤ 1/6`), builds a
compactly-supported global `SmoothDiffeo4D M` `Φ_finger` supported inside `swCaseAAltRealWallChart ... '' B_finger`
pushing the wall-free flat 2-disc `u ↦ swCaseAAltRealWallChart Qv l_y θ_y θ₀ e ![1 - η, 4 * u 0, 0, u 1]`
across `{r_u = 1}` so that:
1. On `closedBall ![0, 1/2] (5/16)`, it equals `swCaseAAltRealWallChart Qv l_y (θ_y + e/2) θ₀ e ![ru_+, w_+, 0, 0]`
   with linear (`Convex ℝ`) wall footprint and `|θ_y + e/2| ≤ 3/4, 0 < ru_+ ≤ 3/2, |w_+| ≤ 2`;
2. On `closedBall ![0, -1/2] (5/16)`, it equals `swCaseAAltRealWallChart Qv l_y (θ_y - e/2) θ₀ e ![ru_-, w_-, 0, 0]`
   with linear (`Convex ℝ`) wall footprint and `|θ_y - e/2| ≤ 3/4, 0 < ru_- ≤ 3/2, |w_-| ≤ 2`;
3. For ALL `u` outside both closed balls (`|4 * u 0| < 2, |u 1| < 1`), the pushed point is **100% disjoint from `v6StepDKbB Qv`**! -/
theorem swV3BGlue04_realWall_twoPatch_finger_diffeo
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_c : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_c) K ι}
    (Qv : P1APreparedStage3Output_v5 η_c P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ_y θ₀ e η : ℝ}
    (hθy : |θ_y| ≤ 5 / 8) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4) (hη0 : 0 < η) (hη1 : η ≤ 1 / 6) :
    let F_wall := swCaseAAltRealWallChart Qv l_y θ_y θ₀ e
    let B_finger : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (1 - 2 * η) (1 + 2 * η) ∧ |z 1| < 7 / 4 ∧ |z 2| < 1 / 2 ∧ |z 3| < 15 / 16}
    let cP : Euc 2 := WithLp.toLp 2 ![0, 1 / 2]
    let cM : Euc 2 := WithLp.toLp 2 ![0, -(1 / 2)]
    let θP : ℝ := θ_y + e / 2
    let θM : ℝ := θ_y - e / 2
    let ruP : Euc 2 → ℝ := fun u => 1 - (8 * η / 3) * (u 1 - 1 / 2)
    let ruM : Euc 2 → ℝ := fun u => 1 + (8 * η / 3) * (u 1 + 1 / 2)
    let wP : Euc 2 → ℝ := fun u => (4 * u 0) * (Real.cos θP / Real.cos θ_y)
    let wM : Euc 2 → ℝ := fun u => (4 * u 0) * (Real.cos θM / Real.cos θ_y)
    ∃ Φ_finger : SmoothDiffeo4D M,
      (∀ x : M, x ∉ F_wall '' B_finger → Φ_finger x = x) ∧
      |θP| ≤ 3 / 4 ∧ |θM| ≤ 3 / 4 ∧
      (∀ u ∈ closedBall cP (5 / 16), 0 < ruP u ∧ ruP u ≤ 3 / 2 ∧ |wP u| ≤ 2 ∧
        Φ_finger (F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])) =
          swCaseAAltRealWallChart Qv l_y θP θ₀ e (WithLp.toLp 2 ![ruP u, wP u, 0, 0])) ∧
      (∀ u ∈ closedBall cM (5 / 16), 0 < ruM u ∧ ruM u ≤ 3 / 2 ∧ |wM u| ≤ 2 ∧
        Φ_finger (F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])) =
          swCaseAAltRealWallChart Qv l_y θM θ₀ e (WithLp.toLp 2 ![ruM u, wM u, 0, 0])) ∧
      Convex ℝ {u : Euc 2 | u ∈ closedBall cP (5 / 16) ∧ ruP u = 1 ∧ wP u ^ 2 + Real.sin θP ^ 2 ≤ 1} ∧
      Convex ℝ {u : Euc 2 | u ∈ closedBall cM (5 / 16) ∧ ruM u = 1 ∧ wM u ^ 2 + Real.sin θM ^ 2 ≤ 1} ∧
      (∀ u : Euc 2, |4 * u 0| < 2 → |u 1| < 1 →
        u ∉ closedBall cP (5 / 16) → u ∉ closedBall cM (5 / 16) →
        Φ_finger (F_wall (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1])) ∉ v6StepDKbB Qv) := by
  intro F_wall B_finger cP cM θP θM ruP ruM wP wM
  have hpi := Real.pi_gt_three
  have hθy34 : |θ_y| ≤ 3 / 4 := by linarith
  have hθP_le : |θP| ≤ 3 / 4 := by
    have : |e / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact (abs_add_le θ_y (e / 2)).trans (by linarith)
  have hθM_le : |θM| ≤ 3 / 4 := by
    have : |e / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact (abs_sub θ_y (e / 2)).trans (by linarith)
  have hcosθy : (3 / 4 : ℝ) < Real.cos θ_y := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_y)
    have h2 : θ_y ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ_y]
    linarith
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hη2 : (0 : ℝ) < η / 2 := half_pos hη0
  have hη6 : (0 : ℝ) < η / 6 := by linarith
  -- Step 1: `g_push` pushes `r_u` by `2 * η * χ_w(w) * χ_n0(n₀) * swV3BGlue04Ramp(n₁)`.
  let bru : ℝ → ℝ := swV3BGlue04Bump1D (1 - 3 * η / 2) (1 + 3 * η / 2) (η / 2)
  let bw : ℝ → ℝ := swV3BGlue04Bump1D (-(5 / 4)) (5 / 4) (1 / 2)
  let bn0 : ℝ → ℝ := swV3BGlue04Bump1D (-(1 / 4)) (1 / 4) (1 / 4)
  let A_push : Euc4 → ℝ := fun z => bw (z 1) * bn0 (z 2) * swV3BGlue04Ramp (z 3)
  have hAp_cd : ContDiff ℝ ∞ A_push :=
    (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1)).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2))).mul (swV3BGlue04Ramp_contDiff.comp (hproj 3))
  have hAp_bd : ∀ z : Euc4, 0 ≤ A_push z ∧ A_push z ≤ 1 := fun z => by
    have h1 := swV3BGlue04Bump1D_bounds (-(5 / 4)) (5 / 4) (1 / 2) (z 1)
    have h2 := swV3BGlue04Bump1D_bounds (-(1 / 4)) (1 / 4) (1 / 4) (z 2)
    have h3 := swV3BGlue04Ramp_bounds (z 3)
    dsimp only [A_push]; exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1, by nlinarith [mul_nonneg h1.1 h2.1]⟩
  obtain ⟨g_push, _, hgp_fix, _, hgp_plat⟩ := swV3BGlue04_coord0_iterShift_diffeo
    (bx := bru) (a := 1 - 2 * η) (b := 1 + 2 * η) (by linarith)
    (swV3BGlue04Bump1D_contDiff _ _ _) (swV3BGlue04Bump1D_bounds _ _ _)
    (fun t ht => swV3BGlue04Bump1D_eq_zero hη2 (by rcases ht with h | h <;> [left; right] <;> linarith))
    hAp_cd (fun z => by rw [abs_of_nonneg (hAp_bd z).1]; exact (hAp_bd z).2)
    (fun z₁ z₂ h1 h2 h3 => by simp [A_push, h1, h2, h3]) (2 * η)
  -- Step 2: `g_flatP` & `g_flatM` flatten `n₁` onto `±1/2` while preserving `(r_u, w, n₀)` identically!
  let brf : ℝ → ℝ := swV3BGlue04Bump1D (1 - 5 * η / 6) (1 + 5 * η / 6) (η / 6)
  let bwf : ℝ → ℝ := swV3BGlue04Bump1D (-(5 / 4)) (5 / 4) (1 / 4)
  let A_f : Euc4 → ℝ := fun z => ((z 3 - 1) / η) * brf (z 3) * bwf (z 1) * bn0 (z 2)
  have hAf_cd : ContDiff ℝ ∞ A_f :=
    ((((((hproj 3).sub contDiff_const).div_const η).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 3))).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1))).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2)))
  have hAf_bd : ∀ z : Euc4, |A_f z| ≤ 1 := fun z => by
    by_cases hr : |z 3 - 1| ≤ η
    · have hfrac : |(z 3 - 1) / η| ≤ 1 := by rw [abs_div, abs_of_pos hη0, div_le_one hη0]; exact hr
      have h1 := swV3BGlue04Bump1D_bounds (1 - 5 * η / 6) (1 + 5 * η / 6) (η / 6) (z 3)
      have h2 := swV3BGlue04Bump1D_bounds (-(5 / 4)) (5 / 4) (1 / 4) (z 1)
      have h3 := swV3BGlue04Bump1D_bounds (-(1 / 4)) (1 / 4) (1 / 4) (z 2)
      dsimp only [A_f]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1, abs_of_nonneg h3.1]
      have h12 : |(z 3 - 1) / η| * brf (z 3) ≤ 1 := by dsimp [brf]; nlinarith [abs_nonneg ((z 3 - 1) / η)]
      have h123 : |(z 3 - 1) / η| * brf (z 3) * bwf (z 1) ≤ 1 := by
        dsimp [brf, bwf]; nlinarith [mul_nonneg (abs_nonneg ((z 3 - 1) / η)) h1.1]
      dsimp [brf, bwf, bn0]; nlinarith [mul_nonneg (mul_nonneg (abs_nonneg ((z 3 - 1) / η)) h1.1) h2.1]
    · push Not at hr
      have hbr0 : brf (z 3) = 0 := swV3BGlue04Bump1D_eq_zero hη6
        (by rcases lt_abs.mp hr with h | h <;> [right; left] <;> linarith)
      simp [A_f, hbr0]
  let bnP : ℝ → ℝ := swV3BGlue04Bump1D (3 / 16) (13 / 16) (1 / 16)
  let bnM : ℝ → ℝ := swV3BGlue04Bump1D (-(13 / 16)) (-(3 / 16)) (1 / 16)
  obtain ⟨gP0, hP0_keep, hP0_fix, _, hP0_plat⟩ := swV3BGlue04_coord0_iterShift_diffeo
    (bx := bnP) (a := 1 / 8) (b := 7 / 8) (by norm_num)
    (swV3BGlue04Bump1D_contDiff _ _ _) (swV3BGlue04Bump1D_bounds _ _ _)
    (fun t ht => swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases ht with h | h <;> [left; right] <;> linarith))
    hAf_cd hAf_bd (fun z₁ z₂ h1 h2 h3 => by simp [A_f, h1, h2, h3]) (3 / 8)
  obtain ⟨gM0, hM0_keep, hM0_fix, _, hM0_plat⟩ := swV3BGlue04_coord0_iterShift_diffeo
    (bx := bnM) (a := -(7 / 8)) (b := -(1 / 8)) (by norm_num)
    (swV3BGlue04Bump1D_contDiff _ _ _) (swV3BGlue04Bump1D_bounds _ _ _)
    (fun t ht => swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases ht with h | h <;> [left; right] <;> linarith))
    hAf_cd hAf_bd (fun z₁ z₂ h1 h2 h3 => by simp [A_f, h1, h2, h3]) (-(3 / 8))
  let g_flatP : SmoothEucDiffeo 4 := (swV3BGlue04Swap03.trans gP0).trans swV3BGlue04Swap03
  let g_flatM : SmoothEucDiffeo 4 := (swV3BGlue04Swap03.trans gM0).trans swV3BGlue04Swap03
  let g_finger : SmoothEucDiffeo 4 := (g_push.trans g_flatP).trans g_flatM
  have hflatP_keep (z : Euc4) : (g_flatP.toEquiv z) 0 = z 0 ∧ (g_flatP.toEquiv z) 1 = z 1 ∧ (g_flatP.toEquiv z) 2 = z 2 := by
    have hk := hP0_keep (swV3BGlue04Swap03.toEquiv z)
    exact ⟨hk.2.2, hk.1, hk.2.1⟩
  have hflatM_keep (z : Euc4) : (g_flatM.toEquiv z) 0 = z 0 ∧ (g_flatM.toEquiv z) 1 = z 1 ∧ (g_flatM.toEquiv z) 2 = z 2 := by
    have hk := hM0_keep (swV3BGlue04Swap03.toEquiv z)
    exact ⟨hk.2.2, hk.1, hk.2.1⟩
  have hgf_id : ∀ z : Euc4, z ∉ B_finger → g_finger.toEquiv z = z := fun z hz => by
    have hcase : ¬ (z 0 ∈ Set.Ioo (1 - 2 * η) (1 + 2 * η)) ∨ 7 / 4 ≤ |z 1| ∨ 1 / 2 ≤ |z 2| ∨ 15 / 16 ≤ |z 3| := by
      by_contra hall; push Not at hall; exact hz hall
    have hp_id : g_push.toEquiv z = z := hgp_fix z (by
      rcases hcase with h0 | h1 | h2 | h3
      · left; simp only [Set.mem_Ioo, not_and_or, not_lt] at h0
        exact swV3BGlue04Bump1D_eq_zero hη2 (by rcases h0 with h | h <;> [left; right] <;> linarith)
      · right; have : bw (z 1) = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith)
        simp [A_push, this]
      · right; have : bn0 (z 2) = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h2 with h | h <;> [right; left] <;> linarith)
        simp [A_push, this]
      · right
        have hrmp : swV3BGlue04Ramp (z 3) = 0 := swV3BGlue04Ramp_eq_zero (by linarith)
        simp [A_push, hrmp])
    have hAf_zero (h : ¬ (z 0 ∈ Set.Ioo (1 - 2 * η) (1 + 2 * η)) ∨ 7 / 4 ≤ |z 1| ∨ 1 / 2 ≤ |z 2|) :
        A_f (swV3BGlue04Swap03.toEquiv z) = 0 := by
      rcases h with h0 | h1 | h2
      · simp only [Set.mem_Ioo, not_and_or, not_lt] at h0
        have : brf (z 0) = 0 := swV3BGlue04Bump1D_eq_zero hη6
          (by rcases h0 with h | h <;> [left; right] <;> linarith)
        simp [A_f, swV3BGlue04Swap03, this]
      · have : bwf (z 1) = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith)
        simp [A_f, swV3BGlue04Swap03, this]
      · have : bn0 (z 2) = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num)
          (by rcases le_abs.mp h2 with h | h <;> [right; left] <;> linarith)
        simp [A_f, swV3BGlue04Swap03, this]
    have hfP_id : g_flatP.toEquiv z = z := by
      change swV3BGlue04Swap03.toEquiv (gP0.toEquiv (swV3BGlue04Swap03.toEquiv z)) = z
      have h1 : gP0.toEquiv (swV3BGlue04Swap03.toEquiv z) = swV3BGlue04Swap03.toEquiv z := hP0_fix _ (by
        rcases hcase with h0 | h1 | h2 | h3
        · exact Or.inr (hAf_zero (Or.inl h0))
        · exact Or.inr (hAf_zero (Or.inr (Or.inl h1)))
        · exact Or.inr (hAf_zero (Or.inr (Or.inr h2)))
        · left; change bnP (z 3) = 0
          exact swV3BGlue04Bump1D_eq_zero (by norm_num)
            (by rcases le_abs.mp h3 with h | h <;> [right; left] <;> linarith))
      rw [h1]; exact swV3BGlue04Swap03.toEquiv.left_inv z
    have hfM_id : g_flatM.toEquiv z = z := by
      change swV3BGlue04Swap03.toEquiv (gM0.toEquiv (swV3BGlue04Swap03.toEquiv z)) = z
      have h1 : gM0.toEquiv (swV3BGlue04Swap03.toEquiv z) = swV3BGlue04Swap03.toEquiv z := hM0_fix _ (by
        rcases hcase with h0 | h1 | h2 | h3
        · exact Or.inr (hAf_zero (Or.inl h0))
        · exact Or.inr (hAf_zero (Or.inr (Or.inl h1)))
        · exact Or.inr (hAf_zero (Or.inr (Or.inr h2)))
        · left; change bnM (z 3) = 0
          exact swV3BGlue04Bump1D_eq_zero (by norm_num)
            (by rcases le_abs.mp h3 with h | h <;> [right; left] <;> linarith))
      rw [h1]; exact swV3BGlue04Swap03.toEquiv.left_inv z
    change g_flatM.toEquiv (g_flatP.toEquiv (g_push.toEquiv z)) = z
    rw [hp_id, hfP_id, hfM_id]
  -- Lift `g_finger` through `swCaseAAltRealWallChart` onto `M`!
  let K_finger : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (1 - 2 * η) (1 + 2 * η) ∧ |z 1| ≤ 7 / 4 ∧ |z 2| ≤ 1 / 2 ∧ |z 3| ≤ 15 / 16}
  have hB_open : IsOpen B_finger :=
    (isOpen_Ioo.preimage (hproj 0).continuous).inter
      ((isOpen_lt (hproj 1).continuous.abs continuous_const).inter
        ((isOpen_lt (hproj 2).continuous.abs continuous_const).inter
          (isOpen_lt (hproj 3).continuous.abs continuous_const)))
  have hK_cpt : IsCompact K_finger := by
    have hEq : K_finger = (EuclideanSpace.equiv (Fin 4) ℝ).symm '' Set.pi Set.univ (fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => Set.Icc (1 - 2 * η) (1 + 2 * η)
        | ⟨1, _⟩ => Set.Icc (-(7 / 4)) (7 / 4)
        | ⟨2, _⟩ => Set.Icc (-(1 / 2)) (1 / 2)
        | ⟨3, _⟩ => Set.Icc (-(15 / 16)) (15 / 16)) := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩
        refine ⟨fun i => z i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · exact h0
        · exact abs_le.mp h1
        · exact abs_le.mp h2
        · exact abs_le.mp h3
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hv 0 (mem_univ _), abs_le.mpr (hv 1 (mem_univ _)),
          abs_le.mpr (hv 2 (mem_univ _)), abs_le.mpr (hv 3 (mem_univ _))⟩
    rw [hEq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  have hBK : B_finger ⊆ K_finger := fun _ h =>
    ⟨Set.Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_finger ⊆ sub24Seal06WallBox := fun _ h =>
    ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  obtain ⟨hFw_cd, hFw_bij, hFw_inj, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y hθy34 he0 he
  obtain ⟨Φ_finger, hΦ_on, hΦ_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    sub24Seal06WallBox_isOpen hB_open hK_cpt hBK hKU hFw_cd hFw_bij hFw_inj g_finger hgf_id
  -- Helper: evaluate `g_push` on any `![1 - η, 4 * u 0, 0, u 1]`:
  have hgp_eval (u : Euc 2) :
      g_push.toEquiv (WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1]) =
        WithLp.toLp 2 ![1 - η + 2 * η * (bw (4 * u 0) * swV3BGlue04Ramp (u 1)), 4 * u 0, 0, u 1] := by
    let z : Euc4 := WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1]
    have hbn0 : bn0 0 = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (by norm_num) (by norm_num)
    have hAz : A_push z = bw (4 * u 0) * swV3BGlue04Ramp (u 1) := by
      change bw (4 * u 0) * bn0 0 * swV3BGlue04Ramp (u 1) = _; rw [hbn0, mul_one]
    have hAb := hAp_bd z
    have h1 := hgp_plat (1 - 3 * η / 2) (1 + 3 * η / 2)
      (fun t ht => swV3BGlue04Bump1D_eq_one hη2 ht.1 ht.2) z
      (by change 1 - 3 * η / 2 ≤ 1 - η; linarith)
      (by change 1 - η ≤ 1 + 3 * η / 2; linarith)
      (by change 1 - 3 * η / 2 ≤ 1 - η + 2 * η * A_push z; nlinarith)
      (by change 1 - η + 2 * η * A_push z ≤ 1 + 3 * η / 2; nlinarith)
    simpa [z, hAz] using h1
  -- Convexity of linear wall segments in `closedBall c_± (5/16)`:
  have hconvP : Convex ℝ {u : Euc 2 | u ∈ closedBall cP (5 / 16) ∧ ruP u = 1 ∧ wP u ^ 2 + Real.sin θP ^ 2 ≤ 1} := by
    intro u hu v hv a b ha hb hab
    refine ⟨(convex_closedBall cP (5 / 16)) hu.1 hv.1 ha hb hab, ?_, ?_⟩
    · have hu1 : u 1 = 1 / 2 := by dsimp [ruP] at hu; nlinarith [hu.2.1]
      have hv1 : v 1 = 1 / 2 := by dsimp [ruP] at hv; nlinarith [hv.2.1]
      dsimp only [ruP]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hv1]
      have : a * (1 / 2 : ℝ) + b * (1 / 2) = 1 / 2 := by linarith
      rw [this]; ring
    · have hw_aff : wP (a • u + b • v) = a * wP u + b * wP v := by
        dsimp only [wP]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hw_aff]
      have hsq_le : (a * wP u + b * wP v) ^ 2 ≤ a * wP u ^ 2 + b * wP v ^ 2 := by
        have hdiff : a * wP u ^ 2 + b * wP v ^ 2 - (a * wP u + b * wP v) ^ 2 =
            a * b * (wP u - wP v) ^ 2 := by
          linear_combination -(a * wP u ^ 2 + b * wP v ^ 2) * hab
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (wP u - wP v))]
      nlinarith [hu.2.2, hv.2.2]
  have hconvM : Convex ℝ {u : Euc 2 | u ∈ closedBall cM (5 / 16) ∧ ruM u = 1 ∧ wM u ^ 2 + Real.sin θM ^ 2 ≤ 1} := by
    intro u hu v hv a b ha hb hab
    refine ⟨(convex_closedBall cM (5 / 16)) hu.1 hv.1 ha hb hab, ?_, ?_⟩
    · have hu1 : u 1 = -(1 / 2) := by dsimp [ruM] at hu; nlinarith [hu.2.1]
      have hv1 : v 1 = -(1 / 2) := by dsimp [ruM] at hv; nlinarith [hv.2.1]
      dsimp only [ruM]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hv1]
      have : a * -(1 / 2 : ℝ) + b * -(1 / 2) = -(1 / 2) := by linarith
      rw [this]; ring
    · have hw_aff : wM (a • u + b • v) = a * wM u + b * wM v := by
        dsimp only [wM]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hw_aff]
      have hsq_le : (a * wM u + b * wM v) ^ 2 ≤ a * wM u ^ 2 + b * wM v ^ 2 := by
        have hdiff : a * wM u ^ 2 + b * wM v ^ 2 - (a * wM u + b * wM v) ^ 2 =
            a * b * (wM u - wM v) ^ 2 := by
          linear_combination -(a * wM u ^ 2 + b * wM v ^ 2) * hab
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (wM u - wM v))]
      nlinarith [hu.2.2, hv.2.2]
  refine ⟨Φ_finger, hΦ_out, hθP_le, hθM_le, ?_, ?_, hconvP, hconvM, ?_⟩
  · -- Top ball `closedBall cP (5/16)`:
    intro u hu
    have hdu : ‖u - cP‖ ≤ 5 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0| ≤ 5 / 16 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hdu
      simpa [cP] using h
    have hu1 : |u 1 - 1 / 2| ≤ 5 / 16 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hdu
      simpa [cP] using h
    have hru_lo : 0 < ruP u := by dsimp [ruP]; nlinarith [(abs_le.mp hu1).1, (abs_le.mp hu1).2]
    have hru_hi : ruP u ≤ 3 / 2 := by dsimp [ruP]; nlinarith [(abs_le.mp hu1).1, (abs_le.mp hu1).2]
    have hw_bd : |wP u| ≤ 2 := by
      dsimp only [wP]; rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < Real.cos θ_y)]
      have hrat : |Real.cos θP| / Real.cos θ_y ≤ 4 / 3 := by
        rw [div_le_iff₀ (by linarith : 0 < Real.cos θ_y)]; linarith [Real.abs_cos_le_one θP]
      have h4u : |4 * u 0| ≤ 5 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      nlinarith [abs_nonneg (4 * u 0), abs_nonneg (Real.cos θP / Real.cos θ_y)]
    refine ⟨hru_lo, hru_hi, hw_bd, ?_⟩
    let z0 : Euc4 := WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1]
    have hz0K : z0 ∈ K_finger :=
      ⟨⟨by change 1 - 2 * η ≤ 1 - η; linarith, by change 1 - η ≤ 1 + 2 * η; linarith⟩,
       by change |4 * u 0| ≤ 7 / 4; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith,
       by change |(0 : ℝ)| ≤ 1 / 2; norm_num,
       by change |u 1| ≤ 15 / 16; exact abs_le.mpr ⟨by linarith [(abs_le.mp hu1).1], by linarith [(abs_le.mp hu1).2]⟩⟩
    rw [hΦ_on z0 hz0K]
    change F_wall (g_flatM.toEquiv (g_flatP.toEquiv (g_push.toEquiv z0))) = _
    have hbw1 : bw (4 * u 0) = 1 :=
      swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hu0).1]) (by linarith [(abs_le.mp hu0).2])
    have hramp : swV3BGlue04Ramp (u 1) = 1 / 2 - (4 / 3) * (u 1 - 1 / 2) :=
      swV3BGlue04Ramp_eq_pos_lin (by linarith [(abs_le.mp hu1).1]) (by linarith [(abs_le.mp hu1).2])
    have hgp : g_push.toEquiv z0 = WithLp.toLp 2 ![ruP u, 4 * u 0, 0, u 1] := by
      rw [hgp_eval u, hbw1, one_mul, hramp]; ext i; fin_cases i
      · change 1 - η + 2 * η * (1 / 2 - 4 / 3 * (u 1 - 1 / 2)) = 1 - (8 * η / 3) * (u 1 - 1 / 2); ring
      · rfl
      · rfl
      · rfl
    rw [hgp]
    let z1 : Euc4 := WithLp.toLp 2 ![ruP u, 4 * u 0, 0, u 1]
    have hAf1 : A_f (swV3BGlue04Swap03.toEquiv z1) = (ruP u - 1) / η := by
      have hbr1 : brf (ruP u) = 1 := swV3BGlue04Bump1D_eq_one hη6
        (by dsimp [ruP]; nlinarith [(abs_le.mp hu1).2]) (by dsimp [ruP]; nlinarith [(abs_le.mp hu1).1])
      have hbwf1 : bwf (4 * u 0) = 1 := swV3BGlue04Bump1D_eq_one (by norm_num)
        (by linarith [(abs_le.mp hu0).1]) (by linarith [(abs_le.mp hu0).2])
      have hbn01 : bn0 0 = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (by norm_num) (by norm_num)
      change ((ruP u - 1) / η) * brf (ruP u) * bwf (4 * u 0) * bn0 0 = _
      rw [hbr1, hbwf1, hbn01, mul_one, mul_one, mul_one]
    have hshiftP : u 1 + (3 / 8 : ℝ) * ((ruP u - 1) / η) = 1 / 2 := by
      dsimp only [ruP]; field_simp [hη0.ne']; ring
    have hgP : g_flatP.toEquiv z1 = WithLp.toLp 2 ![ruP u, 4 * u 0, 0, 1 / 2] := by
      change swV3BGlue04Swap03.toEquiv (gP0.toEquiv (swV3BGlue04Swap03.toEquiv z1)) = _
      have hp := hP0_plat (3 / 16) (13 / 16)
        (fun t ht => swV3BGlue04Bump1D_eq_one (by norm_num) ht.1 ht.2)
        (swV3BGlue04Swap03.toEquiv z1) (by change 3 / 16 ≤ u 1; linarith [(abs_le.mp hu1).1])
        (by change u 1 ≤ 13 / 16; linarith [(abs_le.mp hu1).2])
        (by change 3 / 16 ≤ u 1 + (3 / 8) * A_f (swV3BGlue04Swap03.toEquiv z1); rw [hAf1, hshiftP]; norm_num)
        (by change u 1 + (3 / 8) * A_f (swV3BGlue04Swap03.toEquiv z1) ≤ 13 / 16; rw [hAf1, hshiftP]; norm_num)
      rw [hp, hAf1]; ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change u 1 + (3 / 8) * ((ruP u - 1) / η) = 1 / 2; exact hshiftP
    have hgM : g_flatM.toEquiv (WithLp.toLp 2 ![ruP u, 4 * u 0, 0, 1 / 2]) =
        WithLp.toLp 2 ![ruP u, 4 * u 0, 0, 1 / 2] := by
      change swV3BGlue04Swap03.toEquiv (gM0.toEquiv (swV3BGlue04Swap03.toEquiv _)) = _
      have hfix' : gM0.toEquiv (swV3BGlue04Swap03.toEquiv (WithLp.toLp 2 ![ruP u, 4 * u 0, 0, 1 / 2])) =
          swV3BGlue04Swap03.toEquiv (WithLp.toLp 2 ![ruP u, 4 * u 0, 0, 1 / 2]) :=
        hM0_fix _ (Or.inl (swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by change -(3 / 16) + 1 / 16 ≤ (1 / 2 : ℝ); norm_num))))
      rw [hfix']; exact swV3BGlue04Swap03.toEquiv.left_inv _
    change F_wall (g_flatM.toEquiv (g_flatP.toEquiv z1)) = _
    rw [hgP, hgM]
    dsimp only [F_wall, swCaseAAltRealWallChart]
    congr 1
    have hθ_eq : θ_y + e * (1 / 2) = θP := by dsimp [θP]; ring
    have hsh := swV3BGlue04_realWallModel_shift_n1 (θ := θ_y) (θ₀ := θ₀) (e := e) (c_n := 1 / 2)
      (r_u := ruP u) (w := 4 * u 0) (n₀ := 0) (n₁ := 0) (by linarith) (by rw [hθ_eq]; linarith)
    rw [show (WithLp.toLp 2 ![ruP u, 4 * u 0, 0, 1 / 2] : Euc4) =
      WithLp.toLp 2 ![ruP u, 4 * u 0, 0, (1 / 2 : ℝ) + 0] by simp only [add_zero], hsh]
    simp only [hθ_eq, wP]
  · -- Bottom ball `closedBall cM (5/16)`:
    intro u hu
    have hdu : ‖u - cM‖ ≤ 5 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0| ≤ 5 / 16 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hdu
      simpa [cM] using h
    have hu1 : |u 1 + 1 / 2| ≤ 5 / 16 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hdu
      simpa [cM, sub_neg_eq_add] using h
    have hru_lo : 0 < ruM u := by dsimp [ruM]; nlinarith [(abs_le.mp hu1).1, (abs_le.mp hu1).2]
    have hru_hi : ruM u ≤ 3 / 2 := by dsimp [ruM]; nlinarith [(abs_le.mp hu1).1, (abs_le.mp hu1).2]
    have hw_bd : |wM u| ≤ 2 := by
      dsimp only [wM]; rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < Real.cos θ_y)]
      have hrat : |Real.cos θM| / Real.cos θ_y ≤ 4 / 3 := by
        rw [div_le_iff₀ (by linarith : 0 < Real.cos θ_y)]; linarith [Real.abs_cos_le_one θM]
      have h4u : |4 * u 0| ≤ 5 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      nlinarith [abs_nonneg (4 * u 0), abs_nonneg (Real.cos θM / Real.cos θ_y)]
    refine ⟨hru_lo, hru_hi, hw_bd, ?_⟩
    let z0 : Euc4 := WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1]
    have hz0K : z0 ∈ K_finger :=
      ⟨⟨by change 1 - 2 * η ≤ 1 - η; linarith, by change 1 - η ≤ 1 + 2 * η; linarith⟩,
       by change |4 * u 0| ≤ 7 / 4; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith,
       by change |(0 : ℝ)| ≤ 1 / 2; norm_num,
       by change |u 1| ≤ 15 / 16; exact abs_le.mpr ⟨by linarith [(abs_le.mp hu1).1], by linarith [(abs_le.mp hu1).2]⟩⟩
    rw [hΦ_on z0 hz0K]
    change F_wall (g_flatM.toEquiv (g_flatP.toEquiv (g_push.toEquiv z0))) = _
    have hbw1 : bw (4 * u 0) = 1 :=
      swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hu0).1]) (by linarith [(abs_le.mp hu0).2])
    have hramp : swV3BGlue04Ramp (u 1) = 1 / 2 + (4 / 3) * (u 1 + 1 / 2) :=
      swV3BGlue04Ramp_eq_neg_lin (by linarith [(abs_le.mp hu1).1]) (by linarith [(abs_le.mp hu1).2])
    have hgp : g_push.toEquiv z0 = WithLp.toLp 2 ![ruM u, 4 * u 0, 0, u 1] := by
      rw [hgp_eval u, hbw1, one_mul, hramp]; ext i; fin_cases i
      · change 1 - η + 2 * η * (1 / 2 + 4 / 3 * (u 1 + 1 / 2)) = 1 + (8 * η / 3) * (u 1 + 1 / 2); ring
      · rfl
      · rfl
      · rfl
    rw [hgp]
    let z1 : Euc4 := WithLp.toLp 2 ![ruM u, 4 * u 0, 0, u 1]
    have hgP : g_flatP.toEquiv z1 = z1 := by
      change swV3BGlue04Swap03.toEquiv (gP0.toEquiv (swV3BGlue04Swap03.toEquiv z1)) = z1
      have hfix' : gP0.toEquiv (swV3BGlue04Swap03.toEquiv z1) = swV3BGlue04Swap03.toEquiv z1 :=
        hP0_fix _ (Or.inl (swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by change u 1 ≤ 3 / 16 - 1 / 16; linarith [(abs_le.mp hu1).2]))))
      rw [hfix']; exact swV3BGlue04Swap03.toEquiv.left_inv z1
    have hAf1 : A_f (swV3BGlue04Swap03.toEquiv z1) = (ruM u - 1) / η := by
      have hbr1 : brf (ruM u) = 1 := swV3BGlue04Bump1D_eq_one hη6
        (by dsimp [ruM]; nlinarith [(abs_le.mp hu1).1]) (by dsimp [ruM]; nlinarith [(abs_le.mp hu1).2])
      have hbwf1 : bwf (4 * u 0) = 1 := swV3BGlue04Bump1D_eq_one (by norm_num)
        (by linarith [(abs_le.mp hu0).1]) (by linarith [(abs_le.mp hu0).2])
      have hbn01 : bn0 0 = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (by norm_num) (by norm_num)
      change ((ruM u - 1) / η) * brf (ruM u) * bwf (4 * u 0) * bn0 0 = _
      rw [hbr1, hbwf1, hbn01, mul_one, mul_one, mul_one]
    have hshiftM : u 1 + -(3 / 8 : ℝ) * ((ruM u - 1) / η) = -(1 / 2) := by
      dsimp only [ruM]; field_simp [hη0.ne']; ring
    have hgM : g_flatM.toEquiv z1 = WithLp.toLp 2 ![ruM u, 4 * u 0, 0, -(1 / 2)] := by
      change swV3BGlue04Swap03.toEquiv (gM0.toEquiv (swV3BGlue04Swap03.toEquiv z1)) = _
      have hp := hM0_plat (-(13 / 16)) (-(3 / 16))
        (fun t ht => swV3BGlue04Bump1D_eq_one (by norm_num) ht.1 ht.2)
        (swV3BGlue04Swap03.toEquiv z1) (by change -(13 / 16) ≤ u 1; linarith [(abs_le.mp hu1).1])
        (by change u 1 ≤ -(3 / 16); linarith [(abs_le.mp hu1).2])
        (by change -(13 / 16) ≤ u 1 + -(3 / 8) * A_f (swV3BGlue04Swap03.toEquiv z1); rw [hAf1, hshiftM]; norm_num)
        (by change u 1 + -(3 / 8) * A_f (swV3BGlue04Swap03.toEquiv z1) ≤ -(3 / 16); rw [hAf1, hshiftM]; norm_num)
      rw [hp, hAf1]; ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change u 1 + -(3 / 8) * ((ruM u - 1) / η) = -(1 / 2); exact hshiftM
    change F_wall (g_flatM.toEquiv (g_flatP.toEquiv z1)) = _
    rw [hgP, hgM]
    dsimp only [F_wall, swCaseAAltRealWallChart]
    congr 1
    have hθ_eq : θ_y + e * -(1 / 2) = θM := by dsimp [θM]; ring
    have hsh := swV3BGlue04_realWallModel_shift_n1 (θ := θ_y) (θ₀ := θ₀) (e := e) (c_n := -(1 / 2))
      (r_u := ruM u) (w := 4 * u 0) (n₀ := 0) (n₁ := 0) (by linarith) (by rw [hθ_eq]; linarith)
    rw [show (WithLp.toLp 2 ![ruM u, 4 * u 0, 0, -(1 / 2)] : Euc4) =
      WithLp.toLp 2 ![ruM u, 4 * u 0, 0, -(1 / 2 : ℝ) + 0] by simp only [add_zero], hsh]
    simp only [hθ_eq, wM]
  · -- Everywhere outside both balls: 100% `v6StepDKbB Qv`-clear!
    intro u hu0 hu1 hnotP hnotM hmem
    let z0 : Euc4 := WithLp.toLp 2 ![1 - η, 4 * u 0, 0, u 1]
    by_cases hzB : z0 ∈ B_finger
    · rw [hΦ_on z0 (hBK hzB)] at hmem
      let zf : Euc4 := g_finger.toEquiv z0
      have hzf_0 : zf 0 = 1 - η + 2 * η * (bw (4 * u 0) * swV3BGlue04Ramp (u 1)) := by
        change (g_flatM.toEquiv (g_flatP.toEquiv (g_push.toEquiv z0))) 0 = _
        rw [(hflatM_keep _).1, (hflatP_keep _).1, hgp_eval u]; rfl
      have hzf_1 : zf 1 = 4 * u 0 := by
        change (g_flatM.toEquiv (g_flatP.toEquiv (g_push.toEquiv z0))) 1 = _
        rw [(hflatM_keep _).2.1, (hflatP_keep _).2.1, hgp_eval u]; rfl
      have hzf_2 : zf 2 = 0 := by
        change (g_flatM.toEquiv (g_flatP.toEquiv (g_push.toEquiv z0))) 2 = _
        rw [(hflatM_keep _).2.2, (hflatP_keep _).2.2, hgp_eval u]; rfl
      have hzf_3 : |zf 3| ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hnotB : zf ∉ B_finger := fun h => by linarith [h.2.2.2]
        have hfix_zf := hgf_id zf hnotB
        have hz0_eq : z0 = zf := g_finger.toEquiv.injective hfix_zf.symm
        have : |z0 3| ≤ 1 := by simpa [z0] using hu1.le
        linarith [hz0_eq ▸ this]
      let n : ClosedD2 := ⟨WithLp.toLp 2 ![0, zf 3], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![0, zf 3] : Euc 2)‖ ^ 2 = (zf 3) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (zf 3) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (zf 3)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![0, zf 3] : Euc 2)]⟩
      have hzf_eq : zf = WithLp.toLp 2 ![zf 0, 4 * u 0, n.1 0, n.1 1] := by
        ext i; fin_cases i; rfl; exact hzf_1; exact hzf_2; rfl
      have hbw_bd := swV3BGlue04Bump1D_bounds (-(5 / 4)) (5 / 4) (1 / 2) (4 * u 0)
      have hramp_bd := swV3BGlue04Ramp_bounds (u 1)
      have hzf0_pos : 0 < zf 0 := by rw [hzf_0]; nlinarith [mul_nonneg hbw_bd.1 hramp_bd.1]
      have hzf0_le : zf 0 ≤ 3 / 2 := by rw [hzf_0]; nlinarith [mul_nonneg hbw_bd.1 hramp_bd.1]
      rw [show g_finger.toEquiv z0 = zf from rfl, hzf_eq] at hmem
      have hiff := (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y
        hθy34 he hzf0_pos hzf0_le hu0.le n).mp hmem
      have h4u_le1 : |4 * u 0| ≤ 1 := by
        have hsq : (4 * u 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin θ_y), hiff.2]
        exact abs_le_of_sq_le_sq (by simpa using hsq) zero_le_one
      have hbw1 : bw (4 * u 0) = 1 :=
        swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp h4u_le1).1]) (by linarith [(abs_le.mp h4u_le1).2])
      have hramp_half : swV3BGlue04Ramp (u 1) = 1 / 2 := by
        have h1 := hiff.1; rw [hzf_0, hbw1, one_mul] at h1; nlinarith
      rcases (swV3BGlue04Ramp_eq_half_iff (u 1)).mp hramp_half with hu1_eq | hu1_eq
      · apply hnotP
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖u - cP‖ ^ 2 = (u 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [cP, hu1_eq, Real.norm_eq_abs, sq_abs]
        have hu0_14 : |u 0| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4u_le1; linarith
        have hu0_sq : (u 0) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
        nlinarith [norm_nonneg (u - cP)]
      · apply hnotM
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖u - cM‖ ^ 2 = (u 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [cM, hu1_eq, Real.norm_eq_abs, sq_abs]
        have hu0_14 : |u 0| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4u_le1; linarith
        have hu0_sq : (u 0) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
        nlinarith [norm_nonneg (u - cM)]
    · have hz0_box : z0 ∈ sub24Seal06WallBox :=
        ⟨by change 0 < 1 - η; linarith, by change 1 - η < 3 / 2; linarith, hu0,
          by change |(0 : ℝ)| < 3 / 2; norm_num, by change |u 1| < 3 / 2; linarith⟩
      have hnot_img : F_wall z0 ∉ F_wall '' B_finger := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB ((hFw_inj (hKU (hBK hwB)) hz0_box hwEq) ▸ hwB)
      rw [hΦ_out (F_wall z0) hnot_img] at hmem
      let n : ClosedD2 := ⟨WithLp.toLp 2 ![0, u 1], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![0, u 1] : Euc 2)‖ ^ 2 = (u 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (u 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![0, u 1] : Euc 2)]⟩
      have hiff := (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l_y
        hθy34 he (by linarith) (by linarith) hu0.le n).mp hmem
      linarith [hiff.1]

#print axioms swV3BGlue04_realWallModel_shift_n1
#print axioms swV3BGlue04Ramp_contDiff
#print axioms swV3BGlue04Ramp_eq_half_iff
#print axioms swV3BGlue04_realWall_twoPatch_finger_diffeo

end Poincare4DModern.Core
