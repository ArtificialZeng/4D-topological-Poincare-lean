/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D

/-!
# Frontier #3 Stage-4 `Sub2.5` (Cluster A) — Module 07B1:
# Exact Closed-Form 4D Exterior Pair-of-Pants Embedding (`S24C_07B1_ExteriorPairOfPants4D`)

Constructs the explicit closed-form `C^∞` 4D framed exterior pair-of-pants embedding
`s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r : Euc4 → Euc4` into the outer collar
`1 < ‖v‖ < 9/8` of `modelPuncturedTorus4D`, realizing the **BKKPR Ch. 16 Prop. 16.2
(Fig. 15.6 / Fig. 16.12) 2-hit exterior push-down** for BOTH `A`-side (`side = false`)
and `B`-side (`side = true`) partner caps with ZERO spin twist!

## Exact 2D Conformal Inversion Geometry
Let `c₁ = (-1/3, 0)`, `r₁ = 1/6`, `c₂ = (1/5, 0)`, `r₂ = 3/10`, and
`s24cPopDom2D = {u ∈ D² | 1/6 ≤ ‖u - c₁‖ ∧ 3/10 ≤ ‖u - c₂‖}` (the standard 2-punctured
unit disc with strictly disjoint interior puncture discs `B(c₁, 1/6), B(c₂, 3/10) ⊂ OpenD2`).
Define the exact rational Möbius inversion
- `s24cPopMap u = (2, 0) + (2 * ‖u‖^2)⁻¹ • u`,
- `s24cPopInv z = (2 * ‖z - (2, 0)‖^2)⁻¹ • (z - (2, 0))`.
Then on `s24cPopDom2D`:
1. `‖s24cPopMap u - (2, 0)‖ = (2 * ‖u‖)⁻¹ ≥ 1/2` (equality `↔ ‖u‖ = 1`),
2. `‖s24cPopMap u‖ ≥ 1 ↔ ‖u - c₁‖ ≥ 1/6` (equality `↔ ‖u - c₁‖ = 1/6`),
3. `‖s24cPopMap u‖ ≤ 3 ↔ ‖u - c₂‖ ≥ 3/10` (equality `↔ ‖u - c₂‖ = 3/10`).

## Exact 4D Framed Embedding & Zero-Obstruction Guarantees
For `side = false` (`A`-cap partner at `φ = φ_0`, `v_dir = e₀`) and `side = true` (`B`-cap
partner at `θ = θ_0`, `v_dir = -e₀`):
- `side = false`: `(u, w) ↦ torusThickMap (rotAngle2D (δ_θ * w 0) θ_0) (rotAngle2D (δ_φ * (‖z‖ - 2)) φ_0) ((1 + r₀ + δ_r * w 1) • (‖z‖⁻¹ • z))`
- `side = true`: `(u, w) ↦ torusThickMap (rotAngle2D (δ_θ * (‖z‖ - 2)) θ_0) (rotAngle2D (δ_φ * w 0) φ_0) ((1 + r₀ + δ_r * w 1) • (-(‖z‖⁻¹ • z)))`
where `z = s24cPopMap u`.

Proved unconditionally (strictly `[propext, Classical.choice, Quot.sound]`):
1. `ContDiffOn ℝ ∞`, global `InjOn`, explicit `C^∞` left inverse `s24cPopTorus4DInv`, and
   `∀ p ∈ s24cPopOpen4D, Function.Bijective (fderiv ℝ (s24cPopTorus4D ...) p)`.
2. Strict exterior shell containment `1 < ‖torusThickInvV (...)‖ < 9 / 8` — 100% disjoint from
   `modelPuncturedTorus4D` (`‖v‖ ≤ 1`) and 100% inside `Sub24ProtStage1HalfwayNeck.outer_collar_eq`
   (`‖v‖ < 9 / 8`)!
3. Quantitative separation from the thickened partner cap ray (`1/2 ≤ |‖z‖ - 2| + 2 ‖z/‖z‖ - e₀‖`).
4. Pairwise disjointness of ANY two pair-of-pants embeddings (A/A, B/B, OR A/B!) whose radial
   layers satisfy `|r₀₁ - r₀₂| > δ_r₁ + δ_r₂`.
5. Exact closed-form formulas on all three boundary components:
   - Outer rim `‖u‖ = 1`: meridian-linked small circle around the partner cap ray (`z = (2, 0) + (1/2) u`).
   - Puncture 1 (`s24cPopInv σ`, `‖σ‖ = 1`) & Puncture 2 (`s24cPopInv (3 • σ)`, `‖σ‖ = 1`): exact
     zero-twist constant-framing meridian circles at `rotAngle2D (±δ_φ) φ_0` / `rotAngle2D (±δ_θ) θ_0`!
6. Automatic puncture-hole avoidance `(7 / 16) ^ 2 < ‖θ - e₀‖ ^ 2 + ‖φ - e₀‖ ^ 2` whenever the
   partner coordinate is `torusAntiE0` (`basisA` / `basisB`!).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary `Euc 2` & `rotAngle2D` Inversion Helpers -/

section PopElementaryHelpers

/-- Coordinatewise `L²` norm-squared expansion in `Euc 2`. -/
lemma s24c_euc2_norm_sq (u : Euc 2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma s24c_euc2_abs_apply_le (u : Euc 2) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

/-- Linear sine-projection functional `ψ ↦ -e₁ ψ₀ + e₀ ψ₁` orthogonal to a unit vector `e ∈ S¹`. -/
def s24cSinProj (e ψ : Euc 2) : ℝ :=
  -(e 1) * ψ 0 + e 0 * ψ 1

lemma s24cSinProj_rotAngle2D {e : Euc 2} (he : ‖e‖ = 1) (t : ℝ) :
    s24cSinProj e (rotAngle2D t e) = Real.sin t := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    rw [← s24c_euc2_norm_sq, he]; norm_num
  unfold s24cSinProj rotAngle2D
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hring : -(e 1) * (Real.cos t * e 0 - Real.sin t * e 1) +
      e 0 * (Real.sin t * e 0 + Real.cos t * e 1) = Real.sin t * (e 0 ^ 2 + e 1 ^ 2) := by ring
  rw [hring, he2, mul_one]

lemma s24c_contDiff_sinProj (e : Euc 2) : ContDiff ℝ ∞ (s24cSinProj e) := by
  unfold s24cSinProj
  exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

lemma s24c_contDiff_rotAngle2D_var (e : Euc 2) :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t e) := by
  have hEq : (fun t : ℝ => rotAngle2D t e) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos t * e 0 - Real.sin t * e 1
        | ⟨1, _⟩ => Real.sin t * e 0 + Real.cos t * e 1) := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
  · exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)

lemma s24c_bijective_fderiv_of_left_inv_nhds {n : ℕ} {f g : Euc n → Euc n} {z : Euc n}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (hinv : ∀ᶠ y in 𝓝 z, g (f y) = y) :
    Function.Bijective (fderiv ℝ f z) := by
  have hfg_eq : (g ∘ f) =ᶠ[𝓝 z] id := hinv
  have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ (Euc n) := by
    rw [← fderiv_comp z (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
    rw [hfg_eq.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ f z) := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun L : Euc n →L[ℝ] Euc n => L v₁) hcomp
    have h2 := congrArg (fun L : Euc n →L[ℝ] Euc n => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hv, h2]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma s24c_cos_gt_half_of_abs_lt_three_quarters {t : ℝ} (ht : |t| < 3 / 4) :
    (1 / 2 : ℝ) < Real.cos t := by
  have h1 : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht2 : t ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t, ht]
  linarith

lemma s24c_rotAngle2D_antiE0_dist_baseE0 {t : ℝ} (ht : |t| < 3 / 4) :
    (7 / 16 : ℝ) ^ 2 < ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
  have hcos : (1 / 2 : ℝ) < Real.cos t := s24c_cos_gt_half_of_abs_lt_three_quarters ht
  have h0 : (rotAngle2D t torusAntiE0 - torusBaseE0) 0 = -(Real.cos t + 1) := by
    rw [rotAngle2D_torusAntiE0]
    simp [torusBaseE0]
    ring
  rw [s24c_euc2_norm_sq, h0]
  nlinarith [sq_nonneg ((rotAngle2D t torusAntiE0 - torusBaseE0) 1)]

end PopElementaryHelpers

/-! ## Section 2: Exact 2D Conformal Pair-of-Pants Model (`s24cPopMap`, `s24cPopInv`) -/

section PopModel2D

/-- First puncture center `c₁ = (-1/3, 0)` (radius `1/6`, maps to `‖z‖ = 1`). -/
def s24cPopC1 : Euc 2 := WithLp.toLp 2 ![-(1 / 3 : ℝ), 0]

/-- Second puncture center `c₂ = (1/5, 0)` (radius `3/10`, maps to `‖z‖ = 3`). -/
def s24cPopC2 : Euc 2 := WithLp.toLp 2 ![(1 / 5 : ℝ), 0]

/-- Inversion pole `e₂ = (2, 0)` (the partner cap ray direction at `‖z‖ = 2`). -/
def s24cPopE2 : Euc 2 := WithLp.toLp 2 ![(2 : ℝ), 0]

/-- Standard closed 2-punctured unit disc `D² \ (B°(c₁, 1/6) ∪ B°(c₂, 3/10))`. -/
def s24cPopDom2D : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ ≤ 1 ∧ (1 / 6 : ℝ) ≤ ‖u - s24cPopC1‖ ∧ (3 / 10 : ℝ) ≤ ‖u - s24cPopC2‖}

/-- Exact rational conformal inversion mapping `s24cPopDom2D` onto the annulus `{1 ≤ ‖z‖ ≤ 3}`
minus the open disc `B°((2, 0), 1/2)`. -/
def s24cPopMap (u : Euc 2) : Euc 2 :=
  s24cPopE2 + (2 * ‖u‖ ^ 2)⁻¹ • u

/-- Explicit rational inverse of `s24cPopMap` on `Euc 2 \ {(2, 0)}`. -/
def s24cPopInv (z : Euc 2) : Euc 2 :=
  (2 * ‖z - s24cPopE2‖ ^ 2)⁻¹ • (z - s24cPopE2)

/-- Open neighborhood of `s24cPopDom2D` where `u ≠ 0`, `‖u‖ < 5/4`, and `1/2 < ‖s24cPopMap u‖ < 7/2`. -/
def s24cPopOpen2D : Set (Euc 2) :=
  {u : Euc 2 | u ≠ 0 ∧ ‖u‖ < 5 / 4 ∧ (1 / 2 : ℝ) < ‖s24cPopMap u‖ ∧ ‖s24cPopMap u‖ < 7 / 2}

lemma s24cPopC1_norm : ‖s24cPopC1‖ = 1 / 3 := by
  have hsq : ‖s24cPopC1‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by
    rw [s24c_euc2_norm_sq]; simp [s24cPopC1]
  nlinarith [norm_nonneg s24cPopC1]

lemma s24cPopC2_norm : ‖s24cPopC2‖ = 1 / 5 := by
  have hsq : ‖s24cPopC2‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
    rw [s24c_euc2_norm_sq]; simp [s24cPopC2]
  nlinarith [norm_nonneg s24cPopC2]

lemma s24cPopE2_norm : ‖s24cPopE2‖ = 2 := by
  have hsq : ‖s24cPopE2‖ ^ 2 = 2 ^ 2 := by
    rw [s24c_euc2_norm_sq]; simp [s24cPopE2]
  nlinarith [norm_nonneg s24cPopE2]

lemma s24cPopC1_sub_C2_norm : ‖s24cPopC1 - s24cPopC2‖ = 8 / 15 := by
  have hsq : ‖s24cPopC1 - s24cPopC2‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
    rw [s24c_euc2_norm_sq]; simp [s24cPopC1, s24cPopC2]; norm_num
  nlinarith [norm_nonneg (s24cPopC1 - s24cPopC2)]

lemma s24cPop_punctures_subset_openD2 :
    Metric.closedBall s24cPopC1 (1 / 6) ⊆ OpenD2 ∧
    Metric.closedBall s24cPopC2 (3 / 10) ⊆ OpenD2 := by
  constructor
  · intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [OpenD2, mem_ball_zero_iff]
    have h := norm_le_insert' u s24cPopC1
    rw [s24cPopC1_norm] at h
    linarith
  · intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [OpenD2, mem_ball_zero_iff]
    have h := norm_le_insert' u s24cPopC2
    rw [s24cPopC2_norm] at h
    linarith

lemma s24cPop_punctures_disjoint :
    Disjoint (Metric.closedBall s24cPopC1 (1 / 6)) (Metric.closedBall s24cPopC2 (3 / 10)) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  rw [mem_closedBall, dist_eq_norm] at hu1 hu2
  have htri : ‖s24cPopC1 - s24cPopC2‖ ≤ ‖u - s24cPopC1‖ + ‖u - s24cPopC2‖ := by
    calc ‖s24cPopC1 - s24cPopC2‖ = ‖-(u - s24cPopC1) + (u - s24cPopC2)‖ := by congr 1; abel
      _ ≤ ‖-(u - s24cPopC1)‖ + ‖u - s24cPopC2‖ := norm_add_le _ _
      _ = ‖u - s24cPopC1‖ + ‖u - s24cPopC2‖ := by rw [norm_neg]
  rw [s24cPopC1_sub_C2_norm] at htri
  linarith

lemma s24cPopDom2D_norm_ge {u : Euc 2} (hu : u ∈ s24cPopDom2D) : (1 / 10 : ℝ) ≤ ‖u‖ := by
  have htri : ‖u - s24cPopC2‖ ≤ ‖u‖ + ‖s24cPopC2‖ := norm_sub_le u s24cPopC2
  rw [s24cPopC2_norm] at htri
  linarith [hu.2.2]

lemma s24cPopDom2D_ne_zero {u : Euc 2} (hu : u ∈ s24cPopDom2D) : u ≠ 0 := by
  intro h0
  have h := s24cPopDom2D_norm_ge hu
  rw [h0, norm_zero] at h
  linarith

lemma s24cPopMap_sub_E2_norm {u : Euc 2} (hu : u ≠ 0) :
    ‖s24cPopMap u - s24cPopE2‖ = (2 * ‖u‖)⁻¹ := by
  have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsub : s24cPopMap u - s24cPopE2 = (2 * ‖u‖ ^ 2)⁻¹ • u := by
    unfold s24cPopMap; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  field_simp [hnpos.ne']

lemma s24cPopMap_ne_E2 {u : Euc 2} (hu : u ≠ 0) : s24cPopMap u ≠ s24cPopE2 := by
  intro hEq
  have h := s24cPopMap_sub_E2_norm hu
  rw [hEq, sub_self, norm_zero] at h
  have hpos : 0 < (2 * ‖u‖)⁻¹ := inv_pos.mpr (mul_pos two_pos (norm_pos_iff.mpr hu))
  linarith

lemma s24cPopInv_leftInv {u : Euc 2} (hu : u ≠ 0) :
    s24cPopInv (s24cPopMap u) = u := by
  have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsub : s24cPopMap u - s24cPopE2 = (2 * ‖u‖ ^ 2)⁻¹ • u := by
    unfold s24cPopMap; abel
  unfold s24cPopInv
  rw [s24cPopMap_sub_E2_norm hu, hsub, smul_smul]
  have hc : (2 * ((2 * ‖u‖)⁻¹) ^ 2)⁻¹ * (2 * ‖u‖ ^ 2)⁻¹ = 1 := by
    field_simp [hnpos.ne']
  rw [hc, one_smul]

lemma s24cPopInv_ne_zero {z : Euc 2} (hz : z ≠ s24cPopE2) : s24cPopInv z ≠ 0 := by
  have hd : z - s24cPopE2 ≠ 0 := sub_ne_zero.mpr hz
  have hnpos : 0 < ‖z - s24cPopE2‖ := norm_pos_iff.mpr hd
  unfold s24cPopInv
  exact smul_ne_zero (inv_ne_zero (by positivity)) hd

lemma s24cPopInv_norm {z : Euc 2} (hz : z ≠ s24cPopE2) :
    ‖s24cPopInv z‖ = (2 * ‖z - s24cPopE2‖)⁻¹ := by
  have hnpos : 0 < ‖z - s24cPopE2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  unfold s24cPopInv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  field_simp [hnpos.ne']

lemma s24cPopMap_rightInv {z : Euc 2} (hz : z ≠ s24cPopE2) :
    s24cPopMap (s24cPopInv z) = z := by
  have hnpos : 0 < ‖z - s24cPopE2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  unfold s24cPopMap
  rw [s24cPopInv_norm hz]
  unfold s24cPopInv
  rw [smul_smul]
  have hc : (2 * ((2 * ‖z - s24cPopE2‖)⁻¹) ^ 2)⁻¹ * (2 * ‖z - s24cPopE2‖ ^ 2)⁻¹ = 1 := by
    field_simp [hnpos.ne']
  rw [hc, one_smul]
  abel

/-- Fundamental rational identity for `‖s24cPopMap u‖ ^ 2 - 1` (Puncture 1 circle `‖u - c₁‖ = 1/6`). -/
lemma s24cPopMap_norm_sq_sub_one {u : Euc 2} (hu : u ≠ 0) :
    ‖u‖ ^ 2 * (‖s24cPopMap u‖ ^ 2 - 1) = 3 * (‖u - s24cPopC1‖ ^ 2 - (1 / 6 : ℝ) ^ 2) := by
  have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := s24c_euc2_norm_sq u
  have hmap0 : s24cPopMap u 0 = 2 + (2 * ‖u‖ ^ 2)⁻¹ * u 0 := by
    simp [s24cPopMap, s24cPopE2]
  have hmap1 : s24cPopMap u 1 = (2 * ‖u‖ ^ 2)⁻¹ * u 1 := by
    simp [s24cPopMap, s24cPopE2]
  have hdiff1 : ‖u - s24cPopC1‖ ^ 2 = (u 0 + 1 / 3) ^ 2 + u 1 ^ 2 := by
    rw [s24c_euc2_norm_sq]; simp [s24cPopC1]
  rw [s24c_euc2_norm_sq (s24cPopMap u), hmap0, hmap1, hdiff1]
  have hne : (‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [hu2]

/-- Fundamental rational identity for `9 - ‖s24cPopMap u‖ ^ 2` (Puncture 2 circle `‖u - c₂‖ = 3/10`). -/
lemma s24cPopMap_nine_sub_norm_sq {u : Euc 2} (hu : u ≠ 0) :
    ‖u‖ ^ 2 * (9 - ‖s24cPopMap u‖ ^ 2) = 5 * (‖u - s24cPopC2‖ ^ 2 - (3 / 10 : ℝ) ^ 2) := by
  have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := s24c_euc2_norm_sq u
  have hmap0 : s24cPopMap u 0 = 2 + (2 * ‖u‖ ^ 2)⁻¹ * u 0 := by
    simp [s24cPopMap, s24cPopE2]
  have hmap1 : s24cPopMap u 1 = (2 * ‖u‖ ^ 2)⁻¹ * u 1 := by
    simp [s24cPopMap, s24cPopE2]
  have hdiff2 : ‖u - s24cPopC2‖ ^ 2 = (u 0 - 1 / 5) ^ 2 + u 1 ^ 2 := by
    rw [s24c_euc2_norm_sq]; simp [s24cPopC2]
  rw [s24c_euc2_norm_sq (s24cPopMap u), hmap0, hmap1, hdiff2]
  have hne : (‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [hu2]

lemma s24cPopMap_norm_ge_one_iff {u : Euc 2} (hu : u ≠ 0) :
    1 ≤ ‖s24cPopMap u‖ ↔ (1 / 6 : ℝ) ≤ ‖u - s24cPopC1‖ := by
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hid := s24cPopMap_norm_sq_sub_one hu
  constructor <;> intro h
  · have h1 : 0 ≤ ‖s24cPopMap u‖ ^ 2 - 1 := by nlinarith [norm_nonneg (s24cPopMap u)]
    have h2 : 0 ≤ ‖u - s24cPopC1‖ ^ 2 - (1 / 6 : ℝ) ^ 2 := by nlinarith [hpos, hid, h1]
    nlinarith [norm_nonneg (u - s24cPopC1)]
  · have h1 : 0 ≤ ‖u - s24cPopC1‖ ^ 2 - (1 / 6 : ℝ) ^ 2 := by nlinarith [norm_nonneg (u - s24cPopC1)]
    have h2 : 0 ≤ ‖s24cPopMap u‖ ^ 2 - 1 := by nlinarith [hpos, hid, h1]
    nlinarith [norm_nonneg (s24cPopMap u)]

lemma s24cPopMap_norm_eq_one_iff {u : Euc 2} (hu : u ≠ 0) :
    ‖s24cPopMap u‖ = 1 ↔ ‖u - s24cPopC1‖ = 1 / 6 := by
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hid := s24cPopMap_norm_sq_sub_one hu
  constructor <;> intro h
  · rw [h] at hid
    have h2 : ‖u - s24cPopC1‖ ^ 2 = (1 / 6 : ℝ) ^ 2 := by nlinarith [hpos, hid]
    nlinarith [norm_nonneg (u - s24cPopC1)]
  · rw [h] at hid
    have h2 : ‖s24cPopMap u‖ ^ 2 = 1 := by nlinarith [hpos, hid]
    nlinarith [norm_nonneg (s24cPopMap u)]

lemma s24cPopMap_norm_le_three_iff {u : Euc 2} (hu : u ≠ 0) :
    ‖s24cPopMap u‖ ≤ 3 ↔ (3 / 10 : ℝ) ≤ ‖u - s24cPopC2‖ := by
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hid := s24cPopMap_nine_sub_norm_sq hu
  constructor <;> intro h
  · have h1 : 0 ≤ 9 - ‖s24cPopMap u‖ ^ 2 := by nlinarith [norm_nonneg (s24cPopMap u)]
    have h2 : 0 ≤ ‖u - s24cPopC2‖ ^ 2 - (3 / 10 : ℝ) ^ 2 := by nlinarith [hpos, hid, h1]
    nlinarith [norm_nonneg (u - s24cPopC2)]
  · have h1 : 0 ≤ ‖u - s24cPopC2‖ ^ 2 - (3 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg (u - s24cPopC2)]
    have h2 : 0 ≤ 9 - ‖s24cPopMap u‖ ^ 2 := by nlinarith [hpos, hid, h1]
    nlinarith [norm_nonneg (s24cPopMap u)]

lemma s24cPopMap_norm_eq_three_iff {u : Euc 2} (hu : u ≠ 0) :
    ‖s24cPopMap u‖ = 3 ↔ ‖u - s24cPopC2‖ = 3 / 10 := by
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hid := s24cPopMap_nine_sub_norm_sq hu
  constructor <;> intro h
  · rw [h] at hid
    have h2 : ‖u - s24cPopC2‖ ^ 2 = (3 / 10 : ℝ) ^ 2 := by nlinarith [hpos, hid]
    nlinarith [norm_nonneg (u - s24cPopC2)]
  · rw [h] at hid
    have h2 : ‖s24cPopMap u‖ ^ 2 = 9 := by nlinarith [hpos, hid]
    nlinarith [norm_nonneg (s24cPopMap u)]

lemma s24cPopMap_sub_E2_norm_ge_half_iff {u : Euc 2} (hu : u ≠ 0) :
    (1 / 2 : ℝ) ≤ ‖s24cPopMap u - s24cPopE2‖ ↔ ‖u‖ ≤ 1 := by
  rw [s24cPopMap_sub_E2_norm hu]
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * ‖u‖)
    rw [inv_mul_cancel₀ (by positivity)] at hmul
    linarith
  · rw [le_inv_comm₀ (by norm_num) (by positivity)]
    linarith

lemma s24cPopMap_sub_E2_norm_eq_half_iff {u : Euc 2} (hu : u ≠ 0) :
    ‖s24cPopMap u - s24cPopE2‖ = 1 / 2 ↔ ‖u‖ = 1 := by
  rw [s24cPopMap_sub_E2_norm hu]
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  constructor <;> intro h
  · have hmul := congrArg (fun x => x * (2 * ‖u‖)) h
    rw [inv_mul_cancel₀ (by positivity)] at hmul
    linarith
  · rw [h]; norm_num

/-- Quantitative partner-ray separation on `s24cPopDom2D`:
`1 / 2 ≤ |‖z‖ - 2| + 2 * ‖‖z‖⁻¹ • z - torusBaseE0‖` where `z = s24cPopMap u`. -/
lemma s24cPopMap_partner_ray_sep {u : Euc 2} (hu : u ∈ s24cPopDom2D) :
    (1 / 2 : ℝ) ≤ |‖s24cPopMap u‖ - 2| + 2 * ‖‖s24cPopMap u‖⁻¹ • s24cPopMap u - torusBaseE0‖ := by
  have hu0 : u ≠ 0 := s24cPopDom2D_ne_zero hu
  set z := s24cPopMap u
  have hz1 : 1 ≤ ‖z‖ := (s24cPopMap_norm_ge_one_iff hu0).mpr hu.2.1
  have hzpos : 0 < ‖z‖ := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ ‖z - s24cPopE2‖ :=
    (s24cPopMap_sub_E2_norm_ge_half_iff hu0).mpr hu.1
  have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hE2 : s24cPopE2 = (2 : ℝ) • torusBaseE0 := by
    ext i; fin_cases i <;> simp [s24cPopE2, torusBaseE0]
  have hdecomp : z - s24cPopE2 =
      (‖z‖ - 2) • (‖z‖⁻¹ • z) + (2 : ℝ) • (‖z‖⁻¹ • z - torusBaseE0) := by
    rw [hE2, smul_sub, sub_smul, smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
    abel
  calc
    (1 / 2 : ℝ) ≤ ‖z - s24cPopE2‖ := hhalf
    _ ≤ ‖(‖z‖ - 2) • (‖z‖⁻¹ • z)‖ + ‖(2 : ℝ) • (‖z‖⁻¹ • z - torusBaseE0)‖ := by
      rw [hdecomp]; exact norm_add_le _ _
    _ = |‖z‖ - 2| + 2 * ‖‖z‖⁻¹ • z - torusBaseE0‖ := by
      rw [norm_smul (‖z‖ - 2), norm_smul (2 : ℝ), Real.norm_eq_abs,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hunit, mul_one]

lemma s24cPopMap_contDiffAt {u : Euc 2} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ s24cPopMap u := by
  unfold s24cPopMap
  have hnsq : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) u :=
    (contDiffAt_id.norm ℝ hu).pow 2
  have hden : (2 : ℝ) * ‖u‖ ^ 2 ≠ 0 := by
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu
    positivity
  exact contDiffAt_const.add (((contDiffAt_const.mul hnsq).inv hden).smul contDiffAt_id)

lemma s24cPopInv_contDiffAt {z : Euc 2} (hz : z ≠ s24cPopE2) :
    ContDiffAt ℝ ∞ s24cPopInv z := by
  unfold s24cPopInv
  have hsub_ne : z - s24cPopE2 ≠ 0 := sub_ne_zero.mpr hz
  have hsub : ContDiffAt ℝ ∞ (fun x : Euc 2 => x - s24cPopE2) z :=
    contDiffAt_id.sub contDiffAt_const
  have hnsq : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x - s24cPopE2‖ ^ 2) z :=
    (hsub.norm ℝ hsub_ne).pow 2
  have hden : (2 : ℝ) * ‖z - s24cPopE2‖ ^ 2 ≠ 0 := by
    have : 0 < ‖z - s24cPopE2‖ := norm_pos_iff.mpr hsub_ne
    positivity
  exact ((contDiffAt_const.mul hnsq).inv hden).smul hsub

lemma s24cPopOpen2D_isOpen : IsOpen s24cPopOpen2D := by
  have hne : IsOpen {u : Euc 2 | u ≠ 0} := isOpen_ne
  have hcont : ContinuousOn s24cPopMap {u : Euc 2 | u ≠ 0} := fun u hu =>
    (s24cPopMap_contDiffAt hu).continuousAt.continuousWithinAt
  have hnorm_cont : ContinuousOn (fun u => ‖s24cPopMap u‖) {u : Euc 2 | u ≠ 0} := hcont.norm
  have h1 : IsOpen ({u : Euc 2 | u ≠ 0} ∩ (fun u => ‖s24cPopMap u‖) ⁻¹' Ioi (1 / 2 : ℝ)) :=
    hnorm_cont.isOpen_inter_preimage hne isOpen_Ioi
  have h2 : IsOpen ({u : Euc 2 | u ≠ 0} ∩ (fun u => ‖s24cPopMap u‖) ⁻¹' Iio (7 / 2 : ℝ)) :=
    hnorm_cont.isOpen_inter_preimage hne isOpen_Iio
  have h3 : IsOpen {u : Euc 2 | ‖u‖ < (5 / 4 : ℝ)} := isOpen_lt continuous_norm continuous_const
  convert (h1.inter h2).inter h3 using 1
  ext u
  simp only [s24cPopOpen2D, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, mem_Iio]
  tauto

lemma s24cPopDom2D_subset_open2D : s24cPopDom2D ⊆ s24cPopOpen2D := by
  intro u hu
  have hu0 : u ≠ 0 := s24cPopDom2D_ne_zero hu
  have h1 : 1 ≤ ‖s24cPopMap u‖ := (s24cPopMap_norm_ge_one_iff hu0).mpr hu.2.1
  have h3 : ‖s24cPopMap u‖ ≤ 3 := (s24cPopMap_norm_le_three_iff hu0).mpr hu.2.2
  exact ⟨hu0, by linarith [hu.1], by linarith, by linarith⟩

lemma s24cPopDom2D_isCompact : IsCompact s24cPopDom2D := by
  refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset ?_ (fun u hu =>
    mem_closedBall_zero_iff.mpr hu.1)
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

lemma s24cPopInv_puncture1_mem {σ : Euc 2} (hσ : ‖σ‖ = 1) :
    s24cPopInv σ ∈ s24cPopDom2D ∧ ‖s24cPopInv σ - s24cPopC1‖ = 1 / 6 ∧
    s24cPopMap (s24cPopInv σ) = σ := by
  have hne : σ ≠ s24cPopE2 := by
    intro hEq
    have h := congrArg norm hEq
    rw [hσ, s24cPopE2_norm] at h
    norm_num at h
  have hmap : s24cPopMap (s24cPopInv σ) = σ := s24cPopMap_rightInv hne
  have hu0 : s24cPopInv σ ≠ 0 := s24cPopInv_ne_zero hne
  have hdist : (1 : ℝ) ≤ ‖σ - s24cPopE2‖ := by
    have htri := norm_sub_norm_le s24cPopE2 σ
    rw [s24cPopE2_norm, hσ, norm_sub_rev] at htri
    linarith
  have hnorm_le : ‖s24cPopInv σ‖ ≤ 1 := by
    rw [s24cPopInv_norm hne, inv_le_one₀ (by linarith)]
    linarith
  have hc1 : ‖s24cPopInv σ - s24cPopC1‖ = 1 / 6 :=
    (s24cPopMap_norm_eq_one_iff hu0).mp (by rw [hmap, hσ])
  have hc2 : (3 / 10 : ℝ) ≤ ‖s24cPopInv σ - s24cPopC2‖ :=
    (s24cPopMap_norm_le_three_iff hu0).mp (by rw [hmap, hσ]; norm_num)
  exact ⟨⟨hnorm_le, hc1.ge, hc2⟩, hc1, hmap⟩

lemma s24cPopInv_puncture2_mem {σ : Euc 2} (hσ : ‖σ‖ = 1) :
    s24cPopInv ((3 : ℝ) • σ) ∈ s24cPopDom2D ∧ ‖s24cPopInv ((3 : ℝ) • σ) - s24cPopC2‖ = 3 / 10 ∧
    s24cPopMap (s24cPopInv ((3 : ℝ) • σ)) = (3 : ℝ) • σ := by
  have h3σ : ‖(3 : ℝ) • σ‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hσ, mul_one]
  have hne : (3 : ℝ) • σ ≠ s24cPopE2 := by
    intro hEq
    have h := congrArg norm hEq
    rw [h3σ, s24cPopE2_norm] at h
    norm_num at h
  have hmap : s24cPopMap (s24cPopInv ((3 : ℝ) • σ)) = (3 : ℝ) • σ := s24cPopMap_rightInv hne
  have hu0 : s24cPopInv ((3 : ℝ) • σ) ≠ 0 := s24cPopInv_ne_zero hne
  have hdist : (1 : ℝ) ≤ ‖(3 : ℝ) • σ - s24cPopE2‖ := by
    have htri := norm_sub_norm_le ((3 : ℝ) • σ) s24cPopE2
    rw [h3σ, s24cPopE2_norm] at htri
    linarith
  have hnorm_le : ‖s24cPopInv ((3 : ℝ) • σ)‖ ≤ 1 := by
    rw [s24cPopInv_norm hne, inv_le_one₀ (by linarith)]
    linarith
  have hc1 : (1 / 6 : ℝ) ≤ ‖s24cPopInv ((3 : ℝ) • σ) - s24cPopC1‖ :=
    (s24cPopMap_norm_ge_one_iff hu0).mp (by rw [hmap, h3σ]; norm_num)
  have hc2 : ‖s24cPopInv ((3 : ℝ) • σ) - s24cPopC2‖ = 3 / 10 :=
    (s24cPopMap_norm_eq_three_iff hu0).mp (by rw [hmap, h3σ])
  exact ⟨⟨hnorm_le, hc1, hc2.ge⟩, hc2, hmap⟩

end PopModel2D

/-! ## Section 3: Exact 4D Exterior Pair-of-Pants Embedding (`s24cPopTorus4D`) -/

section PopModel4D

/-- Closed 4D pair-of-pants domain `s24cPopDom2D × ClosedD2` inside `Euc4`. -/
def s24cPopDom4D : Set Euc4 :=
  {p : Euc4 | (euc4ToEuc2Prod p).1 ∈ s24cPopDom2D ∧ ‖(euc4ToEuc2Prod p).2‖ ≤ 1}

/-- Open 4D neighborhood `s24cPopOpen2D × B(0, 3/2)` of `s24cPopDom4D` inside `Euc4`. -/
def s24cPopOpen4D : Set Euc4 :=
  {p : Euc4 | (euc4ToEuc2Prod p).1 ∈ s24cPopOpen2D ∧ ‖(euc4ToEuc2Prod p).2‖ < 3 / 2}

lemma s24cPopOpen4D_isOpen : IsOpen s24cPopOpen4D := by
  have h1 : IsOpen ((fun p : Euc4 => (euc4ToEuc2Prod p).1) ⁻¹' s24cPopOpen2D) :=
    s24cPopOpen2D_isOpen.preimage (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)
  have h2 : IsOpen {p : Euc4 | ‖(euc4ToEuc2Prod p).2‖ < (3 / 2 : ℝ)} :=
    isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const
  exact h1.inter h2

lemma s24cPopDom4D_subset_open4D : s24cPopDom4D ⊆ s24cPopOpen4D :=
  fun _ hp => ⟨s24cPopDom2D_subset_open2D hp.1, by linarith [hp.2]⟩

lemma s24cPopDom4D_isCompact : IsCompact s24cPopDom4D := by
  have hEq : s24cPopDom4D = euc2ProdToEuc4 '' (s24cPopDom2D ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext p
    constructor
    · intro hp
      exact ⟨euc4ToEuc2Prod p, ⟨hp.1, mem_closedBall_zero_iff.mpr hp.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod p⟩
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact ⟨by simpa using hu, by simpa [mem_closedBall_zero_iff] using hw⟩
  rw [hEq]
  exact (s24cPopDom2D_isCompact.prod (isCompact_closedBall (0 : Euc 2) 1)).image
    contDiff_euc2ProdToEuc4.continuous

/-- **Unified 4D Exterior Pair-of-Pants Embedding (`s24cPopTorus4D`)** in `torusThickMap`
coordinates for BOTH `side = false` (`A`-cap partner) and `side = true` (`B`-cap partner):
- `side = false`: `(u, w) ↦ torusThickMap (rotAngle2D (δ_θ * w 0) θ_0) (rotAngle2D (δ_φ * (‖z‖ - 2)) φ_0) ((1 + r₀ + δ_r * w 1) • (‖z‖⁻¹ • z))`
- `side = true`:  `(u, w) ↦ torusThickMap (rotAngle2D (δ_θ * (‖z‖ - 2)) θ_0) (rotAngle2D (δ_φ * w 0) φ_0) ((1 + r₀ + δ_r * w 1) • (-(‖z‖⁻¹ • z)))`
where `z = s24cPopMap u`. -/
def s24cPopTorus4D (side : Bool) (θ_0 φ_0 : Euc 2) (δ_θ δ_φ r₀ δ_r : ℝ) (p : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod p).1
  let w := (euc4ToEuc2Prod p).2
  let z := s24cPopMap u
  let dir : Euc 2 := ‖z‖⁻¹ • z
  if side then
    torusThickMap
      (rotAngle2D (δ_θ * (‖z‖ - 2)) θ_0)
      (rotAngle2D (δ_φ * w 0) φ_0)
      ((1 + r₀ + δ_r * w 1) • (-dir))
  else
    torusThickMap
      (rotAngle2D (δ_θ * w 0) θ_0)
      (rotAngle2D (δ_φ * (‖z‖ - 2)) φ_0)
      ((1 + r₀ + δ_r * w 1) • dir)

/-- Explicit `C^∞` left inverse of `s24cPopTorus4D` on its image of `s24cPopOpen4D`. -/
def s24cPopTorus4DInv (side : Bool) (θ_0 φ_0 : Euc 2) (δ_θ δ_φ r₀ δ_r : ℝ) (y : Euc4) : Euc4 :=
  let θ := torusThickInvTheta y
  let φ := torusThickInvPhi y
  let v := torusThickInvV y
  if side then
    let w0 := Real.arcsin (s24cSinProj φ_0 φ) / δ_φ
    let w1 := (‖v‖ - (1 + r₀)) / δ_r
    let ρz := 2 + Real.arcsin (s24cSinProj θ_0 θ) / δ_θ
    let z := (-(ρz * ‖v‖⁻¹)) • v
    euc2ProdToEuc4 (s24cPopInv z, WithLp.toLp 2 ![w0, w1])
  else
    let w0 := Real.arcsin (s24cSinProj θ_0 θ) / δ_θ
    let w1 := (‖v‖ - (1 + r₀)) / δ_r
    let ρz := 2 + Real.arcsin (s24cSinProj φ_0 φ) / δ_φ
    let z := (ρz * ‖v‖⁻¹) • v
    euc2ProdToEuc4 (s24cPopInv z, WithLp.toLp 2 ![w0, w1])

/-- Admissible parameter bundle for `s24cPopTorus4D` ensuring `1 < ‖v‖ < 9/8` and all rotation
angles strictly inside `(-3/4, 3/4)` across the entire open domain `s24cPopOpen4D`. -/
structure S24CPopParams (θ_0 φ_0 : Euc 2) (δ_θ δ_φ r₀ δ_r : ℝ) : Prop where
  hθ0 : ‖θ_0‖ = 1
  hφ0 : ‖φ_0‖ = 1
  hδθ0 : 0 < δ_θ
  hδθ_le : δ_θ ≤ 1 / 2
  hδφ0 : 0 < δ_φ
  hδφ_le : δ_φ ≤ 1 / 2
  hr₀0 : 0 < r₀
  hδr0 : 0 < δ_r
  hδr_lo : 2 * δ_r < r₀
  hδr_hi : r₀ + 2 * δ_r < 1 / 8

/-- Exact recovery of `(torusThickInvTheta, torusThickInvPhi, torusThickInvV)` and membership
in `torusThickOpenDom` on the entire open neighborhood `s24cPopOpen4D`. -/
lemma s24cPopTorus4D_torusThickInv {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hmem : p ∈ s24cPopOpen4D) :
    let u := (euc4ToEuc2Prod p).1
    let w := (euc4ToEuc2Prod p).2
    let z := s24cPopMap u
    let dir : Euc 2 := ‖z‖⁻¹ • z
    let y := s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p
    y ∈ torusThickOpenDom ∧
    (1 < 1 + r₀ + δ_r * w 1 ∧ 1 + r₀ + δ_r * w 1 < 9 / 8) ∧
    (if side then
      torusThickInvTheta y = rotAngle2D (δ_θ * (‖z‖ - 2)) θ_0 ∧
      torusThickInvPhi y = rotAngle2D (δ_φ * w 0) φ_0 ∧
      torusThickInvV y = (1 + r₀ + δ_r * w 1) • (-dir)
    else
      torusThickInvTheta y = rotAngle2D (δ_θ * w 0) θ_0 ∧
      torusThickInvPhi y = rotAngle2D (δ_φ * (‖z‖ - 2)) φ_0 ∧
      torusThickInvV y = (1 + r₀ + δ_r * w 1) • dir) := by
  dsimp only
  set u := (euc4ToEuc2Prod p).1
  set w := (euc4ToEuc2Prod p).2
  set z := s24cPopMap u
  have hzpos : 0 < ‖z‖ := by linarith [hmem.1.2.2.1]
  have hdir_norm : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hw1 : |w 1| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans_lt hmem.2
  have hrad_lo : 1 < 1 + r₀ + δ_r * w 1 := by
    have := (abs_lt.mp hw1).1
    nlinarith [hp.hδr0, hp.hδr_lo]
  have hrad_hi : 1 + r₀ + δ_r * w 1 < 9 / 8 := by
    have := (abs_lt.mp hw1).2
    nlinarith [hp.hδr0, hp.hδr_hi]
  have hv_norm_pos : ‖(1 + r₀ + δ_r * w 1) • (‖z‖⁻¹ • z)‖ = 1 + r₀ + δ_r * w 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one]
  have hv_norm_neg : ‖(1 + r₀ + δ_r * w 1) • (-(‖z‖⁻¹ • z))‖ = 1 + r₀ + δ_r * w 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, hdir_norm, mul_one]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, s24cPopTorus4D]
    have hθ : ‖rotAngle2D (δ_θ * w 0) θ_0‖ = 1 := by rw [norm_rotAngle2D, hp.hθ0]
    have hφ : ‖rotAngle2D (δ_φ * (‖z‖ - 2)) φ_0‖ = 1 := by rw [norm_rotAngle2D, hp.hφ0]
    have hv0 : |((1 + r₀ + δ_r * w 1) • (‖z‖⁻¹ • z)) 0| < 2 :=
      (s24c_euc2_abs_apply_le _ 0).trans_lt (by rw [hv_norm_pos]; linarith)
    have hv1 : |((1 + r₀ + δ_r * w 1) • (‖z‖⁻¹ • z)) 1| < 2 :=
      (s24c_euc2_abs_apply_le _ 1).trans_lt (by rw [hv_norm_pos]; linarith)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    exact ⟨hdom, ⟨hrad_lo, hrad_hi⟩, h1, h2, h3⟩
  · simp only [↓reduceIte, s24cPopTorus4D]
    have hθ : ‖rotAngle2D (δ_θ * (‖z‖ - 2)) θ_0‖ = 1 := by rw [norm_rotAngle2D, hp.hθ0]
    have hφ : ‖rotAngle2D (δ_φ * w 0) φ_0‖ = 1 := by rw [norm_rotAngle2D, hp.hφ0]
    have hv0 : |((1 + r₀ + δ_r * w 1) • (-(‖z‖⁻¹ • z))) 0| < 2 :=
      (s24c_euc2_abs_apply_le _ 0).trans_lt (by rw [hv_norm_neg]; linarith)
    have hv1 : |((1 + r₀ + δ_r * w 1) • (-(‖z‖⁻¹ • z))) 1| < 2 :=
      (s24c_euc2_abs_apply_le _ 1).trans_lt (by rw [hv_norm_neg]; linarith)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    exact ⟨hdom, ⟨hrad_lo, hrad_hi⟩, h1, h2, h3⟩

/-- Strict exterior shell norm bounds `‖torusThickInvV (s24cPopTorus4D ...)‖ = 1 + r₀ + δ_r * w 1 ∈ (1, 9/8)`. -/
lemma s24cPopTorus4D_v_norm_eq {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hmem : p ∈ s24cPopOpen4D) :
    ‖torusThickInvV (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p)‖ =
      1 + r₀ + δ_r * (euc4ToEuc2Prod p).2 1 ∧
    1 < ‖torusThickInvV (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p)‖ ∧
    ‖torusThickInvV (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p)‖ < 9 / 8 := by
  obtain ⟨_, ⟨hrad_lo, hrad_hi⟩, hrec⟩ := s24cPopTorus4D_torusThickInv (side := side) hp hmem
  have hzpos : 0 < ‖s24cPopMap (euc4ToEuc2Prod p).1‖ := by linarith [hmem.1.2.2.1]
  have hdir_norm : ‖‖s24cPopMap (euc4ToEuc2Prod p).1‖⁻¹ • s24cPopMap (euc4ToEuc2Prod p).1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hveq : ‖torusThickInvV (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p)‖ =
      1 + r₀ + δ_r * (euc4ToEuc2Prod p).2 1 := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrec
      rw [hrec.2.2, norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one]
    · simp only [↓reduceIte] at hrec
      rw [hrec.2.2, norm_smul, Real.norm_of_nonneg (by linarith), norm_neg, hdir_norm, mul_one]
  exact ⟨hveq, hveq.symm ▸ hrad_lo, hveq.symm ▸ hrad_hi⟩

/-- **100% Disjointness from `modelPuncturedTorus4D`**: every point of `s24cPopTorus4D '' s24cPopOpen4D`
has `‖torusThickInvV y‖ > 1`, whereas every point of `modelPuncturedTorus4D` has `‖torusThickInvV y‖ ≤ 1`. -/
theorem s24cPopTorus4D_disjoint_modelPuncturedTorus4D
    {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r) :
    Disjoint (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r '' s24cPopOpen4D) modelPuncturedTorus4D := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hmem, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
  have hgt := (s24cPopTorus4D_v_norm_eq (side := side) hp hmem).2.1
  have hle : ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ ≤ 1 := by
    rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2]
    exact mem_closedBall_zero_iff.mp v.2
  rw [← hEq] at hgt
  linarith

/-- **Pairwise Disjointness Across Disjoint Radial Layers (A/A, B/B, OR A/B!)**:
if `|r₀₁ - r₀₂| > δ_r₁ + δ_r₂`, the two 4D pair-of-pants embeddings on `s24cPopDom4D` are
100% disjoint regardless of sides `side₁, side₂` or base angles `θ₁, φ₁, θ₂, φ₂`! -/
theorem s24cPopTorus4D_pairwise_disjoint_layers
    {side₁ side₂ : Bool} {θ₁ φ₁ θ₂ φ₂ : Euc 2} {δθ₁ δφ₁ r₀₁ δr₁ δθ₂ δφ₂ r₀₂ δr₂ : ℝ}
    (hp₁ : S24CPopParams θ₁ φ₁ δθ₁ δφ₁ r₀₁ δr₁)
    (hp₂ : S24CPopParams θ₂ φ₂ δθ₂ δφ₂ r₀₂ δr₂)
    (hsep : δr₁ + δr₂ < |r₀₁ - r₀₂|) :
    Disjoint (s24cPopTorus4D side₁ θ₁ φ₁ δθ₁ δφ₁ r₀₁ δr₁ '' s24cPopDom4D)
             (s24cPopTorus4D side₂ θ₂ φ₂ δθ₂ δφ₂ r₀₂ δr₂ '' s24cPopDom4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, hp1, rfl⟩ ⟨p₂, hp2, hEq⟩
  have hn1 := (s24cPopTorus4D_v_norm_eq (side := side₁) hp₁ (s24cPopDom4D_subset_open4D hp1)).1
  have hn2 := (s24cPopTorus4D_v_norm_eq (side := side₂) hp₂ (s24cPopDom4D_subset_open4D hp2)).1
  rw [← hEq] at hn1
  have hw1 : |(euc4ToEuc2Prod p₁).2 1| ≤ 1 :=
    (s24c_euc2_abs_apply_le _ 1).trans hp1.2
  have hw2 : |(euc4ToEuc2Prod p₂).2 1| ≤ 1 :=
    (s24c_euc2_abs_apply_le _ 1).trans hp2.2
  have h1 := abs_le.mp hw1
  have h2 := abs_le.mp hw2
  rcases lt_or_ge (r₀₁ - r₀₂) 0 with hlt | hge
  · rw [abs_of_neg hlt] at hsep
    nlinarith [hp₁.hδr0, hp₂.hδr0]
  · rw [abs_of_nonneg hge] at hsep
    nlinarith [hp₁.hδr0, hp₂.hδr0]

/-- **Exact Left Inverse on `s24cPopOpen4D`**: `s24cPopTorus4DInv (s24cPopTorus4D p) = p`. -/
theorem s24cPopTorus4DInv_leftInverse
    {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hmem : p ∈ s24cPopOpen4D) :
    s24cPopTorus4DInv side θ_0 φ_0 δ_θ δ_φ r₀ δ_r
      (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p) = p := by
  set u := (euc4ToEuc2Prod p).1
  set w := (euc4ToEuc2Prod p).2
  set z := s24cPopMap u
  have hu0 : u ≠ 0 := hmem.1.1
  have hzpos : 0 < ‖z‖ := by linarith [hmem.1.2.2.1]
  have hz_abs : |‖z‖ - 2| < 3 / 2 := abs_lt.mpr ⟨by linarith [hmem.1.2.2.1], by linarith [hmem.1.2.2.2]⟩
  have hw0 : |w 0| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_lt hmem.2
  have hθ_ang_w : |δ_θ * w 0| < 3 / 4 := by
    rw [abs_mul, abs_of_pos hp.hδθ0]
    nlinarith [hp.hδθ_le, hw0, abs_nonneg (w 0)]
  have hφ_ang_z : |δ_φ * (‖z‖ - 2)| < 3 / 4 := by
    rw [abs_mul, abs_of_pos hp.hδφ0]
    nlinarith [hp.hδφ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
  have hθ_ang_z : |δ_θ * (‖z‖ - 2)| < 3 / 4 := by
    rw [abs_mul, abs_of_pos hp.hδθ0]
    nlinarith [hp.hδθ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
  have hφ_ang_w : |δ_φ * w 0| < 3 / 4 := by
    rw [abs_mul, abs_of_pos hp.hδφ0]
    nlinarith [hp.hδφ_le, hw0, abs_nonneg (w 0)]
  obtain ⟨_, ⟨hrad_lo, _⟩, hrec⟩ := s24cPopTorus4D_torusThickInv (side := side) hp hmem
  have hv_norm := (s24cPopTorus4D_v_norm_eq (side := side) hp hmem).1
  have hrad_pos : 0 < 1 + r₀ + δ_r * w 1 := by linarith
  have hw_vec : (WithLp.toLp 2 ![w 0, w 1] : Euc 2) = w := by
    ext i; fin_cases i <;> simp
  unfold s24cPopTorus4DInv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrec ⊢
    rw [hrec.1, hrec.2.1, hv_norm, hrec.2.2]
    rw [s24cSinProj_rotAngle2D hp.hθ0, s24cSinProj_rotAngle2D hp.hφ0]
    have hθ_lo : -(Real.pi / 2) ≤ δ_θ * (euc4ToEuc2Prod p).2 0 := by
      have := (abs_lt.mp hθ_ang_w).1; dsimp only [w] at this; linarith [Real.two_le_pi]
    have hθ_hi : δ_θ * (euc4ToEuc2Prod p).2 0 ≤ Real.pi / 2 := by
      have := (abs_lt.mp hθ_ang_w).2; dsimp only [w] at this; linarith [Real.two_le_pi]
    have hφ_lo : -(Real.pi / 2) ≤ δ_φ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) := by
      have := (abs_lt.mp hφ_ang_z).1; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    have hφ_hi : δ_φ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) ≤ Real.pi / 2 := by
      have := (abs_lt.mp hφ_ang_z).2; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    rw [Real.arcsin_sin hθ_lo hθ_hi, Real.arcsin_sin hφ_lo hφ_hi]
    have hw0_eq : δ_θ * w 0 / δ_θ = w 0 := mul_div_cancel_left₀ (w 0) hp.hδθ0.ne'
    have hw1_eq : (1 + r₀ + δ_r * w 1 - (1 + r₀)) / δ_r = w 1 := by
      field_simp [hp.hδr0.ne']; ring
    have hρz_eq : 2 + δ_φ * (‖z‖ - 2) / δ_φ = ‖z‖ := by
      rw [mul_div_cancel_left₀ _ hp.hδφ0.ne']; ring
    rw [hw0_eq, hw1_eq, hρz_eq, smul_smul, smul_smul]
    have hsc : ‖z‖ * (1 + r₀ + δ_r * w 1)⁻¹ * (1 + r₀ + δ_r * w 1) * ‖z‖⁻¹ = 1 := by
      field_simp [hrad_pos.ne', hzpos.ne']
    rw [hsc, one_smul, s24cPopInv_leftInv hu0, hw_vec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  · simp only [↓reduceIte] at hrec ⊢
    rw [hrec.1, hrec.2.1, hv_norm, hrec.2.2]
    rw [s24cSinProj_rotAngle2D hp.hθ0, s24cSinProj_rotAngle2D hp.hφ0]
    have hφ_lo : -(Real.pi / 2) ≤ δ_φ * (euc4ToEuc2Prod p).2 0 := by
      have := (abs_lt.mp hφ_ang_w).1; dsimp only [w] at this; linarith [Real.two_le_pi]
    have hφ_hi : δ_φ * (euc4ToEuc2Prod p).2 0 ≤ Real.pi / 2 := by
      have := (abs_lt.mp hφ_ang_w).2; dsimp only [w] at this; linarith [Real.two_le_pi]
    have hθ_lo : -(Real.pi / 2) ≤ δ_θ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) := by
      have := (abs_lt.mp hθ_ang_z).1; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    have hθ_hi : δ_θ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) ≤ Real.pi / 2 := by
      have := (abs_lt.mp hθ_ang_z).2; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    rw [Real.arcsin_sin hφ_lo hφ_hi, Real.arcsin_sin hθ_lo hθ_hi]
    have hw0_eq : δ_φ * w 0 / δ_φ = w 0 := mul_div_cancel_left₀ (w 0) hp.hδφ0.ne'
    have hw1_eq : (1 + r₀ + δ_r * w 1 - (1 + r₀)) / δ_r = w 1 := by
      field_simp [hp.hδr0.ne']; ring
    have hρz_eq : 2 + δ_θ * (‖z‖ - 2) / δ_θ = ‖z‖ := by
      rw [mul_div_cancel_left₀ _ hp.hδθ0.ne']; ring
    rw [hw0_eq, hw1_eq, hρz_eq, neg_smul, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul]
    have hsc : ‖z‖ * (1 + r₀ + δ_r * w 1)⁻¹ * (1 + r₀ + δ_r * w 1) * ‖z‖⁻¹ = 1 := by
      field_simp [hrad_pos.ne', hzpos.ne']
    rw [hsc, one_smul, s24cPopInv_leftInv hu0, hw_vec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p

/-- Global injectivity of `s24cPopTorus4D` on `s24cPopOpen4D` (hence on `s24cPopDom4D`). -/
theorem s24cPopTorus4D_injOn {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r) :
    Set.InjOn (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r) s24cPopOpen4D := by
  intro p₁ hp₁ p₂ hp₂ hEq
  have h1 := s24cPopTorus4DInv_leftInverse (side := side) hp hp₁
  have h2 := s24cPopTorus4DInv_leftInverse (side := side) hp hp₂
  rw [← h1, hEq, h2]

/-- `C^∞` smoothness of `s24cPopTorus4D` on `s24cPopOpen4D`. -/
theorem s24cPopTorus4D_contDiffOn {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ} :
    ContDiffOn ℝ ∞ (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r) s24cPopOpen4D := by
  intro p hmem
  apply ContDiffAt.contDiffWithinAt
  have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
  have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
  have hw0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
  have hw1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
  have hz_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => s24cPopMap (euc4ToEuc2Prod q).1) p :=
    ContDiffAt.comp (g := s24cPopMap) p (s24cPopMap_contDiffAt hmem.1.1) hu_cd
  have hzne : s24cPopMap (euc4ToEuc2Prod p).1 ≠ 0 := by
    intro h0; have := hmem.1.2.2.1; rw [h0, norm_zero] at this; linarith
  have hznorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖s24cPopMap (euc4ToEuc2Prod q).1‖) p :=
    hz_cd.norm ℝ hzne
  have hdir_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
      ‖s24cPopMap (euc4ToEuc2Prod q).1‖⁻¹ • s24cPopMap (euc4ToEuc2Prod q).1) p :=
    (hznorm_cd.inv (norm_ne_zero_iff.mpr hzne)).smul hz_cd
  have hrad_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => 1 + r₀ + δ_r * (euc4ToEuc2Prod q).2 1) p :=
    contDiffAt_const.add (contDiffAt_const.mul hw1_cd)
  have hbuild : ∀ (fθ fφ fv : Euc4 → Euc 2),
      ContDiffAt ℝ ∞ fθ p → ContDiffAt ℝ ∞ fφ p → ContDiffAt ℝ ∞ fv p →
      ContDiffAt ℝ ∞ (fun q => torusThickMap (fθ q) (fφ q) (fv q)) p := by
    intro fθ fφ fv h1 h2 h3
    unfold torusThickMap
    have hc0 : ContDiffAt ℝ ∞ (fun q => 1 + (1 / 4 : ℝ) * fv q 0) p :=
      contDiffAt_const.add (contDiffAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p h3))
    have hc1 : ContDiffAt ℝ ∞ (fun q => 1 + (1 / 4 : ℝ) * fv q 1) p :=
      contDiffAt_const.add (contDiffAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p h3))
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp p ((hc0.smul h1).prodMk (hc1.smul h2))
  unfold s24cPopTorus4D
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hbuild _ _ _
      ((s24c_contDiff_rotAngle2D_var θ_0).contDiffAt.comp p (contDiffAt_const.mul hw0_cd))
      ((s24c_contDiff_rotAngle2D_var φ_0).contDiffAt.comp p
        (contDiffAt_const.mul (hznorm_cd.sub contDiffAt_const)))
      (hrad_cd.smul hdir_cd)
  · simp only [↓reduceIte]
    exact hbuild _ _ _
      ((s24c_contDiff_rotAngle2D_var θ_0).contDiffAt.comp p
        (contDiffAt_const.mul (hznorm_cd.sub contDiffAt_const)))
      ((s24c_contDiff_rotAngle2D_var φ_0).contDiffAt.comp p (contDiffAt_const.mul hw0_cd))
      (hrad_cd.smul hdir_cd.neg)

/-- `C^∞` smoothness of `s24cPopTorus4DInv` at `s24cPopTorus4D p` for every `p ∈ s24cPopOpen4D`. -/
lemma s24cPopTorus4DInv_contDiffAt {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hmem : p ∈ s24cPopOpen4D) :
    ContDiffAt ℝ ∞ (s24cPopTorus4DInv side θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
      (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p) := by
  set y := s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p
  set u := (euc4ToEuc2Prod p).1
  set w := (euc4ToEuc2Prod p).2
  set z := s24cPopMap u
  obtain ⟨hdom, ⟨hrad_lo, _⟩, hrec⟩ := s24cPopTorus4D_torusThickInv (side := side) hp hmem
  have hv_norm := (s24cPopTorus4D_v_norm_eq (side := side) hp hmem).1
  have hvne : torusThickInvV y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm; linarith
  have hinv_cd : ContDiffAt ℝ ∞
      (fun q : Euc4 => (torusThickInvTheta q, torusThickInvPhi q, torusThickInvV q)) y :=
    contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hθ_cd : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiff_fst.contDiffAt.comp y hinv_cd
  have hφ_cd : ContDiffAt ℝ ∞ torusThickInvPhi y :=
    (contDiff_fst.comp contDiff_snd).contDiffAt.comp y hinv_cd
  have hv_cd : ContDiffAt ℝ ∞ torusThickInvV y :=
    (contDiff_snd.comp contDiff_snd).contDiffAt.comp y hinv_cd
  have hvnorm_cd : ContDiffAt ℝ ∞ (fun q => ‖torusThickInvV q‖) y := hv_cd.norm ℝ hvne
  have hw1_cd : ContDiffAt ℝ ∞ (fun q => (‖torusThickInvV q‖ - (1 + r₀)) / δ_r) y :=
    (hvnorm_cd.sub contDiffAt_const).div_const δ_r
  have hsin_lt : ∀ {t : ℝ}, |t| < 3 / 4 → Real.sin t ≠ -1 ∧ Real.sin t ≠ 1 := fun {t} ht => by
    have habs : |Real.sin t| < 1 := (Real.abs_sin_le_abs).trans_lt (by linarith)
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hz_abs : |‖z‖ - 2| < 3 / 2 := abs_lt.mpr ⟨by linarith [hmem.1.2.2.1], by linarith [hmem.1.2.2.2]⟩
  have hw0 : |w 0| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_lt hmem.2
  have hzpos : 0 < ‖z‖ := by linarith [hmem.1.2.2.1]
  have hrad_pos : 0 < 1 + r₀ + δ_r * w 1 := by linarith
  have hpair_cd : ∀ (g1 g2 : Euc4 → ℝ),
      ContDiffAt ℝ ∞ g1 y → ContDiffAt ℝ ∞ g2 y →
      ContDiffAt ℝ ∞ (fun q => (WithLp.toLp 2 ![g1 q, g2 q] : Euc 2)) y := by
    intro g1 g2 hg1 hg2
    have hEq : (fun q => (WithLp.toLp 2 ![g1 q, g2 q] : Euc 2)) = fun q =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
          match i with | ⟨0, _⟩ => g1 q | ⟨1, _⟩ => g2 q) := by
      funext q; ext i; fin_cases i <;> simp
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact hg1
    · exact hg2
  unfold s24cPopTorus4DInv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrec ⊢
    have hθ_ang : |δ_θ * w 0| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hp.hδθ0]; nlinarith [hp.hδθ_le, hw0, abs_nonneg (w 0)]
    have hφ_ang : |δ_φ * (‖z‖ - 2)| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hp.hδφ0]; nlinarith [hp.hδφ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
    have hspθ : s24cSinProj θ_0 (torusThickInvTheta y) = Real.sin (δ_θ * w 0) := by
      rw [hrec.1, s24cSinProj_rotAngle2D hp.hθ0]
    have hspφ : s24cSinProj φ_0 (torusThickInvPhi y) = Real.sin (δ_φ * (‖z‖ - 2)) := by
      rw [hrec.2.1, s24cSinProj_rotAngle2D hp.hφ0]
    have hw0_cd : ContDiffAt ℝ ∞ (fun q => Real.arcsin (s24cSinProj θ_0 (torusThickInvTheta q)) / δ_θ) y :=
      ((Real.contDiffAt_arcsin
        (by change s24cSinProj θ_0 (torusThickInvTheta y) ≠ -1; rw [hspθ]; exact (hsin_lt hθ_ang).1)
        (by change s24cSinProj θ_0 (torusThickInvTheta y) ≠ 1; rw [hspθ]; exact (hsin_lt hθ_ang).2)).comp y
        ((s24c_contDiff_sinProj θ_0).contDiffAt.comp y hθ_cd)).div_const δ_θ
    have hρz_cd : ContDiffAt ℝ ∞ (fun q => 2 + Real.arcsin (s24cSinProj φ_0 (torusThickInvPhi q)) / δ_φ) y :=
      contDiffAt_const.add
        (((Real.contDiffAt_arcsin
          (by change s24cSinProj φ_0 (torusThickInvPhi y) ≠ -1; rw [hspφ]; exact (hsin_lt hφ_ang).1)
          (by change s24cSinProj φ_0 (torusThickInvPhi y) ≠ 1; rw [hspφ]; exact (hsin_lt hφ_ang).2)).comp y
          ((s24c_contDiff_sinProj φ_0).contDiffAt.comp y hφ_cd)).div_const δ_φ)
    have hzrec_cd : ContDiffAt ℝ ∞ (fun q =>
        ((2 + Real.arcsin (s24cSinProj φ_0 (torusThickInvPhi q)) / δ_φ) * ‖torusThickInvV q‖⁻¹) •
          torusThickInvV q) y :=
      (hρz_cd.mul (hvnorm_cd.inv (norm_ne_zero_iff.mpr hvne))).smul hv_cd
    have hφ_lo : -(Real.pi / 2) ≤ δ_φ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) := by
      have := (abs_lt.mp hφ_ang).1; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    have hφ_hi : δ_φ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) ≤ Real.pi / 2 := by
      have := (abs_lt.mp hφ_ang).2; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    have hzrec_val : ((2 + Real.arcsin (s24cSinProj φ_0 (torusThickInvPhi y)) / δ_φ) *
        ‖torusThickInvV y‖⁻¹) • torusThickInvV y = z := by
      rw [hspφ, Real.arcsin_sin hφ_lo hφ_hi,
        mul_div_cancel_left₀ _ hp.hδφ0.ne', hv_norm, hrec.2.2, smul_smul, smul_smul]
      have hsc : (2 + (‖z‖ - 2)) * (1 + r₀ + δ_r * w 1)⁻¹ * (1 + r₀ + δ_r * w 1) * ‖z‖⁻¹ = 1 := by
        field_simp [hrad_pos.ne', hzpos.ne']; ring
      rw [hsc, one_smul]
    have hinvu_cd : ContDiffAt ℝ ∞ (fun q =>
        s24cPopInv (((2 + Real.arcsin (s24cSinProj φ_0 (torusThickInvPhi q)) / δ_φ) *
          ‖torusThickInvV q‖⁻¹) • torusThickInvV q)) y :=
      (s24cPopInv_contDiffAt (hzrec_val.symm ▸ s24cPopMap_ne_E2 hmem.1.1)).comp y hzrec_cd
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hinvu_cd.prodMk (hpair_cd _ _ hw0_cd hw1_cd))
  · simp only [↓reduceIte] at hrec ⊢
    have hφ_ang : |δ_φ * w 0| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hp.hδφ0]; nlinarith [hp.hδφ_le, hw0, abs_nonneg (w 0)]
    have hθ_ang : |δ_θ * (‖z‖ - 2)| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hp.hδθ0]; nlinarith [hp.hδθ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
    have hspθ : s24cSinProj θ_0 (torusThickInvTheta y) = Real.sin (δ_θ * (‖z‖ - 2)) := by
      rw [hrec.1, s24cSinProj_rotAngle2D hp.hθ0]
    have hspφ : s24cSinProj φ_0 (torusThickInvPhi y) = Real.sin (δ_φ * w 0) := by
      rw [hrec.2.1, s24cSinProj_rotAngle2D hp.hφ0]
    have hw0_cd : ContDiffAt ℝ ∞ (fun q => Real.arcsin (s24cSinProj φ_0 (torusThickInvPhi q)) / δ_φ) y :=
      ((Real.contDiffAt_arcsin
        (by change s24cSinProj φ_0 (torusThickInvPhi y) ≠ -1; rw [hspφ]; exact (hsin_lt hφ_ang).1)
        (by change s24cSinProj φ_0 (torusThickInvPhi y) ≠ 1; rw [hspφ]; exact (hsin_lt hφ_ang).2)).comp y
        ((s24c_contDiff_sinProj φ_0).contDiffAt.comp y hφ_cd)).div_const δ_φ
    have hρz_cd : ContDiffAt ℝ ∞ (fun q => 2 + Real.arcsin (s24cSinProj θ_0 (torusThickInvTheta q)) / δ_θ) y :=
      contDiffAt_const.add
        (((Real.contDiffAt_arcsin
          (by change s24cSinProj θ_0 (torusThickInvTheta y) ≠ -1; rw [hspθ]; exact (hsin_lt hθ_ang).1)
          (by change s24cSinProj θ_0 (torusThickInvTheta y) ≠ 1; rw [hspθ]; exact (hsin_lt hθ_ang).2)).comp y
          ((s24c_contDiff_sinProj θ_0).contDiffAt.comp y hθ_cd)).div_const δ_θ)
    have hzrec_cd : ContDiffAt ℝ ∞ (fun q =>
        (-((2 + Real.arcsin (s24cSinProj θ_0 (torusThickInvTheta q)) / δ_θ) * ‖torusThickInvV q‖⁻¹)) •
          torusThickInvV q) y :=
      (hρz_cd.mul (hvnorm_cd.inv (norm_ne_zero_iff.mpr hvne))).neg.smul hv_cd
    have hθ_lo : -(Real.pi / 2) ≤ δ_θ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) := by
      have := (abs_lt.mp hθ_ang).1; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    have hθ_hi : δ_θ * (‖s24cPopMap (euc4ToEuc2Prod p).1‖ - 2) ≤ Real.pi / 2 := by
      have := (abs_lt.mp hθ_ang).2; dsimp only [z, u] at this; linarith [Real.two_le_pi]
    have hzrec_val : (-((2 + Real.arcsin (s24cSinProj θ_0 (torusThickInvTheta y)) / δ_θ) *
        ‖torusThickInvV y‖⁻¹)) • torusThickInvV y = z := by
      rw [hspθ, Real.arcsin_sin hθ_lo hθ_hi,
        mul_div_cancel_left₀ _ hp.hδθ0.ne', hv_norm, hrec.2.2, neg_smul, smul_neg, smul_neg,
        neg_neg, smul_smul, smul_smul]
      have hsc : (2 + (‖z‖ - 2)) * (1 + r₀ + δ_r * w 1)⁻¹ * (1 + r₀ + δ_r * w 1) * ‖z‖⁻¹ = 1 := by
        field_simp [hrad_pos.ne', hzpos.ne']; ring
      rw [hsc, one_smul]
    have hinvu_cd : ContDiffAt ℝ ∞ (fun q =>
        s24cPopInv ((-((2 + Real.arcsin (s24cSinProj θ_0 (torusThickInvTheta q)) / δ_θ) *
          ‖torusThickInvV q‖⁻¹)) • torusThickInvV q)) y :=
      (s24cPopInv_contDiffAt (hzrec_val.symm ▸ s24cPopMap_ne_E2 hmem.1.1)).comp y hzrec_cd
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hinvu_cd.prodMk (hpair_cd _ _ hw0_cd hw1_cd))

/-- **Everywhere Bijective Differential on `s24cPopOpen4D`** (immersion + local diffeomorphism). -/
theorem s24cPopTorus4D_bijective_fderiv {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hmem : p ∈ s24cPopOpen4D) :
    Function.Bijective (fderiv ℝ (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r) p) := by
  refine s24c_bijective_fderiv_of_left_inv_nhds
    (s24cPopTorus4D_contDiffOn.contDiffAt (s24cPopOpen4D_isOpen.mem_nhds hmem))
    (s24cPopTorus4DInv_contDiffAt hp hmem) ?_
  filter_upwards [s24cPopOpen4D_isOpen.mem_nhds hmem] with q hq
  exact s24cPopTorus4DInv_leftInverse hp hq

/-! ## Section 4: Exact Boundary Component Formulas, Partner-Ray Separation & Puncture-Hole Avoidance -/

/-- Exact outer boundary (`‖u‖ = 1`): `z = (2, 0) + (1/2) • u` (meridian-linked circle around the
partner cap ray `(2, 0)`). -/
lemma s24cPopMap_outer_rim {u : Euc 2} (hu : ‖u‖ = 1) :
    s24cPopMap u = s24cPopE2 + (1 / 2 : ℝ) • u := by
  unfold s24cPopMap
  rw [hu]
  norm_num

/-- **Exact Puncture-1 Meridian Circle (`side = false`, `A`-cap partner)**:
maps `(s24cPopInv σ, w)` (`‖σ‖ = 1`) directly onto the zero-twist constant-framing meridian circle
at `φ = rotAngle2D (-δ_φ) φ_0`! -/
theorem s24cPopTorus4D_puncture1_A {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    {σ w : Euc 2} (hσ : ‖σ‖ = 1) :
    s24cPopTorus4D false θ_0 φ_0 δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv σ, w)) =
      torusThickMap
        (rotAngle2D (δ_θ * w 0) θ_0)
        (rotAngle2D (-δ_φ) φ_0)
        ((1 + r₀ + δ_r * w 1) • σ) := by
  have hmap := (s24cPopInv_puncture1_mem hσ).2.2
  unfold s24cPopTorus4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Bool.false_eq_true, ↓reduceIte, hmap, hσ,
    inv_one, one_smul]
  ring_nf

/-- **Exact Puncture-2 Meridian Circle (`side = false`, `A`-cap partner)**:
maps `(s24cPopInv (3 • σ), w)` (`‖σ‖ = 1`) directly onto the zero-twist constant-framing meridian circle
at `φ = rotAngle2D δ_φ φ_0`! -/
theorem s24cPopTorus4D_puncture2_A {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    {σ w : Euc 2} (hσ : ‖σ‖ = 1) :
    s24cPopTorus4D false θ_0 φ_0 δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv ((3 : ℝ) • σ), w)) =
      torusThickMap
        (rotAngle2D (δ_θ * w 0) θ_0)
        (rotAngle2D δ_φ φ_0)
        ((1 + r₀ + δ_r * w 1) • σ) := by
  have hmap := (s24cPopInv_puncture2_mem hσ).2.2
  have h3σ : ‖(3 : ℝ) • σ‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hσ, mul_one]
  unfold s24cPopTorus4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Bool.false_eq_true, ↓reduceIte, hmap, h3σ]
  have h3inv : ((3 : ℝ)⁻¹ • ((3 : ℝ) • σ)) = σ := by
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul]
  rw [h3inv]
  ring_nf

/-- **Exact Puncture-1 Meridian Circle (`side = true`, `B`-cap partner)**:
maps `(s24cPopInv σ, w)` (`‖σ‖ = 1`) directly onto the zero-twist constant-framing meridian circle
at `θ = rotAngle2D (-δ_θ) θ_0`! -/
theorem s24cPopTorus4D_puncture1_B {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    {σ w : Euc 2} (hσ : ‖σ‖ = 1) :
    s24cPopTorus4D true θ_0 φ_0 δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv σ, w)) =
      torusThickMap
        (rotAngle2D (-δ_θ) θ_0)
        (rotAngle2D (δ_φ * w 0) φ_0)
        ((1 + r₀ + δ_r * w 1) • (-σ)) := by
  have hmap := (s24cPopInv_puncture1_mem hσ).2.2
  unfold s24cPopTorus4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, ↓reduceIte, hmap, hσ, inv_one, one_smul]
  ring_nf

/-- **Exact Puncture-2 Meridian Circle (`side = true`, `B`-cap partner)**:
maps `(s24cPopInv (3 • σ), w)` (`‖σ‖ = 1`) directly onto the zero-twist constant-framing meridian circle
at `θ = rotAngle2D δ_θ θ_0`! -/
theorem s24cPopTorus4D_puncture2_B {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    {σ w : Euc 2} (hσ : ‖σ‖ = 1) :
    s24cPopTorus4D true θ_0 φ_0 δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv ((3 : ℝ) • σ), w)) =
      torusThickMap
        (rotAngle2D δ_θ θ_0)
        (rotAngle2D (δ_φ * w 0) φ_0)
        ((1 + r₀ + δ_r * w 1) • (-σ)) := by
  have hmap := (s24cPopInv_puncture2_mem hσ).2.2
  have h3σ : ‖(3 : ℝ) • σ‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hσ, mul_one]
  unfold s24cPopTorus4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, ↓reduceIte, hmap, h3σ]
  have h3inv : ((3 : ℝ)⁻¹ • ((3 : ℝ) • σ)) = σ := by
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul]
  rw [h3inv]
  ring_nf

/-- **Thickened Partner Cap-Ray Avoidance (`side = false`, `A`-cap partner)**:
no point of `s24cPopTorus4D false ... '' s24cPopDom4D` meets the thickened partner `A`-cap ray
`{torusThickMap θ (rotAngle2D s φ_0) (t • v_dir) | |s| < δ_φ / 4, 0 < t, t < 2, ‖v_dir‖ = 1, ‖v_dir - e₀‖ < 1/8}`. -/
theorem s24cPopTorus4D_disjoint_partnerCapRay_A
    {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hp_dom : p ∈ s24cPopDom4D)
    {θ v_dir : Euc 2} {s t : ℝ}
    (hθ : ‖θ‖ = 1) (hvdir : ‖v_dir‖ = 1)
    (hs : |s| < δ_φ / 4) (ht0 : 0 < t) (ht2 : t < 2)
    (hdir_close : ‖v_dir - torusBaseE0‖ < 1 / 8) :
    s24cPopTorus4D false θ_0 φ_0 δ_θ δ_φ r₀ δ_r p ≠
      torusThickMap θ (rotAngle2D s φ_0) (t • v_dir) := by
  intro hEq
  have hmem := s24cPopDom4D_subset_open4D hp_dom
  obtain ⟨_, ⟨hrad_lo, _⟩, hrec⟩ := s24cPopTorus4D_torusThickInv (side := false) hp hmem
  simp only [Bool.false_eq_true, ↓reduceIte] at hrec
  have hφ' : ‖rotAngle2D s φ_0‖ = 1 := by rw [norm_rotAngle2D, hp.hφ0]
  have htv_norm : ‖t • v_dir‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, hvdir, mul_one]
  have hv0 : |(t • v_dir) 0| < 2 :=
    (s24c_euc2_abs_apply_le _ 0).trans_lt (by rw [htv_norm]; exact ht2)
  have hv1 : |(t • v_dir) 1| < 2 :=
    (s24c_euc2_abs_apply_le _ 1).trans_lt (by rw [htv_norm]; exact ht2)
  obtain ⟨_, hφ_inv, hv_inv, _⟩ := torusThickInv_leftInverse_open hθ hφ' hv0 hv1
  set z := s24cPopMap (euc4ToEuc2Prod p).1
  have hzpos : 0 < ‖z‖ := by linarith [hmem.1.2.2.1]
  have hz_abs : |‖z‖ - 2| < 3 / 2 := abs_lt.mpr ⟨by linarith [hmem.1.2.2.1], by linarith [hmem.1.2.2.2]⟩
  have hφ_ang : |δ_φ * (‖z‖ - 2)| < 3 / 4 := by
    rw [abs_mul, abs_of_pos hp.hδφ0]; nlinarith [hp.hδφ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
  have hs_ang : |s| < 3 / 4 := by linarith [hp.hδφ_le]
  have hφ_eq : rotAngle2D (δ_φ * (‖z‖ - 2)) φ_0 = rotAngle2D s φ_0 := by
    rw [← hrec.2.1, hEq, hφ_inv]
  have hang_eq : δ_φ * (‖z‖ - 2) = s := by
    have hsin := congrArg (s24cSinProj φ_0) hφ_eq
    rw [s24cSinProj_rotAngle2D hp.hφ0, s24cSinProj_rotAngle2D hp.hφ0] at hsin
    have harc := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hφ_ang).1])
                        (by linarith [Real.two_le_pi, (abs_lt.mp hφ_ang).2]),
        Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hs_ang).1])
                        (by linarith [Real.two_le_pi, (abs_lt.mp hs_ang).2])] at harc
    exact harc
  have hz_close : |‖z‖ - 2| < 1 / 4 := by
    have hmul : δ_φ * |‖z‖ - 2| < δ_φ * (1 / 4) := by
      rw [← abs_of_pos hp.hδφ0, ← abs_mul, hang_eq, abs_of_pos hp.hδφ0]
      linarith
    exact lt_of_mul_lt_mul_left hmul hp.hδφ0.le
  have hv_eq : (1 + r₀ + δ_r * (euc4ToEuc2Prod p).2 1) • (‖z‖⁻¹ • z) = t • v_dir := by
    rw [← hrec.2.2, hEq, hv_inv]
  have hdir_norm : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hrad_eq : 1 + r₀ + δ_r * (euc4ToEuc2Prod p).2 1 = t := by
    have h := congrArg norm hv_eq
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one, htv_norm] at h
    exact h
  have hdir_eq : ‖z‖⁻¹ • z = v_dir := by
    rw [hrad_eq] at hv_eq
    exact smul_right_injective (Euc 2) ht0.ne' hv_eq
  have hsep := s24cPopMap_partner_ray_sep hp_dom.1
  rw [hdir_eq] at hsep
  linarith

/-- **Thickened Partner Cap-Ray Avoidance (`side = true`, `B`-cap partner)**:
no point of `s24cPopTorus4D true ... '' s24cPopDom4D` meets the thickened partner `B`-cap ray
`{torusThickMap (rotAngle2D s θ_0) φ (t • v_dir) | |s| < δ_θ / 4, 0 < t, t < 2, ‖v_dir‖ = 1, ‖v_dir - (-e₀)‖ < 1/8}`. -/
theorem s24cPopTorus4D_disjoint_partnerCapRay_B
    {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    {p : Euc4} (hp_dom : p ∈ s24cPopDom4D)
    {φ v_dir : Euc 2} {s t : ℝ}
    (hφ : ‖φ‖ = 1) (hvdir : ‖v_dir‖ = 1)
    (hs : |s| < δ_θ / 4) (ht0 : 0 < t) (ht2 : t < 2)
    (hdir_close : ‖v_dir - torusAntiE0‖ < 1 / 8) :
    s24cPopTorus4D true θ_0 φ_0 δ_θ δ_φ r₀ δ_r p ≠
      torusThickMap (rotAngle2D s θ_0) φ (t • v_dir) := by
  intro hEq
  have hmem := s24cPopDom4D_subset_open4D hp_dom
  obtain ⟨_, ⟨hrad_lo, _⟩, hrec⟩ := s24cPopTorus4D_torusThickInv (side := true) hp hmem
  simp only [↓reduceIte] at hrec
  have hθ' : ‖rotAngle2D s θ_0‖ = 1 := by rw [norm_rotAngle2D, hp.hθ0]
  have htv_norm : ‖t • v_dir‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, hvdir, mul_one]
  have hv0 : |(t • v_dir) 0| < 2 :=
    (s24c_euc2_abs_apply_le _ 0).trans_lt (by rw [htv_norm]; exact ht2)
  have hv1 : |(t • v_dir) 1| < 2 :=
    (s24c_euc2_abs_apply_le _ 1).trans_lt (by rw [htv_norm]; exact ht2)
  obtain ⟨hθ_inv, _, hv_inv, _⟩ := torusThickInv_leftInverse_open hθ' hφ hv0 hv1
  set z := s24cPopMap (euc4ToEuc2Prod p).1
  have hzpos : 0 < ‖z‖ := by linarith [hmem.1.2.2.1]
  have hz_abs : |‖z‖ - 2| < 3 / 2 := abs_lt.mpr ⟨by linarith [hmem.1.2.2.1], by linarith [hmem.1.2.2.2]⟩
  have hθ_ang : |δ_θ * (‖z‖ - 2)| < 3 / 4 := by
    rw [abs_mul, abs_of_pos hp.hδθ0]; nlinarith [hp.hδθ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
  have hs_ang : |s| < 3 / 4 := by linarith [hp.hδθ_le]
  have hθ_eq : rotAngle2D (δ_θ * (‖z‖ - 2)) θ_0 = rotAngle2D s θ_0 := by
    rw [← hrec.1, hEq, hθ_inv]
  have hang_eq : δ_θ * (‖z‖ - 2) = s := by
    have hsin := congrArg (s24cSinProj θ_0) hθ_eq
    rw [s24cSinProj_rotAngle2D hp.hθ0, s24cSinProj_rotAngle2D hp.hθ0] at hsin
    have harc := congrArg Real.arcsin hsin
    rw [Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hθ_ang).1])
                        (by linarith [Real.two_le_pi, (abs_lt.mp hθ_ang).2]),
        Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hs_ang).1])
                        (by linarith [Real.two_le_pi, (abs_lt.mp hs_ang).2])] at harc
    exact harc
  have hz_close : |‖z‖ - 2| < 1 / 4 := by
    have hmul : δ_θ * |‖z‖ - 2| < δ_θ * (1 / 4) := by
      rw [← abs_of_pos hp.hδθ0, ← abs_mul, hang_eq, abs_of_pos hp.hδθ0]
      linarith
    exact lt_of_mul_lt_mul_left hmul hp.hδθ0.le
  have hv_eq : (1 + r₀ + δ_r * (euc4ToEuc2Prod p).2 1) • (-(‖z‖⁻¹ • z)) = t • v_dir := by
    rw [← hrec.2.2, hEq, hv_inv]
  have hdir_norm : ‖-(‖z‖⁻¹ • z)‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
  have hrad_eq : 1 + r₀ + δ_r * (euc4ToEuc2Prod p).2 1 = t := by
    have h := congrArg norm hv_eq
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one, htv_norm] at h
    exact h
  have hdir_eq : -(‖z‖⁻¹ • z) = v_dir := by
    rw [hrad_eq] at hv_eq
    exact smul_right_injective (Euc 2) ht0.ne' hv_eq
  have hanti : torusAntiE0 = -torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  have hdir_dist : ‖‖z‖⁻¹ • z - torusBaseE0‖ = ‖v_dir - torusAntiE0‖ := by
    rw [← hdir_eq, hanti]
    have hsub : -(‖z‖⁻¹ • z) - -torusBaseE0 = -(‖z‖⁻¹ • z - torusBaseE0) := by abel
    rw [hsub, norm_neg]
  have hsep := s24cPopMap_partner_ray_sep hp_dom.1
  rw [hdir_dist] at hsep
  linarith

/-- **Automatic Puncture-Hole Avoidance on `basisA` (`φ_0 = torusAntiE0`) and `basisB` (`θ_0 = torusAntiE0`)**:
every point in `s24cPopTorus4D ... '' s24cPopOpen4D` satisfies
`(7 / 16) ^ 2 < ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2`,
strictly inside `torusPuncturedInt2D` and the `Sub24Prot` `extEq` exterior region! -/
theorem s24cPopTorus4D_away_from_puncture_hole
    {side : Bool} {θ_0 φ_0 : Euc 2} {δ_θ δ_φ r₀ δ_r : ℝ}
    (hp : S24CPopParams θ_0 φ_0 δ_θ δ_φ r₀ δ_r)
    (hanti : if side then θ_0 = torusAntiE0 else φ_0 = torusAntiE0)
    {p : Euc4} (hmem : p ∈ s24cPopOpen4D) :
    (7 / 16 : ℝ) ^ 2 <
      ‖torusThickInvTheta (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (s24cPopTorus4D side θ_0 φ_0 δ_θ δ_φ r₀ δ_r p) - torusBaseE0‖ ^ 2 := by
  obtain ⟨_, _, hrec⟩ := s24cPopTorus4D_torusThickInv (side := side) hp hmem
  set z := s24cPopMap (euc4ToEuc2Prod p).1
  have hz_abs : |‖z‖ - 2| < 3 / 2 := abs_lt.mpr ⟨by linarith [hmem.1.2.2.1], by linarith [hmem.1.2.2.2]⟩
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hanti hrec
    rw [hrec.2.1, hanti]
    have hφ_ang : |δ_φ * (‖z‖ - 2)| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hp.hδφ0]; nlinarith [hp.hδφ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
    have hlt := s24c_rotAngle2D_antiE0_dist_baseE0 hφ_ang
    nlinarith [sq_nonneg ‖torusThickInvTheta (s24cPopTorus4D false θ_0 torusAntiE0 δ_θ δ_φ r₀ δ_r p) - torusBaseE0‖]
  · simp only [↓reduceIte] at hanti hrec
    rw [hrec.1, hanti]
    have hθ_ang : |δ_θ * (‖z‖ - 2)| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hp.hδθ0]; nlinarith [hp.hδθ_le, hz_abs, abs_nonneg (‖z‖ - 2)]
    have hlt := s24c_rotAngle2D_antiE0_dist_baseE0 hθ_ang
    nlinarith [sq_nonneg ‖torusThickInvPhi (s24cPopTorus4D true torusAntiE0 φ_0 δ_θ δ_φ r₀ δ_r p) - torusBaseE0‖]

end PopModel4D

#print axioms s24cPopTorus4D_contDiffOn
#print axioms s24cPopTorus4D_injOn
#print axioms s24cPopTorus4D_bijective_fderiv
#print axioms s24cPopTorus4D_disjoint_modelPuncturedTorus4D
#print axioms s24cPopTorus4D_pairwise_disjoint_layers
#print axioms s24cPopTorus4D_puncture1_A
#print axioms s24cPopTorus4D_puncture2_A
#print axioms s24cPopTorus4D_puncture1_B
#print axioms s24cPopTorus4D_puncture2_B
#print axioms s24cPopTorus4D_disjoint_partnerCapRay_A
#print axioms s24cPopTorus4D_disjoint_partnerCapRay_B
#print axioms s24cPopTorus4D_away_from_puncture_hole

end Poincare4DModern.Core
