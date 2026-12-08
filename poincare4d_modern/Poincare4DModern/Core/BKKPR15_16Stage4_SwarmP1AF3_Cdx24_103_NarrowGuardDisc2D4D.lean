import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D

/-!
# Frontier #3 `Sub2.4` Closure — Module 103: Explicit Tight Narrow-Guard `EmbeddedDisc2D`
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx24_103_NarrowGuardDisc2D4D`)

Constructs an explicit closed-form `C^∞` embedded 2-disc `cdx24QuarterSlabDisc ε : EmbeddedDisc2D`
(`Rot45 ∘ Υ ∘ Ψ ∘ θ`, zero implicit-function theorem, zero bump functions) for any `0 < ε ≤ 1 / 16`
such that:
1. `cdx24P2ConvexQuarterGuard ⊆ interior (cdx24QuarterSlabDisc ε ...).disc`,
2. `(cdx24QuarterSlabDisc ε ...).disc ⊆ {u | ‖u‖ ≤ Real.sqrt (25 / 128) + ε ∧ -ε ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ 5 / 64 + ε}`,
3. `(cdx24QuarterSlabDisc ε ...).openImg ⊆ Metric.ball 0 1` (`⊆ ball 0 2`),
4. `cdx24_quarterSlab_subset_thickening`: for any `δ > 0`, shrinking `ε` places the entire disc
   inside `Metric.thickening δ cdx24P2ConvexQuarterGuard`.
5. `cdx24ComposeEmbeddedDisc2D`: composes any `D_outer D_inner : EmbeddedDisc2D` with
   `D_inner.openImg ⊆ ball 0 2` to produce an `EmbeddedDisc2D` preserving interior inclusions.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Elementary `Euc 2` Basis & 45° Rotation Helpers -/

section BasicEuc2

private def cdx24E0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
private def cdx24E1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]

private def cdx24Mk2 (a b : ℝ) : Euc 2 := a • cdx24E0 + b • cdx24E1

private lemma cdx24Mk2_apply0 (a b : ℝ) : cdx24Mk2 a b 0 = a := by
  simp [cdx24Mk2, cdx24E0, cdx24E1]

private lemma cdx24Mk2_apply1 (a b : ℝ) : cdx24Mk2 a b 1 = b := by
  simp [cdx24Mk2, cdx24E0, cdx24E1]

private lemma cdx24Mk2_norm_sq (a b : ℝ) : ‖cdx24Mk2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [euc2_norm_sq_expand, cdx24Mk2_apply0, cdx24Mk2_apply1]

private lemma cdx24_contDiffAt_mk2 {f g : Euc 2 → ℝ} {x : Euc 2}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun u => cdx24Mk2 (f u) (g u)) x :=
  (hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)

private lemma cdx24_contDiffAt_coord0 (x : Euc 2) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => u 0) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt

private lemma cdx24_contDiffAt_coord1 (x : Euc 2) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => u 1) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt

private lemma cdx24_contDiffAt_norm_sq (x : Euc 2) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) x := by
  have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 :=
    funext fun u => euc2_norm_sq_expand u
  rw [hEq]
  exact ((cdx24_contDiffAt_coord0 x).pow 2).add ((cdx24_contDiffAt_coord1 x).pow 2)

/-- Orthogonal 45° map sending `(u_s, u_t) ↦ ((u_s + u_t)/√2, (u_s - u_t)/√2)`, so `u_0 - u_1 = √2 * u_t`. -/
private def cdx24Rot45 (p : Euc 2) : Euc 2 :=
  cdx24Mk2 ((p 0 + p 1) / Real.sqrt 2) ((p 0 - p 1) / Real.sqrt 2)

private lemma cdx24Rot45_invol (p : Euc 2) : cdx24Rot45 (cdx24Rot45 p) = p := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i
  fin_cases i
  · change cdx24Rot45 (cdx24Rot45 p) 0 = p 0
    simp only [cdx24Rot45, cdx24Mk2_apply0, cdx24Mk2_apply1]
    field_simp [hne]; rw [hs2]; ring
  · change cdx24Rot45 (cdx24Rot45 p) 1 = p 1
    simp only [cdx24Rot45, cdx24Mk2_apply0, cdx24Mk2_apply1]
    field_simp [hne]; rw [hs2]; ring

private lemma cdx24Rot45_sub (a b : Euc 2) :
    cdx24Rot45 a - cdx24Rot45 b = cdx24Rot45 (a - b) := by
  ext i
  fin_cases i
  · change cdx24Rot45 a 0 - cdx24Rot45 b 0 = cdx24Rot45 (a - b) 0
    simp only [cdx24Rot45, cdx24Mk2_apply0, PiLp.sub_apply]; ring
  · change cdx24Rot45 a 1 - cdx24Rot45 b 1 = cdx24Rot45 (a - b) 1
    simp only [cdx24Rot45, cdx24Mk2_apply1, PiLp.sub_apply]; ring

private lemma cdx24Rot45_norm_sq (p : Euc 2) : ‖cdx24Rot45 p‖ ^ 2 = ‖p‖ ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [cdx24Rot45, cdx24Mk2_norm_sq, euc2_norm_sq_expand, div_pow, div_pow, hs2]
  ring

private lemma cdx24Rot45_diff (p : Euc 2) :
    cdx24Rot45 p 0 - cdx24Rot45 p 1 = Real.sqrt 2 * p 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [cdx24Rot45, cdx24Mk2_apply0, cdx24Mk2_apply1]
  have h1 : (p 0 + p 1) / Real.sqrt 2 - (p 0 - p 1) / Real.sqrt 2 = 2 * p 1 / Real.sqrt 2 := by ring
  rw [h1, div_eq_iff hne]
  calc 2 * p 1 = Real.sqrt 2 ^ 2 * p 1 := by rw [hs2]
    _ = Real.sqrt 2 * p 1 * Real.sqrt 2 := by ring

private lemma cdx24Rot45_contDiffAt (p : Euc 2) : ContDiffAt ℝ ∞ cdx24Rot45 p :=
  cdx24_contDiffAt_mk2
    (((cdx24_contDiffAt_coord0 p).add (cdx24_contDiffAt_coord1 p)).div_const (Real.sqrt 2))
    (((cdx24_contDiffAt_coord0 p).sub (cdx24_contDiffAt_coord1 p)).div_const (Real.sqrt 2))

end BasicEuc2

/-! ## Section 2: Four-Map Closed-Form Slab Diffeomorphism `Rot45 ∘ Υ ∘ Ψ ∘ θ` -/

section QuarterSlabDisc

private def cdx24R0 : ℝ := Real.sqrt (25 / 128)
private def cdx24T0 : ℝ := 5 / (64 * Real.sqrt 2)
private def cdx24Ct : ℝ := cdx24T0 / 2

private lemma cdx24R0_sq : cdx24R0 ^ 2 = 25 / 128 := Real.sq_sqrt (by norm_num)

private lemma cdx24R0_pos : 0 < cdx24R0 := Real.sqrt_pos.mpr (by norm_num)

private lemma cdx24R0_bounds : (44 / 100 : ℝ) < cdx24R0 ∧ cdx24R0 < 45 / 100 := by
  have hsq := cdx24R0_sq
  have hpos := cdx24R0_pos
  constructor <;> nlinarith

private lemma cdx24T0_eq : cdx24T0 = cdx24R0 / 8 := by
  have hpos : 0 < cdx24T0 := by
    unfold cdx24T0; positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : cdx24T0 ^ 2 = (cdx24R0 / 8) ^ 2 := by
    rw [div_pow, cdx24R0_sq]; unfold cdx24T0; rw [div_pow, mul_pow, hs2]; norm_num
  nlinarith [cdx24R0_pos]

private lemma cdx24Ct_pos : 0 < cdx24Ct := by
  unfold cdx24Ct; rw [cdx24T0_eq]; linarith [cdx24R0_pos]

private lemma cdx24_sqrt2_T0 : Real.sqrt 2 * cdx24T0 = 5 / 64 := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold cdx24T0; field_simp [hne]

private def cdx24SoftPos (μ x : ℝ) : ℝ :=
  ((1 - x ^ 2) + Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2)) / 2

private lemma cdx24SoftPos_pos {μ : ℝ} (hμ : 0 < μ) (x : ℝ) : 0 < cdx24SoftPos μ x := by
  unfold cdx24SoftPos
  have hlt : |1 - x ^ 2| < Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2) := by
    have hsq : |1 - x ^ 2| ^ 2 < (Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [abs_nonneg (1 - x ^ 2), Real.sqrt_nonneg ((1 - x ^ 2) ^ 2 + μ ^ 2)]
  linarith [neg_abs_le (1 - x ^ 2)]

private lemma cdx24SoftPos_gt_sub {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    1 - x ^ 2 < cdx24SoftPos μ x := by
  unfold cdx24SoftPos
  have hlt : |1 - x ^ 2| < Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2) := by
    have hsq : |1 - x ^ 2| ^ 2 < (Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [abs_nonneg (1 - x ^ 2), Real.sqrt_nonneg ((1 - x ^ 2) ^ 2 + μ ^ 2)]
  linarith [le_abs_self (1 - x ^ 2)]

private lemma cdx24SoftPos_le_add {μ : ℝ} (hμ : 0 < μ) {x : ℝ} (hx : x ^ 2 ≤ 1) :
    cdx24SoftPos μ x ≤ (1 - x ^ 2) + μ / 2 := by
  unfold cdx24SoftPos
  have h1 : 0 ≤ 1 - x ^ 2 := by linarith
  have hsq : Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2) ≤ (1 - x ^ 2) + μ := by
    have hs : (Real.sqrt ((1 - x ^ 2) ^ 2 + μ ^ 2)) ^ 2 ≤ ((1 - x ^ 2) + μ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg ((1 - x ^ 2) ^ 2 + μ ^ 2)]
  linarith

private lemma cdx24SoftPos_contDiffAt {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ContDiffAt ℝ ∞ (cdx24SoftPos μ) x := by
  unfold cdx24SoftPos
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t ^ 2) x :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => (1 - t ^ 2) ^ 2 + μ ^ 2) x :=
    (h1.pow 2).add contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt ((1 - t ^ 2) ^ 2 + μ ^ 2)) x :=
    (Real.contDiffAt_sqrt (by positivity : ((1 - x ^ 2) ^ 2 + μ ^ 2) ≠ 0)).comp x h2
  exact (h1.add h3).div_const 2

private lemma cdx24SoftPos_ratio_le_two {μ δ' : ℝ} (hμ : 0 < μ) (hδ' : 0 < δ') (hδμ : δ' ≤ μ / 4)
    {w : Euc 2} (hw : ‖w‖ ^ 2 ≤ 1 + δ') :
    w 1 ^ 2 ≤ 2 * cdx24SoftPos μ (w 0) := by
  have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ 1 + δ' := by rwa [euc2_norm_sq_expand] at hw
  by_cases hcase : w 0 ^ 2 ≤ 1 - μ / 4
  · have hpos := cdx24SoftPos_gt_sub hμ (w 0)
    linarith
  · push Not at hcase
    have hw1_le : w 1 ^ 2 ≤ μ / 2 := by linarith
    have hlow : (3 / 8 : ℝ) * μ ≤ cdx24SoftPos μ (w 0) := by
      unfold cdx24SoftPos
      have hge1 : -μ / 4 ≤ 1 - w 0 ^ 2 := by
        have : w 0 ^ 2 ≤ 1 + δ' := by nlinarith [sq_nonneg (w 1)]
        linarith
      have hsq : μ ≤ Real.sqrt ((1 - w 0 ^ 2) ^ 2 + μ ^ 2) := by
        have hs : μ ^ 2 ≤ (Real.sqrt ((1 - w 0 ^ 2) ^ 2 + μ ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (1 - w 0 ^ 2)]
        nlinarith [Real.sqrt_nonneg ((1 - w 0 ^ 2) ^ 2 + μ ^ 2)]
      linarith
    linarith

private def cdx24Theta (γ : ℝ) (u : Euc 2) : Euc 2 :=
  (Real.sqrt (1 + γ) / Real.sqrt (1 + γ * ‖u‖ ^ 2)) • u

private def cdx24ThetaInv (γ : ℝ) (w : Euc 2) : Euc 2 :=
  (1 / Real.sqrt (1 + γ - γ * ‖w‖ ^ 2)) • w

private lemma cdx24Theta_norm_sq {γ : ℝ} (hγ : 0 < γ) (u : Euc 2) :
    ‖cdx24Theta γ u‖ ^ 2 = (1 + γ) * ‖u‖ ^ 2 / (1 + γ * ‖u‖ ^ 2) := by
  have hd : 0 < 1 + γ * ‖u‖ ^ 2 := by positivity
  have h1 : 0 < 1 + γ := by linarith
  unfold cdx24Theta
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    Real.sq_sqrt h1.le, Real.sq_sqrt hd.le]
  ring

private lemma cdx24Theta_left_inv {γ : ℝ} (hγ : 0 < γ) (u : Euc 2) :
    cdx24ThetaInv γ (cdx24Theta γ u) = u := by
  have hd : 0 < 1 + γ * ‖u‖ ^ 2 := by positivity
  have h1 : 0 < 1 + γ := by linarith
  have hsub : 1 + γ - γ * ‖cdx24Theta γ u‖ ^ 2 = (1 + γ) / (1 + γ * ‖u‖ ^ 2) := by
    rw [cdx24Theta_norm_sq hγ u]; field_simp [hd.ne']; ring
  unfold cdx24ThetaInv
  rw [hsub, Real.sqrt_div h1.le]
  unfold cdx24Theta
  rw [smul_smul]
  have hmul : 1 / (Real.sqrt (1 + γ) / Real.sqrt (1 + γ * ‖u‖ ^ 2)) *
      (Real.sqrt (1 + γ) / Real.sqrt (1 + γ * ‖u‖ ^ 2)) = 1 := by
    have hne : Real.sqrt (1 + γ) / Real.sqrt (1 + γ * ‖u‖ ^ 2) ≠ 0 := by positivity
    field_simp [hne]
  rw [hmul, one_smul]

private lemma cdx24Theta_right_inv {γ : ℝ} (hγ : 0 < γ) {w : Euc 2}
    (hw : γ * ‖w‖ ^ 2 < 1 + γ) :
    cdx24Theta γ (cdx24ThetaInv γ w) = w := by
  have hd : 0 < 1 + γ - γ * ‖w‖ ^ 2 := by linarith
  have h1 : 0 < 1 + γ := by linarith
  have hnw : ‖cdx24ThetaInv γ w‖ ^ 2 = ‖w‖ ^ 2 / (1 + γ - γ * ‖w‖ ^ 2) := by
    unfold cdx24ThetaInv
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
      Real.sq_sqrt hd.le]
    ring
  have hden : 1 + γ * ‖cdx24ThetaInv γ w‖ ^ 2 = (1 + γ) / (1 + γ - γ * ‖w‖ ^ 2) := by
    rw [hnw]; field_simp [hd.ne']; ring
  unfold cdx24Theta
  rw [hden, Real.sqrt_div h1.le]
  unfold cdx24ThetaInv
  rw [smul_smul]
  have hmul : Real.sqrt (1 + γ) / (Real.sqrt (1 + γ) / Real.sqrt (1 + γ - γ * ‖w‖ ^ 2)) *
      (1 / Real.sqrt (1 + γ - γ * ‖w‖ ^ 2)) = 1 := by
    have ha : Real.sqrt (1 + γ) ≠ 0 := by positivity
    have hb : Real.sqrt (1 + γ - γ * ‖w‖ ^ 2) ≠ 0 := by positivity
    field_simp [ha, hb]
  rw [hmul, one_smul]

private lemma cdx24Theta_ball2_bound {γ : ℝ} (hγ : 0 < γ) {u : Euc 2} (hu : ‖u‖ < 2) :
    ‖cdx24Theta γ u‖ ^ 2 < 1 + 3 / (1 + 4 * γ) := by
  rw [cdx24Theta_norm_sq hγ u]
  have hd : 0 < 1 + γ * ‖u‖ ^ 2 := by positivity
  have h4 : 0 < 1 + 4 * γ := by positivity
  have hu2 : ‖u‖ ^ 2 < 4 := by nlinarith [norm_nonneg u]
  rw [div_lt_iff₀ hd]
  have hEq : (1 + 3 / (1 + 4 * γ)) * (1 + γ * ‖u‖ ^ 2) - (1 + γ) * ‖u‖ ^ 2 =
      (1 + γ) * (4 - ‖u‖ ^ 2) / (1 + 4 * γ) := by
    field_simp [h4.ne']; ring
  have hpos : 0 < (1 + γ) * (4 - ‖u‖ ^ 2) / (1 + 4 * γ) := by
    apply div_pos (mul_pos (by linarith) (by linarith)) h4
  linarith

private lemma cdx24Theta_contDiffAt {γ : ℝ} (hγ : 0 < γ) (u : Euc 2) :
    ContDiffAt ℝ ∞ (cdx24Theta γ) u := by
  unfold cdx24Theta
  have hd : ContDiffAt ℝ ∞ (fun v : Euc 2 => 1 + γ * ‖v‖ ^ 2) u :=
    contDiffAt_const.add (contDiffAt_const.mul (cdx24_contDiffAt_norm_sq u))
  have hsq : ContDiffAt ℝ ∞ (fun v : Euc 2 => Real.sqrt (1 + γ * ‖v‖ ^ 2)) u :=
    (Real.contDiffAt_sqrt (by positivity : 1 + γ * ‖u‖ ^ 2 ≠ 0)).comp u hd
  exact (contDiffAt_const.div hsq (by positivity)).smul contDiffAt_id

private lemma cdx24ThetaInv_contDiffAt {γ : ℝ} (_hγ : 0 < γ) {w : Euc 2}
    (hw : γ * ‖w‖ ^ 2 < 1 + γ) :
    ContDiffAt ℝ ∞ (cdx24ThetaInv γ) w := by
  unfold cdx24ThetaInv
  have hpos : 0 < 1 + γ - γ * ‖w‖ ^ 2 := by linarith
  have hd : ContDiffAt ℝ ∞ (fun v : Euc 2 => 1 + γ - γ * ‖v‖ ^ 2) w :=
    contDiffAt_const.sub (contDiffAt_const.mul (cdx24_contDiffAt_norm_sq w))
  have hsq : ContDiffAt ℝ ∞ (fun v : Euc 2 => Real.sqrt (1 + γ - γ * ‖v‖ ^ 2)) w :=
    (Real.contDiffAt_sqrt hpos.ne').comp w hd
  exact (contDiffAt_const.div hsq (Real.sqrt_pos.mpr hpos).ne').smul contDiffAt_id

private def cdx24Psi (h μ : ℝ) (w : Euc 2) : Euc 2 :=
  cdx24Mk2 (w 0) (cdx24Ct + h * w 1 / Real.sqrt (cdx24SoftPos μ (w 0)))

private def cdx24PsiInv (h μ : ℝ) (p : Euc 2) : Euc 2 :=
  cdx24Mk2 (p 0) ((p 1 - cdx24Ct) / h * Real.sqrt (cdx24SoftPos μ (p 0)))

private lemma cdx24Psi_left_inv {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (w : Euc 2) :
    cdx24PsiInv h μ (cdx24Psi h μ w) = w := by
  have hs : Real.sqrt (cdx24SoftPos μ (w 0)) ≠ 0 :=
    (Real.sqrt_pos.mpr (cdx24SoftPos_pos hμ (w 0))).ne'
  ext i; fin_cases i
  · change cdx24PsiInv h μ (cdx24Psi h μ w) 0 = w 0
    simp [cdx24Psi, cdx24PsiInv, cdx24Mk2_apply0]
  · change cdx24PsiInv h μ (cdx24Psi h μ w) 1 = w 1
    simp only [cdx24Psi, cdx24PsiInv, cdx24Mk2_apply0, cdx24Mk2_apply1]
    field_simp [hh.ne', hs]; ring

private lemma cdx24Psi_right_inv {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (p : Euc 2) :
    cdx24Psi h μ (cdx24PsiInv h μ p) = p := by
  have hs : Real.sqrt (cdx24SoftPos μ (p 0)) ≠ 0 :=
    (Real.sqrt_pos.mpr (cdx24SoftPos_pos hμ (p 0))).ne'
  ext i; fin_cases i
  · change cdx24Psi h μ (cdx24PsiInv h μ p) 0 = p 0
    simp [cdx24Psi, cdx24PsiInv, cdx24Mk2_apply0]
  · change cdx24Psi h μ (cdx24PsiInv h μ p) 1 = p 1
    simp only [cdx24Psi, cdx24PsiInv, cdx24Mk2_apply0, cdx24Mk2_apply1]
    field_simp [hh.ne', hs]; ring

private lemma cdx24Psi_contDiffAt {h μ : ℝ} (hμ : 0 < μ) (w : Euc 2) :
    ContDiffAt ℝ ∞ (cdx24Psi h μ) w := by
  unfold cdx24Psi
  have hsp : ContDiffAt ℝ ∞ (cdx24SoftPos μ ∘ fun v : Euc 2 => v 0) w :=
    (cdx24SoftPos_contDiffAt hμ (w 0)).comp w (cdx24_contDiffAt_coord0 w)
  have hsq : ContDiffAt ℝ ∞ (fun v : Euc 2 => Real.sqrt (cdx24SoftPos μ (v 0))) w :=
    (Real.contDiffAt_sqrt (cdx24SoftPos_pos hμ (w 0)).ne').comp w hsp
  exact cdx24_contDiffAt_mk2 (cdx24_contDiffAt_coord0 w)
    (contDiffAt_const.add ((contDiffAt_const.mul (cdx24_contDiffAt_coord1 w)).div hsq
      (Real.sqrt_pos.mpr (cdx24SoftPos_pos hμ (w 0))).ne'))

private lemma cdx24PsiInv_contDiffAt {h μ : ℝ} (hμ : 0 < μ) (p : Euc 2) :
    ContDiffAt ℝ ∞ (cdx24PsiInv h μ) p := by
  unfold cdx24PsiInv
  have hsp : ContDiffAt ℝ ∞ (cdx24SoftPos μ ∘ fun v : Euc 2 => v 0) p :=
    (cdx24SoftPos_contDiffAt hμ (p 0)).comp p (cdx24_contDiffAt_coord0 p)
  have hsq : ContDiffAt ℝ ∞ (fun v : Euc 2 => Real.sqrt (cdx24SoftPos μ (v 0))) p :=
    (Real.contDiffAt_sqrt (cdx24SoftPos_pos hμ (p 0)).ne').comp p hsp
  exact cdx24_contDiffAt_mk2 (cdx24_contDiffAt_coord0 p)
    ((((cdx24_contDiffAt_coord1 p).sub contDiffAt_const).div_const h).mul hsq)

private def cdx24Ups (R : ℝ) (p : Euc 2) : Euc 2 :=
  cdx24Mk2 (p 0 * Real.sqrt (R ^ 2 - p 1 ^ 2)) (p 1)

private def cdx24UpsInv (R : ℝ) (q : Euc 2) : Euc 2 :=
  cdx24Mk2 (q 0 / Real.sqrt (R ^ 2 - q 1 ^ 2)) (q 1)

private lemma cdx24Ups_left_inv {R : ℝ} {p : Euc 2} (hp : p 1 ^ 2 < R ^ 2) :
    cdx24UpsInv R (cdx24Ups R p) = p := by
  have hs : Real.sqrt (R ^ 2 - p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  ext i; fin_cases i
  · change cdx24UpsInv R (cdx24Ups R p) 0 = p 0
    simp only [cdx24Ups, cdx24UpsInv, cdx24Mk2_apply0, cdx24Mk2_apply1]
    exact mul_div_cancel_right₀ _ hs
  · change cdx24UpsInv R (cdx24Ups R p) 1 = p 1
    simp [cdx24Ups, cdx24UpsInv, cdx24Mk2_apply1]

private lemma cdx24Ups_right_inv {R : ℝ} {q : Euc 2} (hq : q 1 ^ 2 < R ^ 2) :
    cdx24Ups R (cdx24UpsInv R q) = q := by
  have hs : Real.sqrt (R ^ 2 - q 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  ext i; fin_cases i
  · change cdx24Ups R (cdx24UpsInv R q) 0 = q 0
    simp only [cdx24Ups, cdx24UpsInv, cdx24Mk2_apply0, cdx24Mk2_apply1]
    exact div_mul_cancel₀ _ hs
  · change cdx24Ups R (cdx24UpsInv R q) 1 = q 1
    simp [cdx24Ups, cdx24UpsInv, cdx24Mk2_apply1]

private lemma cdx24Ups_contDiffAt {R : ℝ} {p : Euc 2} (hp : p 1 ^ 2 < R ^ 2) :
    ContDiffAt ℝ ∞ (cdx24Ups R) p := by
  unfold cdx24Ups
  have hsub : ContDiffAt ℝ ∞ (fun v : Euc 2 => R ^ 2 - v 1 ^ 2) p :=
    contDiffAt_const.sub ((cdx24_contDiffAt_coord1 p).pow 2)
  have hsq : ContDiffAt ℝ ∞ (fun v : Euc 2 => Real.sqrt (R ^ 2 - v 1 ^ 2)) p :=
    (Real.contDiffAt_sqrt (by linarith : R ^ 2 - p 1 ^ 2 ≠ 0)).comp p hsub
  exact cdx24_contDiffAt_mk2 ((cdx24_contDiffAt_coord0 p).mul hsq) (cdx24_contDiffAt_coord1 p)

private lemma cdx24UpsInv_contDiffAt {R : ℝ} {q : Euc 2} (hq : q 1 ^ 2 < R ^ 2) :
    ContDiffAt ℝ ∞ (cdx24UpsInv R) q := by
  unfold cdx24UpsInv
  have hpos : 0 < R ^ 2 - q 1 ^ 2 := by linarith
  have hsub : ContDiffAt ℝ ∞ (fun v : Euc 2 => R ^ 2 - v 1 ^ 2) q :=
    contDiffAt_const.sub ((cdx24_contDiffAt_coord1 q).pow 2)
  have hsq : ContDiffAt ℝ ∞ (fun v : Euc 2 => Real.sqrt (R ^ 2 - v 1 ^ 2)) q :=
    (Real.contDiffAt_sqrt hpos.ne').comp q hsub
  exact cdx24_contDiffAt_mk2 ((cdx24_contDiffAt_coord0 q).div hsq (Real.sqrt_pos.mpr hpos).ne')
    (cdx24_contDiffAt_coord1 q)

/-- Parameter package for `cdx24QuarterSlabDisc ε` (`0 < ε ≤ 1 / 16`). -/
private structure Cdx24SlabParams (ε : ℝ) where
  e : ℝ
  R : ℝ
  h : ℝ
  μ : ℝ
  γ : ℝ
  he0 : 0 < e
  he64 : e ≤ 1 / 64
  hR_eq : R = cdx24R0 + e
  hh_eq : h = cdx24Ct + e / 2
  hμ0 : 0 < μ
  hμ4 : μ ≤ 1 / 4
  hμ_cov : μ ≤ ((h ^ 2 - cdx24Ct ^ 2) / cdx24Ct ^ 2) * ((R ^ 2 - cdx24R0 ^ 2) / R ^ 2)
  hγ0 : 0 < γ
  hδ_le : 3 / (1 + 4 * γ) ≤ μ / 4

private def cdx24MkSlabParams {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16) : Cdx24SlabParams ε :=
  let e : ℝ := ε / 4
  let R : ℝ := cdx24R0 + e
  let h : ℝ := cdx24Ct + e / 2
  let α : ℝ := (R ^ 2 - cdx24R0 ^ 2) / R ^ 2
  let β : ℝ := (h ^ 2 - cdx24Ct ^ 2) / cdx24Ct ^ 2
  let μ : ℝ := min (1 / 4) (β * α)
  let γ : ℝ := 3 / μ
  have he0 : 0 < e := by dsimp only [e]; linarith
  have hR_gt : cdx24R0 < R := by dsimp only [R]; linarith
  have hR0 : 0 < R := cdx24R0_pos.trans hR_gt
  have hh_gt : cdx24Ct < h := by dsimp only [h]; linarith
  have hα0 : 0 < α := div_pos (by nlinarith [cdx24R0_pos]) (sq_pos_of_pos hR0)
  have hβ0 : 0 < β := div_pos (by nlinarith [cdx24Ct_pos]) (sq_pos_of_pos cdx24Ct_pos)
  have hμ0 : 0 < μ := lt_min (by norm_num) (mul_pos hβ0 hα0)
  have hγ0 : 0 < γ := div_pos (by norm_num) hμ0
  { e := e
    R := R
    h := h
    μ := μ
    γ := γ
    he0 := he0
    he64 := by dsimp only [e]; linarith
    hR_eq := rfl
    hh_eq := rfl
    hμ0 := hμ0
    hμ4 := min_le_left _ _
    hμ_cov := min_le_right _ _
    hγ0 := hγ0
    hδ_le := by
      have hd : 0 < 1 + 4 * γ := by positivity
      rw [div_le_iff₀ hd]
      have h4 : 4 * γ * (μ / 4) = 3 := by dsimp only [γ]; field_simp [hμ0.ne']
      nlinarith }

private lemma Cdx24SlabParams.t_lt_halfR {ε : ℝ} (P : Cdx24SlabParams ε)
    {w : Euc 2} (hw : ‖w‖ ^ 2 ≤ 1 + 3 / (1 + 4 * P.γ)) :
    |cdx24Psi P.h P.μ w 1| < P.R / 2 := by
  have hR0 := cdx24R0_bounds
  have hT0 := cdx24T0_eq
  have hCt : cdx24Ct = cdx24R0 / 16 := by unfold cdx24Ct; linarith
  have hh0 : 0 < P.h := by linarith [P.hh_eq, cdx24Ct_pos, P.he0]
  have hγ0 := P.hγ0
  have hsp := cdx24SoftPos_pos P.hμ0 (w 0)
  have hrat := cdx24SoftPos_ratio_le_two P.hμ0 (by positivity) P.hδ_le hw
  have hdiv : |w 1| / Real.sqrt (cdx24SoftPos P.μ (w 0)) ≤ 3 / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hsp)]
    have hsq : |w 1| ^ 2 ≤ (3 / 2 * Real.sqrt (cdx24SoftPos P.μ (w 0))) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hsp.le]; linarith
    nlinarith [abs_nonneg (w 1), Real.sqrt_nonneg (cdx24SoftPos P.μ (w 0))]
  have hval : cdx24Psi P.h P.μ w 1 = cdx24Ct + P.h * w 1 / Real.sqrt (cdx24SoftPos P.μ (w 0)) := by
    simp [cdx24Psi, cdx24Mk2_apply1]
  rw [hval]
  have habs : |P.h * w 1 / Real.sqrt (cdx24SoftPos P.μ (w 0))| ≤ P.h * (3 / 2) := by
    rw [abs_div, abs_mul, abs_of_pos hh0, abs_of_pos (Real.sqrt_pos.mpr hsp), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hh0.le
  have htri : |cdx24Ct + P.h * w 1 / Real.sqrt (cdx24SoftPos P.μ (w 0))| ≤
      cdx24Ct + P.h * (3 / 2) :=
    (abs_add_le _ _).trans (by rw [abs_of_pos cdx24Ct_pos]; linarith)
  linarith [P.hR_eq, P.hh_eq, P.he0, P.he64]

private def cdx24SlabPhi {ε : ℝ} (P : Cdx24SlabParams ε) (u : Euc 2) : Euc 2 :=
  cdx24Rot45 (cdx24Ups P.R (cdx24Psi P.h P.μ (cdx24Theta P.γ u)))

private def cdx24SlabPhiInv {ε : ℝ} (P : Cdx24SlabParams ε) (y : Euc 2) : Euc 2 :=
  cdx24ThetaInv P.γ (cdx24PsiInv P.h P.μ (cdx24UpsInv P.R (cdx24Rot45 y)))

/-- **Explicit Tight Closed-Form Narrow-Guard `EmbeddedDisc2D` (`cdx24QuarterSlabDisc`)**:
Smoothly embeds `ball 0 2` into `ball 0 1` so that `cdx24P2ConvexQuarterGuard ⊆ interior disc`
while `disc` stays within `ε` of `cdx24P2ConvexQuarterGuard` (both in norm and in `u 0 - u 1`). -/
def cdx24QuarterSlabDisc (ε : ℝ) (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16) : EmbeddedDisc2D :=
  let P := cdx24MkSlabParams hε0 hε16
  let φ := cdx24SlabPhi P
  let φ_inv := cdx24SlabPhiInv P
  let r_th_sq : ℝ := 1 + 3 / (1 + 4 * P.γ)
  let openImg : Set (Euc 2) :=
    {y : Euc 2 | |cdx24Rot45 y 1| < P.R / 2 ∧
      ‖cdx24PsiInv P.h P.μ (cdx24UpsInv P.R (cdx24Rot45 y))‖ ^ 2 < r_th_sq}
  have hR0 : 0 < P.R := by linarith [P.hR_eq, cdx24R0_pos, P.he0]
  have hh0 : 0 < P.h := by linarith [P.hh_eq, cdx24Ct_pos, P.he0]
  have hγ_lt : ∀ w : Euc 2, ‖w‖ ^ 2 < r_th_sq → P.γ * ‖w‖ ^ 2 < 1 + P.γ := fun w hw => by
    have hγ0 := P.hγ0
    have h4 : 0 < 1 + 4 * P.γ := by positivity
    have h3 : P.γ * 3 / (1 + 4 * P.γ) < 1 := by rw [div_lt_one h4]; linarith
    have h1 : P.γ * r_th_sq < 1 + P.γ := by
      dsimp only [r_th_sq]; rw [mul_add, mul_one, mul_div_assoc']; linarith
    nlinarith
  have hmaps_fwd : ∀ u ∈ Metric.ball (0 : Euc 2) 2, φ u ∈ openImg := fun u hu => by
    have hu2 : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
    have hw_lt : ‖cdx24Theta P.γ u‖ ^ 2 < r_th_sq := cdx24Theta_ball2_bound P.hγ0 hu2
    have ht_lt : |cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1| < P.R / 2 := P.t_lt_halfR hw_lt.le
    have ht_sq : cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1 ^ 2 < P.R ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1)]
    have hrot : cdx24Rot45 (φ u) = cdx24Ups P.R (cdx24Psi P.h P.μ (cdx24Theta P.γ u)) :=
      cdx24Rot45_invol _
    refine ⟨?_, ?_⟩
    · rw [hrot]; simpa [cdx24Ups, cdx24Mk2_apply1] using ht_lt
    · rw [hrot, cdx24Ups_left_inv ht_sq, cdx24Psi_left_inv hh0 P.hμ0]
      exact hw_lt
  have hleft : ∀ u ∈ Metric.ball (0 : Euc 2) 2, φ_inv (φ u) = u := fun u hu => by
    have hu2 : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
    have hw_lt : ‖cdx24Theta P.γ u‖ ^ 2 < r_th_sq := cdx24Theta_ball2_bound P.hγ0 hu2
    have ht_lt : |cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1| < P.R / 2 := P.t_lt_halfR hw_lt.le
    have ht_sq : cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1 ^ 2 < P.R ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1)]
    dsimp only [φ, φ_inv, cdx24SlabPhi, cdx24SlabPhiInv]
    rw [cdx24Rot45_invol, cdx24Ups_left_inv ht_sq, cdx24Psi_left_inv hh0 P.hμ0,
      cdx24Theta_left_inv P.hγ0]
  have hright : ∀ y ∈ openImg, φ (φ_inv y) = y := fun y ⟨hy1, hy2⟩ => by
    have ht_sq : cdx24Rot45 y 1 ^ 2 < P.R ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cdx24Rot45 y 1)]
    dsimp only [φ, φ_inv, cdx24SlabPhi, cdx24SlabPhiInv]
    rw [cdx24Theta_right_inv P.hγ0 (hγ_lt _ hy2), cdx24Psi_right_inv hh0 P.hμ0,
      cdx24Ups_right_inv ht_sq, cdx24Rot45_invol]
  have hinv_ball : ∀ y ∈ openImg, φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := fun y ⟨_, hy2⟩ => by
    rw [mem_ball_zero_iff]
    set w := cdx24PsiInv P.h P.μ (cdx24UpsInv P.R (cdx24Rot45 y))
    have hγ0 := P.hγ0
    have hgw : P.γ * ‖w‖ ^ 2 < 1 + P.γ := hγ_lt w hy2
    have hd : 0 < 1 + P.γ - P.γ * ‖w‖ ^ 2 := by linarith
    have h4 : 0 < 1 + 4 * P.γ := by positivity
    have hnw : ‖cdx24ThetaInv P.γ w‖ ^ 2 = ‖w‖ ^ 2 / (1 + P.γ - P.γ * ‖w‖ ^ 2) := by
      unfold cdx24ThetaInv
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hd.le]
      ring
    have hlt4 : ‖cdx24ThetaInv P.γ w‖ ^ 2 < 4 := by
      rw [hnw, div_lt_iff₀ hd]
      have h1 : ‖w‖ ^ 2 < (4 * (1 + P.γ)) / (1 + 4 * P.γ) := by
        have hEq : r_th_sq = (4 * (1 + P.γ)) / (1 + 4 * P.γ) := by
          dsimp only [r_th_sq]; field_simp [h4.ne']; ring
        rwa [← hEq]
      have h2 := (lt_div_iff₀ h4).mp h1
      linarith
    change ‖cdx24ThetaInv P.γ w‖ < 2
    nlinarith [norm_nonneg (cdx24ThetaInv P.γ w)]
  have hcd_inv_at : ∀ y ∈ openImg, ContDiffAt ℝ ∞ φ_inv y := fun y ⟨hy1, hy2⟩ => by
    have ht_sq : cdx24Rot45 y 1 ^ 2 < P.R ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cdx24Rot45 y 1)]
    have h1 : ContDiffAt ℝ ∞ (fun v => cdx24UpsInv P.R (cdx24Rot45 v)) y :=
      (cdx24UpsInv_contDiffAt ht_sq).comp y (cdx24Rot45_contDiffAt y)
    have h2 : ContDiffAt ℝ ∞ (fun v => cdx24PsiInv P.h P.μ (cdx24UpsInv P.R (cdx24Rot45 v))) y :=
      (cdx24PsiInv_contDiffAt P.hμ0 _).comp y h1
    exact (cdx24ThetaInv_contDiffAt P.hγ0 (hγ_lt _ hy2)).comp y h2
  { φ := φ
    φ_inv := φ_inv
    openImg := openImg
    isOpen_img := by
      have hRot_cont : Continuous cdx24Rot45 :=
        continuous_iff_continuousAt.mpr fun y => (cdx24Rot45_contDiffAt y).continuousAt
      have hO1 : IsOpen {y : Euc 2 | |cdx24Rot45 y 1| < P.R / 2} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hRot_cont).abs
          continuous_const
      refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
      have ht_sq : cdx24Rot45 y 1 ^ 2 < P.R ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (cdx24Rot45 y 1), hy.1]
      have hc : ContinuousAt
          (fun v => ‖cdx24PsiInv P.h P.μ (cdx24UpsInv P.R (cdx24Rot45 v))‖ ^ 2) y :=
        ((cdx24_contDiffAt_norm_sq _).comp y
          ((cdx24PsiInv_contDiffAt P.hμ0 _).comp y
            ((cdx24UpsInv_contDiffAt ht_sq).comp y (cdx24Rot45_contDiffAt y)))).continuousAt
      have hnb1 : {v : Euc 2 | |cdx24Rot45 v 1| < P.R / 2} ∈ 𝓝 y := hO1.mem_nhds hy.1
      have hnb2 : {v : Euc 2 | ‖cdx24PsiInv P.h P.μ (cdx24UpsInv P.R (cdx24Rot45 v))‖ ^ 2 < r_th_sq} ∈ 𝓝 y :=
        hc.eventually (Iio_mem_nhds hy.2)
      exact Filter.inter_mem hnb1 hnb2
    cd_φ := fun u hu => by
      have hu2 : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
      have hw_lt : ‖cdx24Theta P.γ u‖ ^ 2 < r_th_sq := cdx24Theta_ball2_bound P.hγ0 hu2
      have ht_lt : |cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1| < P.R / 2 := P.t_lt_halfR hw_lt.le
      have ht_sq : cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1 ^ 2 < P.R ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1)]
      have h1 : ContDiffAt ℝ ∞ (cdx24Psi P.h P.μ ∘ cdx24Theta P.γ) u :=
        (cdx24Psi_contDiffAt P.hμ0 (cdx24Theta P.γ u)).comp u (cdx24Theta_contDiffAt P.hγ0 u)
      have h2 : ContDiffAt ℝ ∞ (cdx24Ups P.R ∘ (cdx24Psi P.h P.μ ∘ cdx24Theta P.γ)) u :=
        (cdx24Ups_contDiffAt ht_sq).comp u h1
      exact ((cdx24Rot45_contDiffAt _).comp u h2).contDiffWithinAt
    cd_inv := fun y hy => (hcd_inv_at y hy).contDiffWithinAt
    maps_to := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩; exact hmaps_fwd u hu
      · intro hy; exact ⟨φ_inv y, hinv_ball y hy, hright y hy⟩
    left_inv := hleft
    right_inv := hright }

/-- `cdx24P2ConvexQuarterGuard` lies strictly inside `interior (cdx24QuarterSlabDisc ε ...).disc`. -/
theorem cdx24_quarterSlabDisc_guard_subset_interior
    {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16) :
    cdx24P2ConvexQuarterGuard ⊆ interior (cdx24QuarterSlabDisc ε hε0 hε16).disc := by
  let D := cdx24QuarterSlabDisc ε hε0 hε16
  let P := cdx24MkSlabParams hε0 hε16
  have hR0 : 0 < P.R := by linarith [P.hR_eq, cdx24R0_pos, P.he0]
  have hh0 : 0 < P.h := by linarith [P.hh_eq, cdx24Ct_pos, P.he0]
  have hOpenB : IsOpen (D.φ '' Metric.ball (0 : Euc 2) 1) := by
    have hEq : D.φ '' Metric.ball (0 : Euc 2) 1 = D.openImg ∩ D.φ_inv ⁻¹' Metric.ball (0 : Euc 2) 1 := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.ball_subset_ball (by norm_num) hu
        exact ⟨D.maps_to ▸ ⟨u, hu2, rfl⟩, by rw [Set.mem_preimage, D.left_inv u hu2]; exact hu⟩
      · rintro ⟨hy, hy1⟩
        exact ⟨D.φ_inv y, hy1, D.right_inv y hy⟩
    rw [hEq]
    exact D.cd_inv.continuousOn.isOpen_inter_preimage D.isOpen_img Metric.isOpen_ball
  have hSub : D.φ '' Metric.ball (0 : Euc 2) 1 ⊆ D.disc :=
    Set.image_mono Metric.ball_subset_closedBall
  intro y hy
  apply interior_maximal hSub hOpenB
  have hynorm : ‖y‖ ^ 2 ≤ cdx24R0 ^ 2 := by rw [cdx24R0_sq]; exact hy.1
  set q := cdx24Rot45 y
  have hqnorm : q 0 ^ 2 + q 1 ^ 2 ≤ cdx24R0 ^ 2 := by
    rw [← euc2_norm_sq_expand, cdx24Rot45_norm_sq]; exact hynorm
  have hq1_eq : Real.sqrt 2 * q 1 = y 0 - y 1 := by
    have := (cdx24Rot45_diff q).symm; rwa [cdx24Rot45_invol] at this
  have hq1_lo : 0 ≤ q 1 := by nlinarith [hy.2.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hq1_hi : q 1 ≤ cdx24T0 := by
    have := cdx24_sqrt2_T0
    nlinarith [hy.2.2, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hq1_lt : |q 1| < P.R / 2 := by
    rw [abs_of_nonneg hq1_lo]
    linarith [hq1_hi, cdx24T0_eq, P.hR_eq, cdx24R0_pos, P.he0]
  have hq1_sq : q 1 ^ 2 < P.R ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (q 1)]
  have hden_pos : 0 < P.R ^ 2 - q 1 ^ 2 := by linarith
  set s := q 0 / Real.sqrt (P.R ^ 2 - q 1 ^ 2)
  have hs_sq : s ^ 2 ≤ cdx24R0 ^ 2 / P.R ^ 2 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt hden_pos.le, div_le_div_iff₀ hden_pos (sq_pos_of_pos hR0)]
    have hRlt : cdx24R0 ^ 2 ≤ P.R ^ 2 := by nlinarith [P.hR_eq, cdx24R0_pos, P.he0]
    nlinarith [sq_nonneg (q 1)]
  have h1s_ge : (P.R ^ 2 - cdx24R0 ^ 2) / P.R ^ 2 ≤ 1 - s ^ 2 := by
    have hEq : 1 - cdx24R0 ^ 2 / P.R ^ 2 = (P.R ^ 2 - cdx24R0 ^ 2) / P.R ^ 2 := by
      field_simp [hR0.ne']
    linarith
  have hs_le1 : s ^ 2 ≤ 1 := by
    have : 0 < (P.R ^ 2 - cdx24R0 ^ 2) / P.R ^ 2 :=
      div_pos (by nlinarith [P.hR_eq, cdx24R0_pos, P.he0]) (sq_pos_of_pos hR0)
    linarith
  have h1s_pos : 0 < 1 - s ^ 2 := by
    have : 0 < (P.R ^ 2 - cdx24R0 ^ 2) / P.R ^ 2 :=
      div_pos (by nlinarith [P.hR_eq, cdx24R0_pos, P.he0]) (sq_pos_of_pos hR0)
    linarith
  have hqt : |q 1 - cdx24Ct| ≤ cdx24Ct := by
    rw [abs_le]; unfold cdx24Ct; constructor <;> linarith
  set w := cdx24PsiInv P.h P.μ (cdx24UpsInv P.R q)
  have hw0 : w 0 = s := by simp [w, cdx24PsiInv, cdx24UpsInv, cdx24Mk2_apply0, s]
  have hw1 : w 1 = (q 1 - cdx24Ct) / P.h * Real.sqrt (cdx24SoftPos P.μ s) := by
    simp [w, cdx24PsiInv, cdx24UpsInv, cdx24Mk2_apply0, cdx24Mk2_apply1, s]
  have hw_lt1 : ‖w‖ ^ 2 < 1 := by
    rw [euc2_norm_sq_expand, hw0, hw1, mul_pow, Real.sq_sqrt (cdx24SoftPos_pos P.hμ0 s).le]
    rw [div_pow (q 1 - cdx24Ct) P.h]
    have hsp_le : cdx24SoftPos P.μ s ≤ (1 - s ^ 2) + P.μ / 2 := cdx24SoftPos_le_add P.hμ0 hs_le1
    have hqt2 : (q 1 - cdx24Ct) ^ 2 ≤ cdx24Ct ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqt 2
    have hfrac : (q 1 - cdx24Ct) ^ 2 / P.h ^ 2 * cdx24SoftPos P.μ s ≤
        (cdx24Ct ^ 2 / P.h ^ 2) * ((1 - s ^ 2) + P.μ / 2) := by
      have h1 : (q 1 - cdx24Ct) ^ 2 / P.h ^ 2 ≤ cdx24Ct ^ 2 / P.h ^ 2 :=
        div_le_div_of_nonneg_right hqt2 (sq_nonneg P.h)
      exact mul_le_mul h1 hsp_le (cdx24SoftPos_pos P.hμ0 s).le (by positivity)
    have hμ_strict : P.μ / 2 < ((P.h ^ 2 - cdx24Ct ^ 2) / cdx24Ct ^ 2) * (1 - s ^ 2) := by
      have hposβ : 0 < (P.h ^ 2 - cdx24Ct ^ 2) / cdx24Ct ^ 2 :=
        div_pos (by nlinarith [P.hh_eq, cdx24Ct_pos, P.he0]) (sq_pos_of_pos cdx24Ct_pos)
      have hle := P.hμ_cov.trans (mul_le_mul_of_nonneg_left h1s_ge hposβ.le)
      linarith [P.hμ0]
    have hkey : cdx24Ct ^ 2 / P.h ^ 2 * ((1 - s ^ 2) + P.μ / 2) < 1 - s ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hh0)]
      have hmul := mul_lt_mul_of_pos_left hμ_strict (sq_pos_of_pos cdx24Ct_pos)
      have hsimp : cdx24Ct ^ 2 * (((P.h ^ 2 - cdx24Ct ^ 2) / cdx24Ct ^ 2) * (1 - s ^ 2)) =
          (P.h ^ 2 - cdx24Ct ^ 2) * (1 - s ^ 2) := by
        field_simp [cdx24Ct_pos.ne']
      rw [hsimp] at hmul
      have hlin : cdx24Ct ^ 2 * ((1 - s ^ 2) + P.μ / 2) - (1 - s ^ 2) * P.h ^ 2 =
          cdx24Ct ^ 2 * (P.μ / 2) - (P.h ^ 2 - cdx24Ct ^ 2) * (1 - s ^ 2) := by ring
      linarith only [hmul, hlin]
    linarith only [hfrac, hkey]
  have hy_open : y ∈ D.openImg := by
    refine ⟨hq1_lt, hw_lt1.trans ?_⟩
    have : 0 < 3 / (1 + 4 * P.γ) := by positivity [P.hγ0]
    linarith
  have hinv_lt1 : ‖D.φ_inv y‖ < 1 := by
    change ‖cdx24ThetaInv P.γ w‖ < 1
    have hd : 0 < 1 + P.γ - P.γ * ‖w‖ ^ 2 := by nlinarith [P.hγ0]
    have hsq : ‖cdx24ThetaInv P.γ w‖ ^ 2 = ‖w‖ ^ 2 / (1 + P.γ - P.γ * ‖w‖ ^ 2) := by
      unfold cdx24ThetaInv
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hd.le]
      ring
    have hlt : ‖cdx24ThetaInv P.γ w‖ ^ 2 < 1 := by
      rw [hsq, div_lt_one hd]; nlinarith [P.hγ0]
    nlinarith [norm_nonneg (cdx24ThetaInv P.γ w)]
  exact ⟨D.φ_inv y, mem_ball_zero_iff.mpr hinv_lt1, D.right_inv y hy_open⟩

/-- Tight bound on `(cdx24QuarterSlabDisc ε ...).disc` in both norm and `u 0 - u 1`. -/
theorem cdx24_quarterSlabDisc_disc_subset
    {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16) :
    (cdx24QuarterSlabDisc ε hε0 hε16).disc ⊆
      {u : Euc 2 | ‖u‖ ≤ Real.sqrt (25 / 128) + ε ∧
        -ε ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ 5 / 64 + ε} := by
  let P := cdx24MkSlabParams hε0 hε16
  have hR0 : 0 < P.R := by linarith [P.hR_eq, cdx24R0_pos, P.he0]
  have hh0 : 0 < P.h := by linarith [P.hh_eq, cdx24Ct_pos, P.he0]
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  set w := cdx24Theta P.γ u
  have hw1 : ‖w‖ ^ 2 ≤ 1 := by
    rw [cdx24Theta_norm_sq P.hγ0 u]
    have hd : 0 < 1 + P.γ * ‖u‖ ^ 2 := by positivity [P.hγ0]
    rw [div_le_one hd]
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    nlinarith [P.hγ0]
  have hw_exp : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by rwa [euc2_norm_sq_expand] at hw1
  have hw0_sq : w 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 1)]
  set p := cdx24Psi P.h P.μ w
  have hp0 : p 0 = w 0 := by simp [p, cdx24Psi, cdx24Mk2_apply0]
  have hp1_abs : |p 1 - cdx24Ct| ≤ P.h := by
    have hsp := cdx24SoftPos_pos P.hμ0 (w 0)
    have hgt := cdx24SoftPos_gt_sub P.hμ0 (w 0)
    have hrat : |w 1| / Real.sqrt (cdx24SoftPos P.μ (w 0)) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hsp)]
      have hsq : |w 1| ^ 2 ≤ (Real.sqrt (cdx24SoftPos P.μ (w 0))) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hsp.le]; linarith
      nlinarith [abs_nonneg (w 1), Real.sqrt_nonneg (cdx24SoftPos P.μ (w 0))]
    have hval : p 1 - cdx24Ct = P.h * w 1 / Real.sqrt (cdx24SoftPos P.μ (w 0)) := by
      simp [p, cdx24Psi, cdx24Mk2_apply1]
    rw [hval, abs_div, abs_mul, abs_of_pos hh0, abs_of_pos (Real.sqrt_pos.mpr hsp), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hrat hh0.le).trans (by linarith)
  have hp1_lo : -(P.e / 2) ≤ p 1 := by linarith [(abs_le.mp hp1_abs).1, P.hh_eq]
  have hp1_hi : p 1 ≤ cdx24T0 + P.e / 2 := by
    have : 2 * cdx24Ct = cdx24T0 := by unfold cdx24Ct; ring
    linarith [(abs_le.mp hp1_abs).2, P.hh_eq]
  have hp1_sq : p 1 ^ 2 < P.R ^ 2 := by
    have h1 : |p 1| < P.R := by
      rw [abs_lt]; constructor <;> linarith [cdx24T0_eq, P.hR_eq, P.he0, P.he64, cdx24R0_pos]
    simpa using sq_lt_sq.mpr (by rwa [abs_of_pos hR0])
  have hnorm_sq : ‖cdx24SlabPhi P u‖ ^ 2 ≤ P.R ^ 2 := by
    dsimp only [cdx24SlabPhi]
    rw [cdx24Rot45_norm_sq, cdx24Ups, cdx24Mk2_norm_sq, mul_pow, Real.sq_sqrt (by linarith)]
    rw [hp0]
    nlinarith [hw0_sq, hp1_sq]
  have hnorm : ‖cdx24SlabPhi P u‖ ≤ P.R := by nlinarith [norm_nonneg (cdx24SlabPhi P u)]
  have hdiff : cdx24SlabPhi P u 0 - cdx24SlabPhi P u 1 = Real.sqrt 2 * p 1 := by
    dsimp only [cdx24SlabPhi]
    rw [cdx24Rot45_diff]
    simp [cdx24Ups, cdx24Mk2_apply1, p, w]
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he_eq : P.e = ε / 4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · change ‖cdx24SlabPhi P u‖ ≤ cdx24R0 + ε
    linarith [P.hR_eq]
  · change -ε ≤ cdx24SlabPhi P u 0 - cdx24SlabPhi P u 1
    rw [hdiff]; nlinarith [hp1_lo]
  · change cdx24SlabPhi P u 0 - cdx24SlabPhi P u 1 ≤ 5 / 64 + ε
    rw [hdiff]; have := cdx24_sqrt2_T0; nlinarith [hp1_hi]

/-- The entire open image of `cdx24QuarterSlabDisc ε` lies inside `ball 0 1` (`⊆ ball 0 2`). -/
theorem cdx24_quarterSlabDisc_openImg_subset_ball1
    {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16) :
    (cdx24QuarterSlabDisc ε hε0 hε16).openImg ⊆ Metric.ball (0 : Euc 2) 1 := by
  let P := cdx24MkSlabParams hε0 hε16
  have hR0 : 0 < P.R := by linarith [P.hR_eq, cdx24R0_pos, P.he0]
  intro y hy
  rw [← (cdx24QuarterSlabDisc ε hε0 hε16).maps_to] at hy
  rcases hy with ⟨u, hu, rfl⟩
  have hu2 : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
  have hw_lt : ‖cdx24Theta P.γ u‖ ^ 2 < 1 + 3 / (1 + 4 * P.γ) := cdx24Theta_ball2_bound P.hγ0 hu2
  have hw0_lt : (cdx24Theta P.γ u) 0 ^ 2 < 1 + 1 / 16 := by
    have h1 := hw_lt
    rw [euc2_norm_sq_expand] at h1
    nlinarith [sq_nonneg ((cdx24Theta P.γ u) 1), P.hδ_le, P.hμ4]
  have ht_lt : |cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1| < P.R / 2 := P.t_lt_halfR hw_lt.le
  have ht_sq : cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1 ^ 2 < P.R ^ 2 := by
    have h1 : |cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1| < P.R := by linarith
    simpa using sq_lt_sq.mpr (by rwa [abs_of_pos hR0])
  have hR_lt : P.R < 1 / 2 := by linarith [P.hR_eq, cdx24R0_bounds.2, P.he64]
  have hnorm_sq : ‖cdx24SlabPhi P u‖ ^ 2 < 1 := by
    dsimp only [cdx24SlabPhi]
    rw [cdx24Rot45_norm_sq, cdx24Ups, cdx24Mk2_norm_sq, mul_pow, Real.sq_sqrt (by linarith)]
    have hp0 : cdx24Psi P.h P.μ (cdx24Theta P.γ u) 0 = (cdx24Theta P.γ u) 0 := by
      simp [cdx24Psi, cdx24Mk2_apply0]
    rw [hp0]
    have h1 : (cdx24Theta P.γ u) 0 ^ 2 * (P.R ^ 2 - cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1 ^ 2) +
        cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1 ^ 2 ≤
        (1 + 1 / 16) * P.R ^ 2 := by
      nlinarith [ht_sq, hw0_lt, sq_nonneg (cdx24Psi P.h P.μ (cdx24Theta P.γ u) 1)]
    nlinarith [hR0, hR_lt]
  rw [mem_ball_zero_iff]
  change ‖cdx24SlabPhi P u‖ < 1
  nlinarith [norm_nonneg (cdx24SlabPhi P u)]

/-- Any `u` in the `ε`-slab lies within `< 4 * ε` of `cdx24P2ConvexQuarterGuard`. -/
theorem cdx24_quarterSlab_subset_thickening {ε δ : ℝ} (hε0 : 0 < ε) (h4 : 4 * ε ≤ δ) :
    {u : Euc 2 | ‖u‖ ≤ Real.sqrt (25 / 128) + ε ∧ -ε ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ 5 / 64 + ε} ⊆
      Metric.thickening δ cdx24P2ConvexQuarterGuard := by
  intro u ⟨hu_n, hu_lo, hu_hi⟩
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  set q := cdx24Rot45 u
  have hq1_eq : Real.sqrt 2 * q 1 = u 0 - u 1 := by
    have := (cdx24Rot45_diff q).symm; rwa [cdx24Rot45_invol] at this
  set t' : ℝ := max 0 (min cdx24T0 (q 1))
  have ht'_lo : 0 ≤ t' := le_max_left _ _
  have ht'_hi : t' ≤ cdx24T0 := max_le (by rw [cdx24T0_eq]; linarith [cdx24R0_pos]) (min_le_left _ _)
  have hdt : |q 1 - t'| ≤ ε / Real.sqrt 2 := by
    have hq_lo : -(ε / Real.sqrt 2) ≤ q 1 := by
      have h1 : Real.sqrt 2 * (-(ε / Real.sqrt 2)) = -ε := by field_simp [hs2_pos.ne']
      nlinarith
    have hq_hi : q 1 ≤ cdx24T0 + ε / Real.sqrt 2 := by
      have := cdx24_sqrt2_T0
      have h1 : Real.sqrt 2 * (cdx24T0 + ε / Real.sqrt 2) = 5 / 64 + ε := by
        rw [mul_add, this, mul_div_cancel₀ _ hs2_pos.ne']
      nlinarith
    rw [abs_le]; dsimp only [t']
    constructor
    · by_cases h1 : q 1 ≤ cdx24T0
      · rw [min_eq_right h1]
        by_cases h2 : 0 ≤ q 1
        · rw [max_eq_right h2]; linarith [div_pos hε0 hs2_pos]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by rw [cdx24T0_eq]; linarith [cdx24R0_pos])]
        linarith [div_pos hε0 hs2_pos]
    · by_cases h1 : q 1 ≤ cdx24T0
      · rw [min_eq_right h1]
        by_cases h2 : 0 ≤ q 1
        · rw [max_eq_right h2]; linarith [div_pos hε0 hs2_pos]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith [div_pos hε0 hs2_pos]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by rw [cdx24T0_eq]; linarith [cdx24R0_pos])]
        linarith
  set v := cdx24Rot45 (cdx24Mk2 (q 0) t')
  have huv : ‖u - v‖ ≤ ε := by
    have hsub : u - v = cdx24Rot45 (q - cdx24Mk2 (q 0) t') := by
      conv_lhs => rw [← cdx24Rot45_invol u]
      exact cdx24Rot45_sub q (cdx24Mk2 (q 0) t')
    have hsq : ‖u - v‖ ^ 2 = (q 1 - t') ^ 2 := by
      rw [hsub, cdx24Rot45_norm_sq, euc2_norm_sq_expand]
      simp [cdx24Mk2_apply0, cdx24Mk2_apply1]
    have hle : ‖u - v‖ ≤ |q 1 - t'| := by
      have : ‖u - v‖ ^ 2 = |q 1 - t'| ^ 2 := by rw [hsq, sq_abs]
      nlinarith [norm_nonneg (u - v), abs_nonneg (q 1 - t')]
    have hdiv : ε / Real.sqrt 2 ≤ ε := div_le_self hε0.le hs2_ge1
    linarith
  have hv_diff_lo : 0 ≤ v 0 - v 1 := by
    dsimp only [v]; rw [cdx24Rot45_diff, cdx24Mk2_apply1]; exact mul_nonneg hs2_pos.le ht'_lo
  have hv_diff_hi : v 0 - v 1 ≤ 5 / 64 := by
    dsimp only [v]; rw [cdx24Rot45_diff, cdx24Mk2_apply1]
    have := cdx24_sqrt2_T0; nlinarith
  have hv_norm : ‖v‖ ≤ cdx24R0 + 2 * ε := by
    have htri := norm_add_le (v - u) u
    rw [sub_add_cancel, norm_sub_rev] at htri
    change ‖u‖ ≤ cdx24R0 + ε at hu_n
    linarith
  by_cases hv_le : ‖v‖ ≤ cdx24R0
  · refine Metric.mem_thickening_iff.mpr ⟨v, ⟨?_, hv_diff_lo, hv_diff_hi⟩, ?_⟩
    · rw [← cdx24R0_sq]; nlinarith [norm_nonneg v]
    · rw [dist_eq_norm]; linarith
  · push Not at hv_le
    have hv_pos : 0 < ‖v‖ := cdx24R0_pos.trans hv_le
    let s : ℝ := cdx24R0 / ‖v‖
    have hs0 : 0 < s := div_pos cdx24R0_pos hv_pos
    have hs1 : s < 1 := (div_lt_one hv_pos).mpr hv_le
    let w : Euc 2 := s • v
    have hw_mem : w ∈ cdx24P2ConvexQuarterGuard := by
      refine ⟨?_, ?_, ?_⟩
      · change ‖s • v‖ ^ 2 ≤ 25 / 128
        rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_pow, ← cdx24R0_sq]
        dsimp only [s]; field_simp [hv_pos.ne']; rfl
      · simp only [w, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [w, PiLp.smul_apply, smul_eq_mul]; nlinarith
    have hvw : ‖v - w‖ ≤ 2 * ε := by
      have hsub : v - w = (1 - s) • v := by dsimp only [w]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hmul : (1 - s) * ‖v‖ = ‖v‖ - cdx24R0 := by dsimp only [s]; field_simp [hv_pos.ne']
      linarith
    refine Metric.mem_thickening_iff.mpr ⟨w, hw_mem, ?_⟩
    rw [dist_eq_norm]
    have htri := norm_add_le (u - v) (v - w)
    rw [show (u - v) + (v - w) = u - w by abel] at htri
    linarith

end QuarterSlabDisc

/-! ## Section 3: Composition of `EmbeddedDisc2D` Charts -/

section ComposeEmbeddedDisc

/-- Compose `D_outer` and `D_inner` when `D_inner.openImg ⊆ ball 0 2`. -/
def cdx24ComposeEmbeddedDisc2D (D_outer D_inner : EmbeddedDisc2D)
    (hsub : D_inner.openImg ⊆ Metric.ball (0 : Euc 2) 2) : EmbeddedDisc2D where
  φ := D_outer.φ ∘ D_inner.φ
  φ_inv := D_inner.φ_inv ∘ D_outer.φ_inv
  openImg := D_outer.φ '' D_inner.openImg
  isOpen_img := by
    have hEq : D_outer.φ '' D_inner.openImg = D_outer.openImg ∩ D_outer.φ_inv ⁻¹' D_inner.openImg := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨D_outer.maps_to ▸ ⟨w, hsub hw, rfl⟩,
          by rw [Set.mem_preimage, D_outer.left_inv w (hsub hw)]; exact hw⟩
      · rintro ⟨hy, hy'⟩
        exact ⟨D_outer.φ_inv y, hy', D_outer.right_inv y hy⟩
    rw [hEq]
    exact D_outer.cd_inv.continuousOn.isOpen_inter_preimage D_outer.isOpen_img D_inner.isOpen_img
  cd_φ := fun u hu => by
    have h1 := D_inner.cd_φ u hu
    have hmem : D_inner.φ u ∈ Metric.ball (0 : Euc 2) 2 := hsub (D_inner.maps_to ▸ ⟨u, hu, rfl⟩)
    have h2 := D_outer.cd_φ (D_inner.φ u) hmem
    exact (h2.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).comp_contDiffWithinAt u h1
  cd_inv := fun y hy => by
    rcases hy with ⟨w, hw, rfl⟩
    have hyO : D_outer.φ w ∈ D_outer.openImg := D_outer.maps_to ▸ ⟨w, hsub hw, rfl⟩
    have h1 := (D_outer.cd_inv (D_outer.φ w) hyO).contDiffAt (D_outer.isOpen_img.mem_nhds hyO)
    have hinv_eq : D_outer.φ_inv (D_outer.φ w) = w := D_outer.left_inv w (hsub hw)
    have h2 := (D_inner.cd_inv w hw).contDiffAt (D_inner.isOpen_img.mem_nhds hw)
    exact (hinv_eq ▸ h2).comp (D_outer.φ w) h1 |>.contDiffWithinAt
  maps_to := by
    rw [Set.image_comp, D_inner.maps_to]
  left_inv := fun u hu => by
    change D_inner.φ_inv (D_outer.φ_inv (D_outer.φ (D_inner.φ u))) = u
    have hmem : D_inner.φ u ∈ Metric.ball (0 : Euc 2) 2 := hsub (D_inner.maps_to ▸ ⟨u, hu, rfl⟩)
    rw [D_outer.left_inv _ hmem, D_inner.left_inv u hu]
  right_inv := fun y hy => by
    rcases hy with ⟨w, hw, rfl⟩
    change D_outer.φ (D_inner.φ (D_inner.φ_inv (D_outer.φ_inv (D_outer.φ w)))) = D_outer.φ w
    rw [D_outer.left_inv w (hsub hw), D_inner.right_inv w hw]

lemma cdx24_composeEmbeddedDisc2D_disc (D_outer D_inner : EmbeddedDisc2D)
    (hsub : D_inner.openImg ⊆ Metric.ball (0 : Euc 2) 2) :
    (cdx24ComposeEmbeddedDisc2D D_outer D_inner hsub).disc = D_outer.φ '' D_inner.disc := by
  unfold EmbeddedDisc2D.disc cdx24ComposeEmbeddedDisc2D
  exact Set.image_comp D_outer.φ D_inner.φ (Metric.closedBall (0 : Euc 2) 1)

lemma cdx24_composeEmbeddedDisc2D_openImg_subset (D_outer D_inner : EmbeddedDisc2D)
    (hsub : D_inner.openImg ⊆ Metric.ball (0 : Euc 2) 2) :
    (cdx24ComposeEmbeddedDisc2D D_outer D_inner hsub).openImg ⊆ D_outer.openImg := by
  change D_outer.φ '' D_inner.openImg ⊆ D_outer.openImg
  rw [← D_outer.maps_to]
  exact Set.image_mono hsub

lemma cdx24_composeEmbeddedDisc2D_interior_subset (D_outer D_inner : EmbeddedDisc2D)
    (hsub : D_inner.openImg ⊆ Metric.ball (0 : Euc 2) 2) :
    D_outer.φ '' interior D_inner.disc ⊆
      interior (cdx24ComposeEmbeddedDisc2D D_outer D_inner hsub).disc := by
  have hInt_sub : interior D_inner.disc ⊆ D_inner.openImg :=
    interior_subset.trans (by
      rw [← D_inner.maps_to]
      exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
  have hOpen : IsOpen (D_outer.φ '' interior D_inner.disc) := by
    have hEq : D_outer.φ '' interior D_inner.disc =
        D_outer.openImg ∩ D_outer.φ_inv ⁻¹' interior D_inner.disc := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨D_outer.maps_to ▸ ⟨w, hsub (hInt_sub hw), rfl⟩,
          by rw [Set.mem_preimage, D_outer.left_inv w (hsub (hInt_sub hw))]; exact hw⟩
      · rintro ⟨hy, hy'⟩
        exact ⟨D_outer.φ_inv y, hy', D_outer.right_inv y hy⟩
    rw [hEq]
    exact D_outer.cd_inv.continuousOn.isOpen_inter_preimage D_outer.isOpen_img isOpen_interior
  refine interior_maximal ?_ hOpen
  rw [cdx24_composeEmbeddedDisc2D_disc]
  exact Set.image_mono interior_subset

end ComposeEmbeddedDisc

#print axioms cdx24QuarterSlabDisc
#print axioms cdx24_quarterSlabDisc_guard_subset_interior
#print axioms cdx24_quarterSlabDisc_disc_subset
#print axioms cdx24_quarterSlabDisc_openImg_subset_ball1
#print axioms cdx24_quarterSlab_subset_thickening
#print axioms cdx24ComposeEmbeddedDisc2D
#print axioms cdx24_composeEmbeddedDisc2D_interior_subset

end Poincare4DModern.Core
