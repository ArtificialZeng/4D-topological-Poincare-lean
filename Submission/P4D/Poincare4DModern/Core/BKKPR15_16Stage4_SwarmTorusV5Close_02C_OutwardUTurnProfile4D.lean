import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02B_LogCollarStraighten4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02C: Localized Outward A-Cap U-Turn Core Curve
(`BKKPR15_16Stage4_SwarmTorusV5Close_02C_OutwardUTurnProfile4D`)

Constructs the `C^∞` core U-turn curve `γ(s) = (v5cUTurnX0 h δ₂ s, v5cUTurnY0 h δ₂ s)` in
`(‖fst‖ - 1, ‖snd‖ - 1)` space for Case 2 (`a > 0`) of the universal outward A-cap repair:
1. Smooth transition monotonicity & strict positive derivative lemmas (`v5c_deriv_smoothTransition_pos`,
   `v5c_smoothTransition_gt_half`).
2. `v5cUTurnRho`, `v5cUTurnAlpha`, `v5cUTurnBX`, `v5cUTurnBY`, `v5cUTurnX0`, `v5cUTurnY0` (`ContDiff ℝ ∞`).
3. `v5cUTurnGamma_speed_pos`: non-vanishing speed `X₀'(s)² + Y₀'(s)² > 0` everywhere on `[0, 1]`.
4. `v5cUTurnGamma_geom`: `Y₀(s) > 0`, `cliffR0/2 < ‖γ(s)‖ < cliffR0 + 3h/2`, strict outwardness on
   `(0, 3/8]`, peak `‖γ(s)‖ = cliffR0 + h` on `[3/16, 3/8]`, and boundary-arc disjointness on `[1/32, 1]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UTurnScalars

/-- Elementary `deriv > 0` for `expNegInvGlue` on `(0, ∞)`. -/
lemma v5c_deriv_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv expNegInvGlue x := by
  have hev : expNegInvGlue =ᶠ[𝓝 x] (fun t : ℝ => Real.exp (-t⁻¹)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t (ht : 0 < t) => by
      simp [expNegInvGlue, not_le.mpr ht]
  have hhd : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹))
      (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have hinv : HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
      have h1 := (hasDerivAt_inv hx.ne').fun_neg
      simpa using h1
    exact hinv.exp
  rw [hev.deriv_eq, hhd.deriv]
  positivity

/-- Strictly positive derivative of `Real.smoothTransition` on `(0, 1)`. -/
lemma v5c_deriv_smoothTransition_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < deriv Real.smoothTransition t := by
  let f : ℝ → ℝ := expNegInvGlue
  let g : ℝ → ℝ := fun x => expNegInvGlue (1 - x)
  have hf_cd : ContDiff ℝ (1 : ℕ∞) f := expNegInvGlue.contDiff (n := (1 : ℕ∞))
  have hf_diff : DifferentiableAt ℝ f t := (hf_cd.differentiable (by simp)) t
  have hf_pos : 0 < f t := expNegInvGlue.pos_of_pos h0
  have hg_pos : 0 < g t := expNegInvGlue.pos_of_pos (by linarith)
  have hden_pos : 0 < f t + g t := by linarith
  have hf' : 0 < deriv f t := v5c_deriv_expNegInvGlue_pos h0
  have hg_hd : HasDerivAt g (-(deriv f (1 - t))) t := by
    have h1' : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2' : HasDerivAt (fun x : ℝ => f (1 - x)) (deriv f (1 - t) * -1) t :=
      ((hf_cd.differentiable (by simp) (1 - t)).hasDerivAt).comp t h1'
    have hval : deriv f (1 - t) * -1 = -(deriv f (1 - t)) := by ring
    rwa [hval] at h2'
  have hg'_pos : 0 < deriv f (1 - t) := v5c_deriv_expNegInvGlue_pos (by linarith)
  have hdiv : HasDerivAt (fun x => f x / (f x + g x))
      ((deriv f t * (f t + g t) - f t * (deriv f t + -(deriv f (1 - t)))) / (f t + g t) ^ 2) t :=
    hf_diff.hasDerivAt.fun_div (hf_diff.hasDerivAt.fun_add hg_hd) hden_pos.ne'
  have hEq : Real.smoothTransition = fun x => f x / (f x + g x) := by
    funext x; simp [Real.smoothTransition, f, g]
  rw [hEq, hdiv.deriv]
  have hnum : deriv f t * (f t + g t) - f t * (deriv f t + -(deriv f (1 - t))) =
      deriv f t * g t + f t * deriv f (1 - t) := by ring
  rw [hnum]
  exact div_pos (by nlinarith) (sq_pos_of_pos hden_pos)

/-- Nonnegative derivative of `Real.smoothTransition` everywhere. -/
lemma v5c_deriv_smoothTransition_nonneg (t : ℝ) :
    0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- Symmetry value `Real.smoothTransition (1 / 2) = 1 / 2`. -/
lemma v5c_smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp [hp.ne']
  ring

/-- Strictly greater than `1/2` for `Real.smoothTransition` past `1/2`. -/
lemma v5c_smoothTransition_gt_half {t : ℝ} (ht : 1 / 2 < t) :
    1 / 2 < Real.smoothTransition t := by
  by_cases h1 : 1 ≤ t
  · rw [Real.smoothTransition.one_of_one_le h1]; norm_num
  · push Not at h1
    have hcont : Continuous Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous
    have hmono : StrictMonoOn Real.smoothTransition (Set.Icc (1 / 2) t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      exact v5c_deriv_smoothTransition_pos (by linarith [hx.1]) (by linarith [hx.2])
    have hlt := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
    rwa [v5c_smoothTransition_half] at hlt

/-- Reusable `HasDerivAt` for affine-rescaled `Real.smoothTransition ((x - a) / b)`. -/
lemma v5c_hasDerivAt_smoothTransition_affine (a b s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.smoothTransition ((x - a) / b))
      (deriv Real.smoothTransition ((s - a) / b) * (1 / b)) s := by
  have hst : DifferentiableAt ℝ Real.smoothTransition ((s - a) / b) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)) _
  have haff : HasDerivAt (fun x : ℝ => (x - a) / b) (1 / b) s := by
    have h1 := ((hasDerivAt_id s).sub_const a).div_const b
    simpa [id_eq] using h1
  exact hst.hasDerivAt.comp s haff

/-- Smooth linear climb: `s` on `s ≤ 1/8`, strictly increasing on `(1/8, 3/16)`, constant `3/16` on `s ≥ 3/16`. -/
def v5cClimb (s : ℝ) : ℝ :=
  s * (1 - Real.smoothTransition ((s - 1 / 8) / (1 / 16))) +
    (3 / 16) * Real.smoothTransition ((s - 1 / 8) / (1 / 16))

lemma contDiff_v5cClimb : ContDiff ℝ ∞ v5cClimb := by
  have hb : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s - 1 / 8) / (1 / 16))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (contDiff_id.mul (contDiff_const.sub hb)).add (contDiff_const.mul hb)

lemma v5cClimb_eq_id {s : ℝ} (hs : s ≤ 1 / 8) : v5cClimb s = s := by
  unfold v5cClimb
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma v5cClimb_eq_const {s : ℝ} (hs : 3 / 16 ≤ s) : v5cClimb s = 3 / 16 := by
  unfold v5cClimb
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 16)).mpr (by linarith))]
  ring

lemma v5cClimb_bounds {s : ℝ} (h0 : 0 ≤ s) : 0 ≤ v5cClimb s ∧ v5cClimb s ≤ 3 / 16 := by
  by_cases h1 : 3 / 16 ≤ s
  · rw [v5cClimb_eq_const h1]; norm_num
  · push Not at h1
    have hb0 := Real.smoothTransition.nonneg ((s - 1 / 8) / (1 / 16))
    have hb1 := Real.smoothTransition.le_one ((s - 1 / 8) / (1 / 16))
    unfold v5cClimb; constructor <;> nlinarith

lemma v5cClimb_pos {s : ℝ} (h0 : 0 < s) : 0 < v5cClimb s := by
  by_cases h1 : 3 / 16 ≤ s
  · rw [v5cClimb_eq_const h1]; norm_num
  · push Not at h1
    have hb0 := Real.smoothTransition.nonneg ((s - 1 / 8) / (1 / 16))
    have hb1 := Real.smoothTransition.le_one ((s - 1 / 8) / (1 / 16))
    unfold v5cClimb; nlinarith

lemma deriv_v5cClimb_pos {s : ℝ} (hs : s < 3 / 16) : 0 < deriv v5cClimb s := by
  let g : ℝ → ℝ := fun x => Real.smoothTransition ((x - 1 / 8) / (1 / 16))
  have hg_hd : HasDerivAt g (deriv Real.smoothTransition ((s - 1 / 8) / (1 / 16)) * (1 / (1 / 16))) s :=
    v5c_hasDerivAt_smoothTransition_affine (1 / 8) (1 / 16) s
  have hhd : HasDerivAt v5cClimb
      (1 * (1 - g s) + s * (0 - deriv Real.smoothTransition ((s - 1 / 8) / (1 / 16)) * (1 / (1 / 16))) +
        (3 / 16) * (deriv Real.smoothTransition ((s - 1 / 8) / (1 / 16)) * (1 / (1 / 16)))) s :=
    ((hasDerivAt_id s).fun_mul ((hasDerivAt_const s (1 : ℝ)).fun_sub hg_hd)).fun_add (hg_hd.const_mul (3 / 16 : ℝ))
  rw [hhd.deriv]
  have hlt1 : g s < 1 := by
    dsimp only [g, Real.smoothTransition]
    have harg : (s - 1 / 8) / (1 / 16 : ℝ) < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
    have hp : 0 < expNegInvGlue (1 - (s - 1 / 8) / (1 / 16 : ℝ)) :=
      expNegInvGlue.pos_of_pos (by linarith)
    have hn : 0 ≤ expNegInvGlue ((s - 1 / 8) / (1 / 16 : ℝ)) := expNegInvGlue.nonneg _
    rw [div_lt_one (by linarith)]; linarith
  have hdn : 0 ≤ deriv Real.smoothTransition ((s - 1 / 8) / (1 / 16)) :=
    v5c_deriv_smoothTransition_nonneg _
  have h16 : (1 : ℝ) / (1 / 16 : ℝ) = 16 := by norm_num
  rw [h16]
  nlinarith

/-- Polar radius profile `ρ_pol(s)` on `s ∈ [0, 1]`. -/
def v5cUTurnRho (h δ₂ s : ℝ) : ℝ :=
  SwarmV5Geom.cliffR0 +
    (16 * h / 3) * v5cClimb s -
    (h + δ₂ / 4) * Real.smoothTransition ((s - 3 / 8) / (3 / 16)) -
    (δ₂ / 4) * Real.smoothTransition ((s - 17 / 32) / (3 / 32))

/-- Polar angle profile `α_pol(s)` on `s ∈ [0, 1]`: `π/4` on `s ≤ 5/32`, dropping to `π/4 - 1/4` at `s ≥ 13/32`. -/
def v5cUTurnAlpha (s : ℝ) : ℝ :=
  Real.pi / 4 - (1 / 4) * Real.smoothTransition ((s - 5 / 32) / (1 / 4))

/-- Horizontal blend `b_X(s)`: `0` on `s ≤ 19/32`, `1` on `s ≥ 3/4`. -/
def v5cUTurnBX (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 19 / 32) / (5 / 32))

/-- Vertical blend `b_Y(s)`: `0` on `s ≤ 3/4`, `1` on `s ≥ 7/8`. -/
def v5cUTurnBY (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 3 / 4) / (1 / 8))

/-- Core curve `γ(s) = (X₀(s), Y₀(s))` in `(‖fst‖ - 1, ‖snd‖ - 1)` space. -/
def v5cUTurnX0 (h δ₂ s : ℝ) : ℝ :=
  (1 - v5cUTurnBX s) * (v5cUTurnRho h δ₂ s * Real.cos (v5cUTurnAlpha s)) +
    v5cUTurnBX s * ((1 - δ₂ * s) * (65 / 64) - 1)

def v5cUTurnY0 (h δ₂ s : ℝ) : ℝ :=
  (1 - v5cUTurnBY s) * (v5cUTurnRho h δ₂ s * Real.sin (v5cUTurnAlpha s)) +
    v5cUTurnBY s * (1 / 64)

lemma contDiff_v5cUTurnRho (h δ₂ : ℝ) : ContDiff ℝ ∞ (v5cUTurnRho h δ₂) := by
  have hb1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s - 3 / 8) / (3 / 16))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hb2 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s - 17 / 32) / (3 / 32))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.add (contDiff_const.mul contDiff_v5cClimb)).sub
    (contDiff_const.mul hb1)).sub (contDiff_const.mul hb2)

lemma contDiff_v5cUTurnAlpha : ContDiff ℝ ∞ v5cUTurnAlpha :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma contDiff_v5cUTurnBX : ContDiff ℝ ∞ v5cUTurnBX :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma contDiff_v5cUTurnBY : ContDiff ℝ ∞ v5cUTurnBY :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma contDiff_v5cUTurnX0 (h δ₂ : ℝ) : ContDiff ℝ ∞ (v5cUTurnX0 h δ₂) :=
  ((contDiff_const.sub contDiff_v5cUTurnBX).mul
    ((contDiff_v5cUTurnRho h δ₂).mul (Real.contDiff_cos.comp contDiff_v5cUTurnAlpha))).add
    (contDiff_v5cUTurnBX.mul (((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul contDiff_const).sub contDiff_const))

lemma contDiff_v5cUTurnY0 (h δ₂ : ℝ) : ContDiff ℝ ∞ (v5cUTurnY0 h δ₂) :=
  ((contDiff_const.sub contDiff_v5cUTurnBY).mul
    ((contDiff_v5cUTurnRho h δ₂).mul (Real.contDiff_sin.comp contDiff_v5cUTurnAlpha))).add
    (contDiff_v5cUTurnBY.mul contDiff_const)

/-- Elementary trig bounds at `α_lo = π/4 - 1/4`. -/
lemma v5c_trig_alphaLo_bounds :
    (37 / 32 : ℝ) / Real.sqrt 2 < Real.cos (Real.pi / 4 - 1 / 4) ∧
    (11 / 16 : ℝ) / Real.sqrt 2 < Real.sin (Real.pi / 4 - 1 / 4) ∧
    Real.sin (Real.pi / 4 - 1 / 4) < (13 / 16 : ℝ) / Real.sqrt 2 := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_eq : Real.cos (Real.pi / 4 - 1 / 4) = (Real.cos (1 / 4) + Real.sin (1 / 4)) / Real.sqrt 2 := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [hsq.ne']; rw [hsq2]
  have hsin_eq : Real.sin (Real.pi / 4 - 1 / 4) = (Real.cos (1 / 4) - Real.sin (1 / 4)) / Real.sqrt 2 := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [hsq.ne']; rw [hsq2]
  have hc_hi : Real.cos (1 / 4) ≤ 1 := Real.cos_le_one _
  have hc_lo : (31 / 32 : ℝ) ≤ Real.cos (1 / 4) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ)); norm_num at h1; linarith
  have hs_hi : Real.sin (1 / 4) ≤ 1 / 4 := Real.sin_le (by norm_num)
  have hs_lo : (3 / 16 : ℝ) < Real.sin (1 / 4) := by
    have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4); norm_num at h1; linarith
  rw [hcos_eq, hsin_eq]
  exact ⟨div_lt_div_of_pos_right (by linarith) hsq,
    div_lt_div_of_pos_right (by linarith) hsq,
    div_lt_div_of_pos_right (by linarith) hsq⟩

lemma v5c_cliffR0_eq : SwarmV5Geom.cliffR0 = Real.sqrt 2 / 64 := rfl

lemma v5cUTurnRho_eq_linear {h δ₂ s : ℝ} (hs : s ≤ 1 / 8) :
    v5cUTurnRho h δ₂ s = SwarmV5Geom.cliffR0 + (16 * h / 3) * s := by
  unfold v5cUTurnRho
  rw [v5cClimb_eq_id hs,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma v5cUTurnRho_eq_hi {h δ₂ s : ℝ} (h1 : 3 / 16 ≤ s) (h2 : s ≤ 3 / 8) :
    v5cUTurnRho h δ₂ s = SwarmV5Geom.cliffR0 + h := by
  unfold v5cUTurnRho
  rw [v5cClimb_eq_const h1,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma v5cUTurnRho_eq_low {h δ₂ s : ℝ} (hs : 5 / 8 ≤ s) :
    v5cUTurnRho h δ₂ s = SwarmV5Geom.cliffR0 - δ₂ / 2 := by
  unfold v5cUTurnRho
  rw [v5cClimb_eq_const (by linarith),
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 3 / 16)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 3 / 32)).mpr (by linarith))]
  ring

lemma v5cUTurnRho_bounds {h δ₂ s : ℝ} (hh0 : 0 < h) (hδ0 : 0 < δ₂) (h0 : 0 ≤ s) :
    SwarmV5Geom.cliffR0 - δ₂ / 2 ≤ v5cUTurnRho h δ₂ s ∧
    v5cUTurnRho h δ₂ s ≤ SwarmV5Geom.cliffR0 + h := by
  have hc := v5cClimb_bounds h0
  have hb1_0 := Real.smoothTransition.nonneg ((s - 3 / 8) / (3 / 16))
  have hb1_1 := Real.smoothTransition.le_one ((s - 3 / 8) / (3 / 16))
  have hb2_0 := Real.smoothTransition.nonneg ((s - 17 / 32) / (3 / 32))
  have hb2_1 := Real.smoothTransition.le_one ((s - 17 / 32) / (3 / 32))
  by_cases h38 : s ≤ 3 / 8
  · have h1 : Real.smoothTransition ((s - 3 / 8) / (3 / 16)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have h2 : Real.smoothTransition ((s - 17 / 32) / (3 / 32)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    unfold v5cUTurnRho; rw [h1, h2]; constructor <;> nlinarith
  · push Not at h38
    have hc1 : v5cClimb s = 3 / 16 := v5cClimb_eq_const (by linarith)
    unfold v5cUTurnRho; rw [hc1]; constructor <;> nlinarith

lemma v5cUTurnRho_gt_cliffR0 {h δ₂ s : ℝ} (hh0 : 0 < h) (h0 : 0 < s) (h38 : s ≤ 3 / 8) :
    SwarmV5Geom.cliffR0 < v5cUTurnRho h δ₂ s := by
  have h1 : Real.smoothTransition ((s - 3 / 8) / (3 / 16)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have h2 : Real.smoothTransition ((s - 17 / 32) / (3 / 32)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  unfold v5cUTurnRho; rw [h1, h2]
  have hcp := v5cClimb_pos h0
  nlinarith

lemma v5cUTurnRho_le_mid {h δ₂ s : ℝ} (hδ0 : 0 < δ₂) (hs : 9 / 16 ≤ s) :
    v5cUTurnRho h δ₂ s ≤ SwarmV5Geom.cliffR0 - δ₂ / 4 := by
  unfold v5cUTurnRho
  rw [v5cClimb_eq_const (by linarith),
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 3 / 16)).mpr (by linarith))]
  have hb2 := Real.smoothTransition.nonneg ((s - 17 / 32) / (3 / 32))
  nlinarith

lemma v5cUTurnAlpha_eq_pi4 {s : ℝ} (hs : s ≤ 5 / 32) : v5cUTurnAlpha s = Real.pi / 4 := by
  unfold v5cUTurnAlpha
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma v5cUTurnAlpha_eq_lo {s : ℝ} (hs : 13 / 32 ≤ s) : v5cUTurnAlpha s = Real.pi / 4 - 1 / 4 := by
  unfold v5cUTurnAlpha
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 4)).mpr (by linarith))]
  ring

lemma v5cUTurnAlpha_bounds (s : ℝ) :
    Real.pi / 4 - 1 / 4 ≤ v5cUTurnAlpha s ∧ v5cUTurnAlpha s ≤ Real.pi / 4 := by
  have hb0 := Real.smoothTransition.nonneg ((s - 5 / 32) / (1 / 4))
  have hb1 := Real.smoothTransition.le_one ((s - 5 / 32) / (1 / 4))
  unfold v5cUTurnAlpha; constructor <;> linarith

lemma v5cUTurnAlpha_lt_bdy {s : ℝ} (hs : 3 / 8 ≤ s) : v5cUTurnAlpha s < Real.pi / 4 - 1 / 8 := by
  unfold v5cUTurnAlpha
  have hgt : 1 / 2 < Real.smoothTransition ((s - 5 / 32) / (1 / 4)) :=
    v5c_smoothTransition_gt_half (by linarith)
  linarith

lemma deriv_v5cUTurnAlpha_neg {s : ℝ} (h1 : 5 / 32 < s) (h2 : s < 13 / 32) :
    deriv v5cUTurnAlpha s < 0 := by
  have hb := v5c_hasDerivAt_smoothTransition_affine (5 / 32) (1 / 4) s
  have hc : HasDerivAt v5cUTurnAlpha
      (0 - (1 / 4) * (deriv Real.smoothTransition ((s - 5 / 32) / (1 / 4)) * (1 / (1 / 4)))) s :=
    (hasDerivAt_const s (Real.pi / 4)).fun_sub (hb.const_mul (1 / 4 : ℝ))
  rw [hc.deriv]
  have hp := v5c_deriv_smoothTransition_pos (t := (s - 5 / 32) / (1 / 4)) (by linarith) (by linarith)
  have h4 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
  rw [h4]; nlinarith

lemma deriv_v5cUTurnRho_pos {h δ₂ s : ℝ} (hh0 : 0 < h) (hs : s < 3 / 16) :
    0 < deriv (v5cUTurnRho h δ₂) s := by
  have hev : v5cUTurnRho h δ₂ =ᶠ[𝓝 s] fun x => SwarmV5Geom.cliffR0 + (16 * h / 3) * v5cClimb x :=
    Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < 3 / 8)) fun x (hx : x < 3 / 8) => by
      unfold v5cUTurnRho
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
      ring
  rw [hev.deriv_eq]
  have hhd : HasDerivAt (fun x => SwarmV5Geom.cliffR0 + (16 * h / 3) * v5cClimb x)
      ((16 * h / 3) * deriv v5cClimb s) s := by
    have := ((contDiff_v5cClimb.differentiable (by simp) s).hasDerivAt).const_mul (16 * h / 3)
    simpa using this.const_add SwarmV5Geom.cliffR0
  rw [hhd.deriv]
  exact mul_pos (by positivity) (deriv_v5cClimb_pos hs)

lemma deriv_v5cUTurnRho_neg {h δ₂ s : ℝ} (hh0 : 0 < h) (hδ0 : 0 < δ₂)
    (h1 : 3 / 8 < s) (h2 : s < 5 / 8) :
    deriv (v5cUTurnRho h δ₂) s < 0 := by
  have hev : v5cUTurnRho h δ₂ =ᶠ[𝓝 s] fun x =>
      (SwarmV5Geom.cliffR0 + h) -
        (h + δ₂ / 4) * Real.smoothTransition ((x - 3 / 8) / (3 / 16)) -
        (δ₂ / 4) * Real.smoothTransition ((x - 17 / 32) / (3 / 32)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 3 / 16 < s)) fun x (hx : 3 / 16 < x) => by
      unfold v5cUTurnRho; rw [v5cClimb_eq_const hx.le]; ring
  rw [hev.deriv_eq]
  have hb1 := v5c_hasDerivAt_smoothTransition_affine (3 / 8) (3 / 16) s
  have hb2 := v5c_hasDerivAt_smoothTransition_affine (17 / 32) (3 / 32) s
  have hhd := ((hasDerivAt_const s (SwarmV5Geom.cliffR0 + h)).fun_sub (hb1.const_mul (h + δ₂ / 4))).fun_sub
    (hb2.const_mul (δ₂ / 4))
  rw [hhd.deriv]
  have hd1_nn := v5c_deriv_smoothTransition_nonneg ((s - 3 / 8) / (3 / 16))
  have hd2_nn := v5c_deriv_smoothTransition_nonneg ((s - 17 / 32) / (3 / 32))
  have h163 : (1 : ℝ) / (3 / 16 : ℝ) = 16 / 3 := by norm_num
  have h323 : (1 : ℝ) / (3 / 32 : ℝ) = 32 / 3 := by norm_num
  rw [h163, h323]
  by_cases hs9 : s < 9 / 16
  · have hd1_pos := v5c_deriv_smoothTransition_pos (t := (s - 3 / 8) / (3 / 16)) (by linarith) (by linarith)
    nlinarith
  · have hd2_pos := v5c_deriv_smoothTransition_pos (t := (s - 17 / 32) / (3 / 32)) (by linarith) (by linarith)
    nlinarith

lemma deriv_v5cUTurnRho_nonpos_of_ge {h δ₂ s : ℝ} (hh0 : 0 < h) (hδ0 : 0 < δ₂) (hs : 3 / 8 ≤ s) :
    deriv (v5cUTurnRho h δ₂) s ≤ 0 := by
  by_cases h1 : s = 3 / 8
  · subst h1
    have hlt : ∀ᶠ x in 𝓝[>] (3 / 8 : ℝ), deriv (v5cUTurnRho h δ₂) x ≤ 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (3 / 8 : ℝ) < 5 / 8))
        fun x hx => (deriv_v5cUTurnRho_neg hh0 hδ0 hx.1 hx.2).le
    have hcont : Continuous (deriv (v5cUTurnRho h δ₂)) :=
      (contDiff_v5cUTurnRho h δ₂).continuous_deriv (by simp)
    exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlt
  · by_cases h2 : s < 5 / 8
    · exact (deriv_v5cUTurnRho_neg hh0 hδ0 (lt_of_le_of_ne hs (Ne.symm h1)) h2).le
    · push Not at h2
      by_cases h3 : 5 / 8 < s
      · have hev : v5cUTurnRho h δ₂ =ᶠ[𝓝 s] fun _ => SwarmV5Geom.cliffR0 - δ₂ / 2 :=
          Filter.eventually_of_mem (Ioi_mem_nhds h3) fun x (hx : 5 / 8 < x) => v5cUTurnRho_eq_low hx.le
        rw [hev.deriv_eq, deriv_const]
      · have hEq : s = 5 / 8 := le_antisymm (not_lt.mp h3) h2
        subst hEq
        have hlt : ∀ᶠ x in 𝓝[>] (5 / 8 : ℝ), deriv (v5cUTurnRho h δ₂) x ≤ 0 :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 5 / 8 < x) => by
            have hev : v5cUTurnRho h δ₂ =ᶠ[𝓝 x] fun _ => SwarmV5Geom.cliffR0 - δ₂ / 2 :=
              Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 5 / 8 < y) => v5cUTurnRho_eq_low hy.le
            rw [hev.deriv_eq, deriv_const]
        have hcont : Continuous (deriv (v5cUTurnRho h δ₂)) :=
          (contDiff_v5cUTurnRho h δ₂).continuous_deriv (by simp)
        exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlt

end UTurnScalars

section UTurnCurve

/-- Key non-vanishing speed for the core curve `γ(s) = (X₀(s), Y₀(s))` on `[0, 1]`. -/
lemma v5cUTurnGamma_speed_pos {h δ₂ s : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 64) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < deriv (v5cUTurnX0 h δ₂) s ^ 2 + deriv (v5cUTurnY0 h δ₂) s ^ 2 := by
  have hρ_bd := v5cUTurnRho_bounds hh0 hδ0 hs0
  have hρ_pos : 0 < v5cUTurnRho h δ₂ s := by
    have hsq : (1 : ℝ) < Real.sqrt 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    rw [v5c_cliffR0_eq] at hρ_bd; linarith
  by_cases h19 : s < 19 / 32
  · have hevX : v5cUTurnX0 h δ₂ =ᶠ[𝓝 s] fun x => v5cUTurnRho h δ₂ x * Real.cos (v5cUTurnAlpha x) :=
      Filter.eventually_of_mem (Iio_mem_nhds h19) fun x (hx : x < 19 / 32) => by
        unfold v5cUTurnX0 v5cUTurnBX
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
        ring
    have hevY : v5cUTurnY0 h δ₂ =ᶠ[𝓝 s] fun x => v5cUTurnRho h δ₂ x * Real.sin (v5cUTurnAlpha x) :=
      Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < 3 / 4)) fun x (hx : x < 3 / 4) => by
        unfold v5cUTurnY0 v5cUTurnBY
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
        ring
    have hdρ := ((contDiff_v5cUTurnRho h δ₂).differentiable (by simp) s).hasDerivAt
    have hdα := (contDiff_v5cUTurnAlpha.differentiable (by simp) s).hasDerivAt
    have hdX := hdρ.fun_mul (hdα.cos)
    have hdY := hdρ.fun_mul (hdα.sin)
    rw [hevX.deriv_eq, hevY.deriv_eq, hdX.deriv, hdY.deriv]
    have hpyth :
        (deriv (v5cUTurnRho h δ₂) s * Real.cos (v5cUTurnAlpha s) +
            v5cUTurnRho h δ₂ s * (-Real.sin (v5cUTurnAlpha s) * deriv v5cUTurnAlpha s)) ^ 2 +
          (deriv (v5cUTurnRho h δ₂) s * Real.sin (v5cUTurnAlpha s) +
            v5cUTurnRho h δ₂ s * (Real.cos (v5cUTurnAlpha s) * deriv v5cUTurnAlpha s)) ^ 2 =
        deriv (v5cUTurnRho h δ₂) s ^ 2 + (v5cUTurnRho h δ₂ s * deriv v5cUTurnAlpha s) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (v5cUTurnAlpha s)
      calc _ = deriv (v5cUTurnRho h δ₂) s ^ 2 * (Real.sin (v5cUTurnAlpha s) ^ 2 + Real.cos (v5cUTurnAlpha s) ^ 2) +
              (v5cUTurnRho h δ₂ s * deriv v5cUTurnAlpha s) ^ 2 *
                (Real.sin (v5cUTurnAlpha s) ^ 2 + Real.cos (v5cUTurnAlpha s) ^ 2) := by ring
        _ = _ := by rw [hsc]; ring
    rw [hpyth]
    by_cases h316 : s < 3 / 16
    · have hp := deriv_v5cUTurnRho_pos (δ₂ := δ₂) hh0 h316; nlinarith
    · by_cases h1332 : s < 13 / 32
      · have hn := deriv_v5cUTurnAlpha_neg (by linarith) h1332
        have hsq : 0 < (v5cUTurnRho h δ₂ s * deriv v5cUTurnAlpha s) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hρ_pos.ne' hn.ne)
        nlinarith [sq_nonneg (deriv (v5cUTurnRho h δ₂) s)]
      · have hn := deriv_v5cUTurnRho_neg (s := s) hh0 hδ0 (by linarith) (by linarith)
        nlinarith [sq_nonneg (v5cUTurnRho h δ₂ s * deriv v5cUTurnAlpha s)]
  · push Not at h19
    have hdEnd : HasDerivAt (fun x : ℝ => (1 - δ₂ * x) * (65 / 64) - 1) ((0 - δ₂ * 1) * (65 / 64)) s :=
      (((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul δ₂)).mul_const (65 / 64 : ℝ)).sub_const 1
    by_cases h34 : 3 / 4 < s
    · have hevX : v5cUTurnX0 h δ₂ =ᶠ[𝓝 s] fun x => (1 - δ₂ * x) * (65 / 64) - 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds h34) fun x (hx : 3 / 4 < x) => by
          unfold v5cUTurnX0 v5cUTurnBX
          rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 5 / 32)).mpr (by linarith))]
          ring
      rw [hevX.deriv_eq, hdEnd.deriv]
      nlinarith [sq_nonneg (deriv (v5cUTurnY0 h δ₂) s)]
    · have hevX : v5cUTurnX0 h δ₂ =ᶠ[𝓝 s] fun x =>
          (1 - v5cUTurnBX x) * (v5cUTurnRho h δ₂ x * Real.cos (Real.pi / 4 - 1 / 4)) +
            v5cUTurnBX x * ((1 - δ₂ * x) * (65 / 64) - 1) :=
        Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 13 / 32 < s)) fun x (hx : 13 / 32 < x) => by
          unfold v5cUTurnX0; rw [v5cUTurnAlpha_eq_lo hx.le]
      have hdρ := ((contDiff_v5cUTurnRho h δ₂).differentiable (by simp) s).hasDerivAt
      have hdBX : HasDerivAt v5cUTurnBX (deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (1 / (5 / 32))) s :=
        v5c_hasDerivAt_smoothTransition_affine (19 / 32) (5 / 32) s
      have hhd := (((hasDerivAt_const s (1 : ℝ)).fun_sub hdBX).fun_mul
        (hdρ.mul_const (Real.cos (Real.pi / 4 - 1 / 4)))).fun_add (hdBX.fun_mul hdEnd)
      rw [hevX.deriv_eq, hhd.deriv]
      have hBX0 := Real.smoothTransition.nonneg ((s - 19 / 32) / (5 / 32))
      have hBX1 := Real.smoothTransition.le_one ((s - 19 / 32) / (5 / 32))
      have hdBX_nn := v5c_deriv_smoothTransition_nonneg ((s - 19 / 32) / (5 / 32))
      have hdρ_np := deriv_v5cUTurnRho_nonpos_of_ge (s := s) hh0 hδ0 (by linarith)
      obtain ⟨hcos_lo, _, _⟩ := v5c_trig_alphaLo_bounds
      have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2_ge : (1 : ℝ) < Real.sqrt 2 := by
        have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
      have hcos_pos : 0 < Real.cos (Real.pi / 4 - 1 / 4) := lt_trans (by positivity) hcos_lo
      have hgap : (1 - δ₂ * s) * (65 / 64) - 1 < v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) := by
        have h1 : (SwarmV5Geom.cliffR0 - δ₂ / 2) * ((37 / 32 : ℝ) / Real.sqrt 2) <
            v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ_bd.1 (by positivity))
            (mul_lt_mul_of_pos_left hcos_lo hρ_pos)
        have h2 : (SwarmV5Geom.cliffR0 - δ₂ / 2) * ((37 / 32 : ℝ) / Real.sqrt 2) =
            37 / 2048 - (37 / 64) * (δ₂ / Real.sqrt 2) := by
          rw [v5c_cliffR0_eq]; field_simp [hsq2_pos.ne']; ring
        have h3 : δ₂ / Real.sqrt 2 < δ₂ := (div_lt_iff₀ hsq2_pos).mpr (by nlinarith)
        nlinarith
      have h325 : (1 : ℝ) / (5 / 32 : ℝ) = 32 / 5 := by norm_num
      rw [h325]
      have hX'_neg :
          (0 - deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (32 / 5)) *
              (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4)) +
            (1 - v5cUTurnBX s) * (deriv (v5cUTurnRho h δ₂) s * Real.cos (Real.pi / 4 - 1 / 4)) +
          (deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (32 / 5) * ((1 - δ₂ * s) * (65 / 64) - 1) +
            v5cUTurnBX s * ((0 - δ₂ * 1) * (65 / 64))) < 0 := by
        have hrew :
            (0 - deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (32 / 5)) *
                (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4)) +
              (1 - v5cUTurnBX s) * (deriv (v5cUTurnRho h δ₂) s * Real.cos (Real.pi / 4 - 1 / 4)) +
            (deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (32 / 5) * ((1 - δ₂ * s) * (65 / 64) - 1) +
              v5cUTurnBX s * ((0 - δ₂ * 1) * (65 / 64))) =
            (1 - v5cUTurnBX s) * (deriv (v5cUTurnRho h δ₂) s * Real.cos (Real.pi / 4 - 1 / 4)) -
            deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (32 / 5) *
              (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) - ((1 - δ₂ * s) * (65 / 64) - 1)) -
            v5cUTurnBX s * ((65 / 64) * δ₂) := by ring
        rw [hrew]
        by_cases hs19 : s = 19 / 32
        · subst hs19
          have hBXz : v5cUTurnBX (19 / 32) = 0 := by
            unfold v5cUTurnBX; exact Real.smoothTransition.zero_of_nonpos (by norm_num)
          have hdρ_n := deriv_v5cUTurnRho_neg hh0 hδ0 (by norm_num : (3 / 8 : ℝ) < 19 / 32) (by norm_num)
          rw [hBXz]; nlinarith
        · by_cases hs34 : s = 3 / 4
          · subst hs34
            have hBXo : v5cUTurnBX (3 / 4) = 1 := by
              unfold v5cUTurnBX; exact Real.smoothTransition.one_of_one_le (by norm_num)
            rw [hBXo]; nlinarith
          · have hdBX_p := v5c_deriv_smoothTransition_pos (t := (s - 19 / 32) / (5 / 32))
              (by linarith [lt_of_le_of_ne h19 (Ne.symm hs19)])
              (by linarith [lt_of_le_of_ne (not_lt.mp h34) hs34])
            have hBX_gt0 : 0 ≤ v5cUTurnBX s := hBX0
            have h1sub : 0 ≤ 1 - v5cUTurnBX s := sub_nonneg.mpr hBX1
            have ht1 : (1 - v5cUTurnBX s) * (deriv (v5cUTurnRho h δ₂) s * Real.cos (Real.pi / 4 - 1 / 4)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos h1sub (mul_nonpos_of_nonpos_of_nonneg hdρ_np hcos_pos.le)
            have ht2 : 0 < deriv Real.smoothTransition ((s - 19 / 32) / (5 / 32)) * (32 / 5) *
                (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) - ((1 - δ₂ * s) * (65 / 64) - 1)) :=
              mul_pos (mul_pos hdBX_p (by norm_num)) (sub_pos.mpr hgap)
            have ht3 : 0 ≤ v5cUTurnBX s * ((65 / 64) * δ₂) := mul_nonneg hBX_gt0 (by positivity)
            linarith only [ht1, ht2, ht3]
      nlinarith [sq_nonneg (deriv (v5cUTurnY0 h δ₂) s)]

private lemma v5cUTurnGamma_norm_bounds {h δ₂ s : ℝ}
    (hh0 : 0 < h) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (SwarmV5Geom.cliffR0 / 2) ^ 2 < v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 ∧
    v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 < (SwarmV5Geom.cliffR0 + 3 * h / 2) ^ 2 ∧
    (19 / 32 ≤ s → v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 < SwarmV5Geom.cliffR0 ^ 2) := by
  have hρ_bd := v5cUTurnRho_bounds hh0 hδ0 hs0
  have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  have hρ_lo : SwarmV5Geom.cliffR0 / 2 < v5cUTurnRho h δ₂ s := by
    rw [v5c_cliffR0_eq] at hρ_bd ⊢; linarith
  have hρ_pos : 0 < v5cUTurnRho h δ₂ s := lt_trans (half_pos SwarmV5Geom.cliffR0_pos) hρ_lo
  obtain ⟨hcos_lo, hsin_lo, hsin_hi⟩ := v5c_trig_alphaLo_bounds
  by_cases h19 : s ≤ 19 / 32
  · have hBX : v5cUTurnBX s = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have hBY : v5cUTurnBY s = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have hsq_eq : v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 = v5cUTurnRho h δ₂ s ^ 2 := by
      unfold v5cUTurnX0 v5cUTurnY0; rw [hBX, hBY]
      calc ((1 - 0) * (v5cUTurnRho h δ₂ s * Real.cos (v5cUTurnAlpha s)) + 0 * _) ^ 2 +
            ((1 - 0) * (v5cUTurnRho h δ₂ s * Real.sin (v5cUTurnAlpha s)) + 0 * _) ^ 2
          = v5cUTurnRho h δ₂ s ^ 2 * (Real.sin (v5cUTurnAlpha s) ^ 2 + Real.cos (v5cUTurnAlpha s) ^ 2) := by ring
        _ = v5cUTurnRho h δ₂ s ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
    rw [hsq_eq]
    refine ⟨by nlinarith only [hρ_lo, SwarmV5Geom.cliffR0_pos],
      by nlinarith only [hρ_bd.2, hρ_pos, hh0, SwarmV5Geom.cliffR0_pos], fun hs19 => ?_⟩
    have hmid := v5cUTurnRho_le_mid (h := h) (s := s) hδ0 (by linarith)
    nlinarith only [hmid, hρ_pos, hδ0, SwarmV5Geom.cliffR0_pos]
  · push Not at h19
    have hα_eq : v5cUTurnAlpha s = Real.pi / 4 - 1 / 4 := v5cUTurnAlpha_eq_lo (by linarith)
    have hmid := v5cUTurnRho_le_mid (h := h) (s := s) hδ0 (by linarith)
    have hBX0 := Real.smoothTransition.nonneg ((s - 19 / 32) / (5 / 32))
    have hBX1 := Real.smoothTransition.le_one ((s - 19 / 32) / (5 / 32))
    have hBY0 := Real.smoothTransition.nonneg ((s - 3 / 4) / (1 / 8))
    have hBY1 := Real.smoothTransition.le_one ((s - 3 / 4) / (1 / 8))
    have hXend_lo : (1 / 64 : ℝ) - 2 * δ₂ ≤ (1 - δ₂ * s) * (65 / 64) - 1 := by nlinarith only [hδ0, hs0, hs1]
    have hXend_hi : (1 - δ₂ * s) * (65 / 64) - 1 < 1 / 64 := by nlinarith only [hδ0, h19]
    have hρs_pos : 0 < Real.sin (Real.pi / 4 - 1 / 4) := lt_trans (by positivity) hsin_lo
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv_lt : δ₂ / Real.sqrt 2 < δ₂ := (div_lt_iff₀ hsq2_pos).mpr (by nlinarith only [hδ0, hsq2_lo])
    have hρc_gt : (1 / 64 : ℝ) < v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) := by
      have h1 : (SwarmV5Geom.cliffR0 - δ₂ / 2) * ((37 / 32 : ℝ) / Real.sqrt 2) <
          v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ_bd.1 (by positivity))
          (mul_lt_mul_of_pos_left hcos_lo hρ_pos)
      have h2 : (SwarmV5Geom.cliffR0 - δ₂ / 2) * ((37 / 32 : ℝ) / Real.sqrt 2) =
          37 / 2048 - (37 / 64) * (δ₂ / Real.sqrt 2) := by
        rw [v5c_cliffR0_eq, sub_mul, div_mul_div_comm, mul_comm (Real.sqrt 2),
          mul_div_mul_right _ _ hsq2_pos.ne']; ring
      linarith only [h1, h2, hdiv_lt, hδ1]
    have hρs_lt : v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4) < 1 / 64 := by
      have h1 : v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4) <
          SwarmV5Geom.cliffR0 * ((13 / 16 : ℝ) / Real.sqrt 2) :=
        mul_lt_mul' (by linarith only [hmid, hδ0]) hsin_hi hρs_pos.le SwarmV5Geom.cliffR0_pos
      have h2 : SwarmV5Geom.cliffR0 * ((13 / 16 : ℝ) / Real.sqrt 2) = 13 / 1024 := by
        rw [v5c_cliffR0_eq, div_mul_div_comm, mul_comm (Real.sqrt 2),
          mul_div_mul_right _ _ hsq2_pos.ne']; norm_num
      linarith only [h1, h2]
    have hX_lo : (1 / 64 : ℝ) - 2 * δ₂ ≤ v5cUTurnX0 h δ₂ s := by
      unfold v5cUTurnX0 v5cUTurnBX; rw [hα_eq]
      have h1 := mul_le_mul_of_nonneg_left (show (1 / 64 : ℝ) - 2 * δ₂ ≤
          v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) by linarith only [hρc_gt, hδ0]) (sub_nonneg.mpr hBX1)
      have h2 := mul_le_mul_of_nonneg_left hXend_lo hBX0
      linarith only [h1, h2]
    have hY_lo : (1 / 128 : ℝ) < v5cUTurnY0 h δ₂ s := by
      have hρs_lo : (1 / 128 : ℝ) < v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4) := by
        have h1 : (SwarmV5Geom.cliffR0 - δ₂ / 2) * ((11 / 16 : ℝ) / Real.sqrt 2) <
            v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ_bd.1 (by positivity))
            (mul_lt_mul_of_pos_left hsin_lo hρ_pos)
        have h2 : (SwarmV5Geom.cliffR0 - δ₂ / 2) * ((11 / 16 : ℝ) / Real.sqrt 2) =
            11 / 1024 - (11 / 32) * (δ₂ / Real.sqrt 2) := by
          rw [v5c_cliffR0_eq, sub_mul, div_mul_div_comm, mul_comm (Real.sqrt 2),
            mul_div_mul_right _ _ hsq2_pos.ne']; ring
        linarith only [h1, h2, hdiv_lt, hδ1]
      unfold v5cUTurnY0 v5cUTurnBY; rw [hα_eq]
      have h1 : (1 - Real.smoothTransition ((s - 3 / 4) / (1 / 8))) * (1 / 128) ≤
          (1 - Real.smoothTransition ((s - 3 / 4) / (1 / 8))) * (v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4)) :=
        mul_le_mul_of_nonneg_left hρs_lo.le (by linarith only [hBY1])
      by_cases hbz : Real.smoothTransition ((s - 3 / 4) / (1 / 8)) = 0
      · rw [hbz]; linarith only [hρs_lo]
      · have hb_pos : 0 < Real.smoothTransition ((s - 3 / 4) / (1 / 8)) := lt_of_le_of_ne hBY0 (Ne.symm hbz)
        linarith only [h1, hb_pos]
    have hlt_R0 : v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 < SwarmV5Geom.cliffR0 ^ 2 := by
      by_cases h34 : s ≤ 3 / 4
      · have hBY : v5cUTurnBY s = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h34]) (by norm_num))
        have hX_le : v5cUTurnX0 h δ₂ s ≤ v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) := by
          unfold v5cUTurnX0 v5cUTurnBX; rw [hα_eq]
          have h1 := mul_le_mul_of_nonneg_left (show (1 - δ₂ * s) * (65 / 64) - 1 ≤
              v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4) by linarith only [hXend_hi, hρc_gt]) hBX0
          linarith only [h1]
        have hY_eq : v5cUTurnY0 h δ₂ s = v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4) := by
          unfold v5cUTurnY0; rw [hBY, hα_eq]; ring
        have hsum : (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4)) ^ 2 +
            (v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4)) ^ 2 = v5cUTurnRho h δ₂ s ^ 2 := by
          have := Real.sin_sq_add_cos_sq (Real.pi / 4 - 1 / 4)
          calc _ = v5cUTurnRho h δ₂ s ^ 2 * (Real.sin _ ^ 2 + Real.cos _ ^ 2) := by ring
            _ = _ := by rw [this]; ring
        have hX_sq : v5cUTurnX0 h δ₂ s ^ 2 ≤ (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - 1 / 4)) ^ 2 := by
          nlinarith only [hX_lo, hX_le, hδ1]
        have hρ_sq : v5cUTurnRho h δ₂ s ^ 2 < SwarmV5Geom.cliffR0 ^ 2 := by
          nlinarith only [hmid, hρ_pos, hδ0, SwarmV5Geom.cliffR0_pos]
        rw [hY_eq]; linarith only [hX_sq, hsum, hρ_sq]
      · push Not at h34
        have hBX : v5cUTurnBX s = 1 :=
          Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 5 / 32)).mpr (by linarith only [h34]))
        have hX_eq : v5cUTurnX0 h δ₂ s = (1 - δ₂ * s) * (65 / 64) - 1 := by
          unfold v5cUTurnX0; rw [hBX]; ring
        have hY_le : v5cUTurnY0 h δ₂ s ≤ 1 / 64 := by
          unfold v5cUTurnY0 v5cUTurnBY; rw [hα_eq]
          have h1 : (1 - Real.smoothTransition ((s - 3 / 4) / (1 / 8))) *
              (v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - 1 / 4)) ≤
              (1 - Real.smoothTransition ((s - 3 / 4) / (1 / 8))) * (1 / 64) :=
            mul_le_mul_of_nonneg_left hρs_lt.le (by linarith only [hBY1])
          linarith only [h1]
        have hR0sq : SwarmV5Geom.cliffR0 ^ 2 = 2 / 64 ^ 2 := SwarmV5Geom.cliffR0_sq
        have hX_sq : v5cUTurnX0 h δ₂ s ^ 2 < (1 / 64 : ℝ) ^ 2 := by
          rw [hX_eq]; nlinarith only [hXend_lo, hXend_hi, hδ1]
        have hY_sq : v5cUTurnY0 h δ₂ s ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
          nlinarith only [hY_lo, hY_le]
        rw [hR0sq]; linarith only [hX_sq, hY_sq]
    have hgt_half : (SwarmV5Geom.cliffR0 / 2) ^ 2 < v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 := by
      have hR0sq : SwarmV5Geom.cliffR0 ^ 2 = 2 / 64 ^ 2 := SwarmV5Geom.cliffR0_sq
      have hX_sq : (1 / 64 - 2 * δ₂) ^ 2 ≤ v5cUTurnX0 h δ₂ s ^ 2 := by nlinarith only [hX_lo, hδ1]
      have hY_sq : (1 / 128 : ℝ) ^ 2 < v5cUTurnY0 h δ₂ s ^ 2 := by nlinarith only [hY_lo]
      have hnum : (SwarmV5Geom.cliffR0 / 2) ^ 2 < (1 / 64 - 2 * δ₂) ^ 2 + (1 / 128 : ℝ) ^ 2 := by
        have : (SwarmV5Geom.cliffR0 / 2) ^ 2 = SwarmV5Geom.cliffR0 ^ 2 / 4 := by ring
        rw [this, hR0sq]; nlinarith only [hδ0, hδ1]
      linarith only [hX_sq, hY_sq, hnum]
    exact ⟨hgt_half, lt_trans hlt_R0 (by nlinarith only [hh0, SwarmV5Geom.cliffR0_pos]), fun _ => hlt_R0⟩

/-- Core curve `γ(s)` geometry on `[0, 1]`. -/
lemma v5cUTurnGamma_geom {h δ₂ s : ℝ}
    (hh0 : 0 < h) (_hh1 : h ≤ 1 / 64) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < v5cUTurnY0 h δ₂ s ∧
    (SwarmV5Geom.cliffR0 / 2) ^ 2 < v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 ∧
    v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 < (SwarmV5Geom.cliffR0 + 3 * h / 2) ^ 2 ∧
    (0 < s → s ≤ 3 / 8 → SwarmV5Geom.cliffR0 ^ 2 < v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2) ∧
    (3 / 16 ≤ s → s ≤ 3 / 8 → (SwarmV5Geom.cliffR0 + h) ^ 2 = v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2) ∧
    (1 / 32 ≤ s → ∀ β : ℝ, |β| ≤ 1 / 8 →
      (v5cUTurnX0 h δ₂ s, v5cUTurnY0 h δ₂ s) ≠
        (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))) := by
  have hρ_bd := v5cUTurnRho_bounds hh0 hδ0 hs0
  have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  have hρ_pos : 0 < v5cUTurnRho h δ₂ s := by
    rw [v5c_cliffR0_eq] at hρ_bd; linarith only [hρ_bd.1, hsq2_lo, hδ1]
  have hα_bd := v5cUTurnAlpha_bounds s
  have hpi := Real.two_le_pi
  have hpi4 := Real.pi_le_four
  have hsin_α_pos : 0 < Real.sin (v5cUTurnAlpha s) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hα_bd.1, hpi]) (by linarith only [hα_bd.2, hpi])
  have hY_pos : 0 < v5cUTurnY0 h δ₂ s := by
    unfold v5cUTurnY0 v5cUTurnBY
    have hb0 := Real.smoothTransition.nonneg ((s - 3 / 4) / (1 / 8))
    have hb1 := Real.smoothTransition.le_one ((s - 3 / 4) / (1 / 8))
    have hprod_pos : 0 < v5cUTurnRho h δ₂ s * Real.sin (v5cUTurnAlpha s) := mul_pos hρ_pos hsin_α_pos
    by_cases hbz : Real.smoothTransition ((s - 3 / 4) / (1 / 8)) = 0
    · rw [hbz]; linarith only [hprod_pos]
    · have hb_pos : 0 < Real.smoothTransition ((s - 3 / 4) / (1 / 8)) := lt_of_le_of_ne hb0 (Ne.symm hbz)
      have hterm1 : 0 ≤ (1 - Real.smoothTransition ((s - 3 / 4) / (1 / 8))) *
          (v5cUTurnRho h δ₂ s * Real.sin (v5cUTurnAlpha s)) := mul_nonneg (by linarith only [hb1]) hprod_pos.le
      linarith only [hterm1, hb_pos]
  have hnorm_bounds := v5cUTurnGamma_norm_bounds hh0 hδ0 hδ1 hs0 hs1
  have hpol_sq : ∀ hs19 : s ≤ 19 / 32,
      v5cUTurnX0 h δ₂ s ^ 2 + v5cUTurnY0 h δ₂ s ^ 2 = v5cUTurnRho h δ₂ s ^ 2 := fun hs19 => by
    have hBX : v5cUTurnBX s = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have hBY : v5cUTurnBY s = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    unfold v5cUTurnX0 v5cUTurnY0; rw [hBX, hBY]
    calc ((1 - 0) * (v5cUTurnRho h δ₂ s * Real.cos (v5cUTurnAlpha s)) + 0 * _) ^ 2 +
          ((1 - 0) * (v5cUTurnRho h δ₂ s * Real.sin (v5cUTurnAlpha s)) + 0 * _) ^ 2
        = v5cUTurnRho h δ₂ s ^ 2 * (Real.sin (v5cUTurnAlpha s) ^ 2 + Real.cos (v5cUTurnAlpha s) ^ 2) := by ring
      _ = v5cUTurnRho h δ₂ s ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
  refine ⟨hY_pos, hnorm_bounds.1, hnorm_bounds.2.1, ?_, ?_, ?_⟩
  · intro hp h38
    rw [hpol_sq (by linarith only [h38])]
    have hgt := v5cUTurnRho_gt_cliffR0 (δ₂ := δ₂) hh0 hp h38
    nlinarith only [hgt, SwarmV5Geom.cliffR0_pos]
  · intro h316 h38
    rw [hpol_sq (by linarith only [h38]), v5cUTurnRho_eq_hi h316 h38]
  · intro hs32 β hβ hEq
    have hXeq : v5cUTurnX0 h δ₂ s = SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β) := congrArg Prod.fst hEq
    have hYeq : v5cUTurnY0 h δ₂ s = SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β) := congrArg Prod.snd hEq
    have hsq_bdy : (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β)) ^ 2 +
        (SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β)) ^ 2 = SwarmV5Geom.cliffR0 ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / 4 - β)
      calc _ = SwarmV5Geom.cliffR0 ^ 2 * (Real.sin _ ^ 2 + Real.cos _ ^ 2) := by ring
        _ = _ := by rw [this]; ring
    by_cases h38 : s ≤ 3 / 8
    · have hgt := v5cUTurnRho_gt_cliffR0 (δ₂ := δ₂) hh0 (by linarith only [hs32]) h38
      have hsq := hpol_sq (by linarith only [h38])
      rw [hXeq, hYeq, hsq_bdy] at hsq
      nlinarith only [hgt, hsq, SwarmV5Geom.cliffR0_pos]
    · push Not at h38
      by_cases h19 : s < 19 / 32
      · have hsq := hpol_sq h19.le
        rw [hXeq, hYeq, hsq_bdy] at hsq
        have hρeq : v5cUTurnRho h δ₂ s = SwarmV5Geom.cliffR0 := by
          nlinarith only [hsq, hρ_pos, SwarmV5Geom.cliffR0_pos]
        have hBY : v5cUTurnBY s = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h19]) (by norm_num))
        unfold v5cUTurnY0 at hYeq
        rw [hBY, hρeq] at hYeq
        have hsin_eq : Real.sin (v5cUTurnAlpha s) = Real.sin (Real.pi / 4 - β) :=
          mul_left_cancel₀ SwarmV5Geom.cliffR0_pos.ne' (by linarith only [hYeq])
        have hα_lt := v5cUTurnAlpha_lt_bdy h38.le
        have hlt : v5cUTurnAlpha s < Real.pi / 4 - β := by linarith only [hα_lt, (abs_le.mp hβ).2]
        have hsm : Real.sin (v5cUTurnAlpha s) < Real.sin (Real.pi / 4 - β) :=
          Real.strictMonoOn_sin ⟨by linarith only [hα_bd.1, hpi], by linarith only [hα_bd.2, hpi]⟩
            ⟨by linarith only [(abs_le.mp hβ).2, hpi], by linarith only [(abs_le.mp hβ).1, hpi]⟩ hlt
        linarith only [hsin_eq, hsm]
      · push Not at h19
        have hlt := hnorm_bounds.2.2 h19
        rw [hXeq, hYeq, hsq_bdy] at hlt
        exact lt_irrefl _ hlt

end UTurnCurve

#print axioms v5cUTurnGamma_speed_pos
#print axioms v5cUTurnGamma_geom

end SwarmV5Close

end Poincare4DModern.Core
