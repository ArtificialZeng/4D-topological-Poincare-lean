import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2A_ChildAH2DAndCCurve4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01A: Scalar Profiles, Shrunk Collar Fiber & 2D Geometry
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01A_ScalarAndFiberProfiles4D`)

Pure 1D/2D `C^∞` Euclidean building blocks for the Normal-Shrink-First-Inside-Collar 4D L-taper map:

1. **Section 1 — Smooth Scalar Entry/Shrink/Blend Profiles (`childATap_ramp`, `childATap_tProf`,
   `childATap_sigma`, `childATap_beta`)**:
   - `childATap_tProf ε_s ε_t0 r y`: equals `childA_t0 ε_s ε_t0 y` at `r = 1`, becomes
     `y`-independent on `r ≤ 63/64 = 252/256`, stays strictly decreasing in `r` on `(234/256, 1]`,
     flattens to `ε_s + 4 * ε_t0` on `r ≤ 234/256`, and satisfies `(15/16) * ε_s < tProf < (25/16) * ε_s`
     everywhere on `r < 1` (and `> ε_s + 2 * ε_t0` on `r ≤ 248/256`).
   - `childATap_sigma σ_tiny r`: transitions from `1` on `[248/256, ∞)` to `σ_tiny` on `(-∞, 244/256]`,
     entirely inside the zone `(234/256, 252/256)` where `childATap_tProf` is `y`-independent and
     strictly decreasing!
   - `childATap_beta r`: transitions from `0` on `[236/256, ∞)` (`59/64`) to `1` on `(-∞, 233/256]`.
2. **Section 2 — Shrunk Normal Fiber (`childATap_wInOff`, `childATap_wShrink`, `childATap_fiberMap`)**:
   - `childATap_wShrink τ s ε_t1 sgn σ_tiny r y = (8 τ, 8 s) + σ(r) • wInOff(y)` shrinks the normal
     fiber to `σ_tiny`-size INSIDE collar coordinates before blending to the linear model `P_tiny`.
   - Exact `childA_A_par` identity matching `childA_cCurvePath` + `σ_tiny • childATap_fiberMap`.
3. **Section 3 — 2D Orthogonal Decomposition & Unit-Circle Geodesic Angle (`childATap_perp2D`,
   `childATap_unit_rot_angle`)**:
   - Exact bound `|α| ≤ 2 * ‖θ₂ - θ₁‖` with `rotAngle2D α θ₁ = θ₂` for unit vectors `θ₁, θ₂ : Euc 2`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Smooth Scalar Profiles (`childATap_ramp`, `childATap_tProf`, `childATap_sigma`, `childATap_beta`) -/

section ChildATapScalarProfiles

private lemma childATap_hasDerivAt_const_sub_id (c s : ℝ) :
    HasDerivAt (fun t : ℝ => c - t) (-1) s := by
  convert (hasDerivAt_const s c).sub (hasDerivAt_id s) using 1
  · funext t; rfl
  · norm_num

private lemma childATap_hasDerivAt_smoothTrans_revAffine (a b r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.smoothTransition (a * (b - t)))
      (deriv Real.smoothTransition (a * (b - r)) * (-a)) r := by
  have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (a * (b - r))).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => a * (b - t)) (-a) r := by
    simpa using (childATap_hasDerivAt_const_sub_id b r).const_mul a
  simpa [Function.comp_def] using h1.comp r h2

/-- Smooth unit capping ramp on `ℝ`: `0` at `0`, strictly increasing on `[0, 1)`, constant `1` on `[1, ∞)`. -/
def childATap_ramp (s : ℝ) : ℝ := s + Real.smoothTransition s * (1 - s)

lemma contDiff_childATap_ramp : ContDiff ℝ ∞ childATap_ramp :=
  contDiff_id.add (Real.smoothTransition.contDiff.mul (contDiff_const.sub contDiff_id))

lemma childATap_ramp_zero : childATap_ramp 0 = 0 := by
  unfold childATap_ramp; rw [Real.smoothTransition.zero_of_nonpos le_rfl]; ring

lemma childATap_ramp_eq_one {s : ℝ} (hs : 1 ≤ s) : childATap_ramp s = 1 := by
  unfold childATap_ramp; rw [Real.smoothTransition.one_of_one_le hs]; ring

lemma childATap_ramp_bounds {s : ℝ} (hs : 0 ≤ s) : 0 ≤ childATap_ramp s ∧ childATap_ramp s ≤ 1 := by
  unfold childATap_ramp
  have h0 := Real.smoothTransition.nonneg s; have h1 := Real.smoothTransition.le_one s
  by_cases hs1 : s ≤ 1
  · constructor <;> nlinarith
  · rw [Real.smoothTransition.one_of_one_le (le_of_not_ge hs1)]; constructor <;> linarith

lemma childATap_ramp_pos {s : ℝ} (hs : 0 < s) : 0 < childATap_ramp s := by
  unfold childATap_ramp; have h0 := Real.smoothTransition.nonneg s
  by_cases hs1 : s ≤ 1
  · nlinarith
  · rw [Real.smoothTransition.one_of_one_le (le_of_not_ge hs1)]; linarith

private lemma childATap_hasDerivAt_ramp (s : ℝ) :
    HasDerivAt childATap_ramp
      (1 + (deriv Real.smoothTransition s * (1 - s) + Real.smoothTransition s * (-1))) s := by
  have hd_st := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) s).hasDerivAt
  exact (hasDerivAt_id s).add (hd_st.mul (childATap_hasDerivAt_const_sub_id 1 s))

lemma deriv_childATap_ramp_nonneg {s : ℝ} (_hs : 0 ≤ s) : 0 ≤ deriv childATap_ramp s := by
  by_cases hs1 : 1 < s
  · have hev : childATap_ramp =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs1] with t ht; exact childATap_ramp_eq_one ht.le
    rw [hev.deriv_eq, deriv_const]
  · rw [(childATap_hasDerivAt_ramp s).deriv]
    have h1 := Real.smoothTransition.le_one s
    have hd0 : 0 ≤ deriv Real.smoothTransition s := Real.smoothTransition.monotone.deriv_nonneg
    nlinarith

lemma deriv_childATap_ramp_pos {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < deriv childATap_ramp s := by
  rw [(childATap_hasDerivAt_ramp s).deriv]
  have hlt1 : Real.smoothTransition s < 1 := Real.smoothTransition.lt_one_of_lt_one hs1
  have hd0 : 0 ≤ deriv Real.smoothTransition s := Real.smoothTransition.monotone.deriv_nonneg
  nlinarith

/-- Outward collar radial profile `childATap_tProf ε_s ε_t0 r y`:
- at `r = 1`: equals `childA_t0 ε_s ε_t0 y`,
- on `r ≤ 63/64` (`252/256`): independent of `y`,
- on `(234/256, 1]`: strictly decreasing in `r` (`∂t/∂r < 0`),
- on `r ≤ 234/256`: constant `ε_s + 4 * ε_t0`,
- on `r ≤ 248/256`: strictly above `ε_s + 2 * ε_t0`. -/
def childATap_tProf (ε_s ε_t0 r : ℝ) (y : Euc 2) : ℝ :=
  (1 - Real.smoothTransition (64 * (1 - r))) * childA_t0 ε_s ε_t0 y +
    Real.smoothTransition (64 * (1 - r)) * (ε_s + 2 * ε_t0) +
    2 * ε_t0 * childATap_ramp ((256 / 22 : ℝ) * (1 - r))

lemma contDiff_childATap_tProf (ε_s ε_t0 : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childATap_tProf ε_s ε_t0 q.1 q.2) := by
  have hτ : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => Real.smoothTransition (64 * (1 - q.1))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  have ht0 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childA_t0 ε_s ε_t0 q.2) :=
    (contDiff_childA_t0 ε_s ε_t0).comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childATap_ramp ((256 / 22 : ℝ) * (1 - q.1))) :=
    contDiff_childATap_ramp.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  exact (((contDiff_const.sub hτ).mul ht0).add (hτ.mul contDiff_const)).add (contDiff_const.mul hr)

lemma childATap_tProf_at_one (ε_s ε_t0 : ℝ) (y : Euc 2) :
    childATap_tProf ε_s ε_t0 1 y = childA_t0 ε_s ε_t0 y := by
  unfold childATap_tProf
  rw [sub_self, mul_zero, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl, childATap_ramp_zero]; ring

lemma childATap_tProf_indep_y {ε_s ε_t0 r : ℝ} (hr : r ≤ 63 / 64) (y : Euc 2) :
    childATap_tProf ε_s ε_t0 r y =
      (ε_s + 2 * ε_t0) + 2 * ε_t0 * childATap_ramp ((256 / 22 : ℝ) * (1 - r)) := by
  unfold childATap_tProf; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma childATap_tProf_const {ε_s ε_t0 r : ℝ} (hr : r ≤ 234 / 256) (y : Euc 2) :
    childATap_tProf ε_s ε_t0 r y = ε_s + 4 * ε_t0 := by
  rw [childATap_tProf_indep_y (by linarith) y, childATap_ramp_eq_one (by linarith)]; ring

lemma childATap_tProf_gt_t0 {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0) (hr : r < 1) (y : Euc 2) :
    childA_t0 ε_s ε_t0 y < childATap_tProf ε_s ε_t0 r y := by
  unfold childATap_tProf
  have hτ0 := Real.smoothTransition.nonneg (64 * (1 - r))
  have hrp := childATap_ramp_pos (show 0 < (256 / 22 : ℝ) * (1 - r) by linarith)
  have hdiff : 0 ≤ (ε_s + 2 * ε_t0) - childA_t0 ε_s ε_t0 y := by
    unfold childA_t0; nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * y 1)]
  nlinarith

lemma childATap_tProf_gt_mid {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0) (hr : r ≤ 248 / 256) (y : Euc 2) :
    ε_s + 2 * ε_t0 < childATap_tProf ε_s ε_t0 r y := by
  rw [childATap_tProf_indep_y (by linarith) y]
  have hrp := childATap_ramp_pos (show 0 < (256 / 22 : ℝ) * (1 - r) by linarith); nlinarith

lemma childATap_tProf_bounds {ε_s ε_t0 r : ℝ} (_hεs : 0 < ε_s) (hεt0 : 0 < ε_t0)
    (hεt0_le : ε_t0 ≤ ε_s / 16) (hr : r ≤ 1) (y : Euc 2) :
    (15 / 16 : ℝ) * ε_s ≤ childATap_tProf ε_s ε_t0 r y ∧
      childATap_tProf ε_s ε_t0 r y ≤ ε_s + 4 * ε_t0 := by
  unfold childATap_tProf childA_t0
  have hτ0 := Real.smoothTransition.nonneg (64 * (1 - r))
  have hτ1 := Real.smoothTransition.le_one (64 * (1 - r))
  have hrp := childATap_ramp_bounds (show 0 ≤ (256 / 22 : ℝ) * (1 - r) by linarith)
  have hlo : ε_s - ε_t0 ≤ ε_s + ε_t0 * Real.cos ((1 / 8 : ℝ) * y 1) := by
    nlinarith [Real.neg_one_le_cos ((1 / 8 : ℝ) * y 1)]
  have hhi : ε_s + ε_t0 * Real.cos ((1 / 8 : ℝ) * y 1) ≤ ε_s + ε_t0 := by
    nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * y 1)]
  constructor <;> nlinarith

lemma childATap_tProf_strict_bounds {ε_s ε_t0 r : ℝ} (hεs : 0 < ε_s) (hεt0 : 0 < ε_t0)
    (hεt0_le : ε_t0 ≤ ε_s / 16) (hr : r < 1) (y : Euc 2) :
    (15 / 16 : ℝ) * ε_s < childATap_tProf ε_s ε_t0 r y ∧
      childATap_tProf ε_s ε_t0 r y < (25 / 16 : ℝ) * ε_s := by
  have hb := childATap_tProf_bounds hεs hεt0 hεt0_le hr.le y
  have hgt := childATap_tProf_gt_t0 (ε_s := ε_s) hεt0 hr y
  have ht0_lo : (15 / 16 : ℝ) * ε_s ≤ childA_t0 ε_s ε_t0 y := by
    unfold childA_t0; nlinarith [Real.neg_one_le_cos ((1 / 8 : ℝ) * y 1)]
  constructor <;> linarith

private lemma childATap_hasDerivAt_tProf (ε_s ε_t0 r : ℝ) (y : Euc 2) :
    HasDerivAt (fun s => childATap_tProf ε_s ε_t0 s y)
      ((-(deriv Real.smoothTransition (64 * (1 - r)) * (-64))) * childA_t0 ε_s ε_t0 y +
        (deriv Real.smoothTransition (64 * (1 - r)) * (-64)) * (ε_s + 2 * ε_t0) +
        2 * ε_t0 * (deriv childATap_ramp ((256 / 22 : ℝ) * (1 - r)) * (-(256 / 22 : ℝ)))) r := by
  have hd_τ := childATap_hasDerivAt_smoothTrans_revAffine 64 1 r
  have hd_r : HasDerivAt (fun s => childATap_ramp ((256 / 22 : ℝ) * (1 - s)))
      (deriv childATap_ramp ((256 / 22 : ℝ) * (1 - r)) * (-(256 / 22 : ℝ))) r := by
    have h1 := (contDiff_childATap_ramp.differentiable (by simp) ((256 / 22 : ℝ) * (1 - r))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (256 / 22 : ℝ) * (1 - s)) (-(256 / 22 : ℝ)) r := by
      simpa using (childATap_hasDerivAt_const_sub_id 1 r).const_mul (256 / 22 : ℝ)
    simpa [Function.comp_def] using h1.comp r h2
  unfold childATap_tProf
  have h1 := ((((hasDerivAt_const r (1 : ℝ)).sub hd_τ).mul_const (childA_t0 ε_s ε_t0 y)).add
    (hd_τ.mul_const (ε_s + 2 * ε_t0))).add (hd_r.const_mul (2 * ε_t0))
  convert h1 using 1; ring

lemma deriv_childATap_tProf_r_nonpos {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0) (hr : r ≤ 1) (y : Euc 2) :
    deriv (fun s => childATap_tProf ε_s ε_t0 s y) r ≤ 0 := by
  rw [(childATap_hasDerivAt_tProf ε_s ε_t0 r y).deriv]
  have hdiff : 0 ≤ (ε_s + 2 * ε_t0) - childA_t0 ε_s ε_t0 y := by
    unfold childA_t0; nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * y 1)]
  have hdτ0 : 0 ≤ deriv Real.smoothTransition (64 * (1 - r)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hdr0 := deriv_childATap_ramp_nonneg (show 0 ≤ (256 / 22 : ℝ) * (1 - r) by linarith)
  nlinarith

lemma deriv_childATap_tProf_r_neg {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0)
    (hr0 : 234 / 256 < r) (hr1 : r ≤ 1) (y : Euc 2) :
    deriv (fun s => childATap_tProf ε_s ε_t0 s y) r < 0 := by
  rw [(childATap_hasDerivAt_tProf ε_s ε_t0 r y).deriv]
  have hdiff : 0 ≤ (ε_s + 2 * ε_t0) - childA_t0 ε_s ε_t0 y := by
    unfold childA_t0; nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * y 1)]
  have hdτ0 : 0 ≤ deriv Real.smoothTransition (64 * (1 - r)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hdr_pos := deriv_childATap_ramp_pos
    (show 0 ≤ (256 / 22 : ℝ) * (1 - r) by linarith)
    (show (256 / 22 : ℝ) * (1 - r) < 1 by linarith)
  nlinarith

/-- Smooth normal-fiber shrink profile inside the collar: `= 1` on `[248/256, ∞)`, `= σ_tiny` on `(-∞, 244/256]`. -/
def childATap_sigma (σ_tiny r : ℝ) : ℝ :=
  σ_tiny + (1 - σ_tiny) * Real.smoothTransition (64 * (r - 244 / 256))

lemma contDiff_childATap_sigma (σ_tiny : ℝ) : ContDiff ℝ ∞ (childATap_sigma σ_tiny) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma childATap_sigma_eq_tiny {σ_tiny r : ℝ} (hr : r ≤ 244 / 256) :
    childATap_sigma σ_tiny r = σ_tiny := by
  unfold childATap_sigma; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma childATap_sigma_eq_one {σ_tiny r : ℝ} (hr : 248 / 256 ≤ r) :
    childATap_sigma σ_tiny r = 1 := by
  unfold childATap_sigma; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma childATap_sigma_bounds {σ_tiny : ℝ} (_hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1) (r : ℝ) :
    σ_tiny ≤ childATap_sigma σ_tiny r ∧ childATap_sigma σ_tiny r ≤ 1 := by
  unfold childATap_sigma
  have h0 := Real.smoothTransition.nonneg (64 * (r - 244 / 256))
  have h1 := Real.smoothTransition.le_one (64 * (r - 244 / 256)); constructor <;> nlinarith

/-- Smooth blend weight `β(r)` transitioning from `0` on `[236/256, ∞)` (`59/64`) to `1` on `(-∞, 233/256]`. -/
def childATap_beta (r : ℝ) : ℝ := Real.smoothTransition ((256 / 3 : ℝ) * (236 / 256 - r))
lemma contDiff_childATap_beta : ContDiff ℝ ∞ childATap_beta :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
lemma childATap_beta_eq_one {r : ℝ} (hr : r ≤ 233 / 256) : childATap_beta r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma childATap_beta_eq_zero {r : ℝ} (hr : 236 / 256 ≤ r) : childATap_beta r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma childATap_beta_bounds (r : ℝ) : 0 ≤ childATap_beta r ∧ childATap_beta r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma childATap_beta_pos {r : ℝ} (hr : r < 236 / 256) : 0 < childATap_beta r :=
  Real.smoothTransition.pos_of_pos (by linarith)
lemma childATap_beta_lt_one {r : ℝ} (hr : 233 / 256 < r) : childATap_beta r < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)
lemma deriv_childATap_beta_nonpos (r : ℝ) : deriv childATap_beta r ≤ 0 := by
  have hd := childATap_hasDerivAt_smoothTrans_revAffine (256 / 3 : ℝ) (236 / 256 : ℝ) r
  change deriv (fun t => Real.smoothTransition ((256 / 3 : ℝ) * (236 / 256 - t))) r ≤ 0
  rw [hd.deriv]; nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := (256 / 3 : ℝ) * (236 / 256 - r))]

end ChildATapScalarProfiles

/-! ## Section 2: Shrunk Collar Normal Fiber (`childATap_wInOff`, `childATap_wShrink`, `childATap_fiberMap`) -/

section ChildATapNormalFiber

/-- Centered normal-fiber offset `wInOff(y) = childA_wIn 0 0 ε_t1 sgn y`, vanishing at `y = 0`. -/
def childATap_wInOff (ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) : Euc 2 := childA_wIn 0 0 ε_t1 sgn y
lemma contDiff_childATap_wInOff (ε_t1 : ℝ) (sgn : Bool) : ContDiff ℝ ∞ (childATap_wInOff ε_t1 sgn) :=
  contDiff_childA_wIn 0 0 ε_t1 sgn
lemma childATap_wInOff_zero (ε_t1 : ℝ) (sgn : Bool) : childATap_wInOff ε_t1 sgn 0 = 0 := by
  ext i; fin_cases i
  · change childA_wIn 0 0 ε_t1 sgn 0 0 = 0; rw [childA_wIn_apply0]; simp
  · change childA_wIn 0 0 ε_t1 sgn 0 1 = 0; rw [childA_wIn_apply1]; simp
lemma childATap_wIn_eq_add (τ s ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) :
    childA_wIn τ s ε_t1 sgn y = WithLp.toLp 2 ![8 * τ, 8 * s] + childATap_wInOff ε_t1 sgn y := by
  ext i; fin_cases i
  · change childA_wIn τ s ε_t1 sgn y 0 = 8 * τ + childA_wIn 0 0 ε_t1 sgn y 0
    rw [childA_wIn_apply0, childA_wIn_apply0]; ring
  · change childA_wIn τ s ε_t1 sgn y 1 = 8 * s + childA_wIn 0 0 ε_t1 sgn y 1
    rw [childA_wIn_apply1, childA_wIn_apply1]; ring
lemma childATap_wInOff_norm_lt_13_16 {ε_t1 : ℝ} (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024)
    (sgn : Bool) {y : Euc 2} (hy : ‖y‖ ≤ 1) : ‖childATap_wInOff ε_t1 sgn y‖ < 13 / 16 :=
  childA_wIn_norm_lt_13_16 (by norm_num) (by norm_num) hε1 hε1_le sgn hy
lemma childATap_wInOff_bij_fderiv {ε_t1 : ℝ} (hε1 : 0 < ε_t1) (sgn : Bool) {y : Euc 2} (hy : ‖y‖ < 4) :
    Function.Bijective (fderiv ℝ (childATap_wInOff ε_t1 sgn) y) := childA_wIn_bij_fderiv hε1 sgn hy

/-- Normal-fiber coordinate shrunk inside collar coordinates:
`wShrink(r, y) = (8 τ, 8 s) + childATap_sigma σ_tiny r • wInOff(y)`. -/
def childATap_wShrink (τ s ε_t1 : ℝ) (sgn : Bool) (σ_tiny r : ℝ) (y : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![8 * τ, 8 * s] + childATap_sigma σ_tiny r • childATap_wInOff ε_t1 sgn y
lemma contDiff_childATap_wShrink (τ s ε_t1 : ℝ) (sgn : Bool) (σ_tiny : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childATap_wShrink τ s ε_t1 sgn σ_tiny q.1 q.2) :=
  contDiff_const.add (((contDiff_childATap_sigma σ_tiny).comp contDiff_fst).smul
    ((contDiff_childATap_wInOff ε_t1 sgn).comp contDiff_snd))
lemma childATap_wShrink_at_zero_y (τ s ε_t1 : ℝ) (sgn : Bool) (σ_tiny r : ℝ) :
    childATap_wShrink τ s ε_t1 sgn σ_tiny r 0 = WithLp.toLp 2 ![8 * τ, 8 * s] := by
  unfold childATap_wShrink; rw [childATap_wInOff_zero, smul_zero, add_zero]
lemma childATap_wShrink_eq_wIn {τ s ε_t1 : ℝ} {sgn : Bool} {σ_tiny r : ℝ} (hr : 248 / 256 ≤ r) (y : Euc 2) :
    childATap_wShrink τ s ε_t1 sgn σ_tiny r y = childA_wIn τ s ε_t1 sgn y := by
  unfold childATap_wShrink; rw [childATap_sigma_eq_one hr, one_smul, ← childATap_wIn_eq_add]
lemma childATap_wShrink_eq_tiny {τ s ε_t1 : ℝ} {sgn : Bool} {σ_tiny r : ℝ} (hr : r ≤ 244 / 256) (y : Euc 2) :
    childATap_wShrink τ s ε_t1 sgn σ_tiny r y =
      WithLp.toLp 2 ![8 * τ, 8 * s] + σ_tiny • childATap_wInOff ε_t1 sgn y := by
  unfold childATap_wShrink; rw [childATap_sigma_eq_tiny hr]
lemma childATap_wShrink_eq_convex (τ s ε_t1 : ℝ) (sgn : Bool) (σ_tiny r : ℝ) (y : Euc 2) :
    childATap_wShrink τ s ε_t1 sgn σ_tiny r y =
      (1 - childATap_sigma σ_tiny r) • WithLp.toLp 2 ![8 * τ, 8 * s] +
        childATap_sigma σ_tiny r • childA_wIn τ s ε_t1 sgn y := by
  unfold childATap_wShrink; rw [childATap_wIn_eq_add, smul_add, sub_smul, one_smul]; abel

private lemma childATap_center_norm_lt_13_16 {τ s : ℝ} (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64) :
    ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < 13 / 16 := by
  have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 < (13 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : |8 * τ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have h1 : |8 * s| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have h0sq : |8 * τ| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : |8 * s| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]

private lemma childATap_wShrink_norm_lt_of_bound {τ s ε_t1 σ_tiny B : ℝ}
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1) (r : ℝ) (sgn : Bool) (y : Euc 2)
    (hc : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < B)
    (hw : ‖childA_wIn τ s ε_t1 sgn y‖ < B) :
    ‖childATap_wShrink τ s ε_t1 sgn σ_tiny r y‖ < B := by
  rw [childATap_wShrink_eq_convex]
  have hσ := childATap_sigma_bounds hσ0 hσ1 r
  calc ‖(1 - childATap_sigma σ_tiny r) • WithLp.toLp 2 ![8 * τ, 8 * s] +
          childATap_sigma σ_tiny r • childA_wIn τ s ε_t1 sgn y‖
      ≤ ‖(1 - childATap_sigma σ_tiny r) • WithLp.toLp 2 ![8 * τ, 8 * s]‖ +
          ‖childATap_sigma σ_tiny r • childA_wIn τ s ε_t1 sgn y‖ := norm_add_le _ _
    _ = (1 - childATap_sigma σ_tiny r) * ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ +
          childATap_sigma σ_tiny r * ‖childA_wIn τ s ε_t1 sgn y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    _ < (1 - childATap_sigma σ_tiny r) * B + childATap_sigma σ_tiny r * B := by nlinarith
    _ = B := by ring

lemma childATap_wShrink_norm_lt_13_16 {τ s ε_t1 σ_tiny : ℝ}
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) (sgn : Bool)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1) (r : ℝ) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖childATap_wShrink τ s ε_t1 sgn σ_tiny r y‖ < 13 / 16 :=
  childATap_wShrink_norm_lt_of_bound hσ0 hσ1 r sgn y
    (childATap_center_norm_lt_13_16 hτ hs) (childA_wIn_norm_lt_13_16 hτ hs hε1 hε1_le sgn hy)

lemma childATap_wShrink_norm_lt_15_16 {τ s ε_t1 σ_tiny : ℝ}
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) (sgn : Bool)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1) (r : ℝ) {y : Euc 2} (hy : ‖y‖ < 9 / 8) :
    ‖childATap_wShrink τ s ε_t1 sgn σ_tiny r y‖ < 15 / 16 :=
  childATap_wShrink_norm_lt_of_bound hσ0 hσ1 r sgn y
    ((childATap_center_norm_lt_13_16 hτ hs).trans (by norm_num))
    (childA_wIn_norm_lt_15_16 hτ hs hε1 hε1_le sgn hy)

lemma childATap_wShrink_bij_fderiv_y {τ s ε_t1 σ_tiny : ℝ}
    (hε1 : 0 < ε_t1) (sgn : Bool) (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (r : ℝ) {y : Euc 2} (hy : ‖y‖ < 4) :
    Function.Bijective (fderiv ℝ (fun u => childATap_wShrink τ s ε_t1 sgn σ_tiny r u) y) := by
  have hσ_pos : 0 < childATap_sigma σ_tiny r := lt_of_lt_of_le hσ0 (childATap_sigma_bounds hσ0 hσ1 r).1
  have hd : HasFDerivAt (fun u => childATap_wShrink τ s ε_t1 sgn σ_tiny r u)
      (childATap_sigma σ_tiny r • fderiv ℝ (childATap_wInOff ε_t1 sgn) y) y := by
    unfold childATap_wShrink
    have h1 := ((contDiff_childATap_wInOff ε_t1 sgn).differentiable (by simp) y).hasFDerivAt
    exact (h1.const_smul (childATap_sigma σ_tiny r)).const_add _
  rw [hd.fderiv]
  have hbij := childATap_wInOff_bij_fderiv hε1 sgn hy
  have hinj : Function.Injective (childATap_sigma σ_tiny r • fderiv ℝ (childATap_wInOff ε_t1 sgn) y) :=
    fun v₁ v₂ h => by
      simp only [FunLike.coe_smul, Pi.smul_apply] at h
      exact hbij.1 (smul_right_injective (Euc 2) hσ_pos.ne' h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Pushforward of `childATap_wInOff` to `M_opp` normal-fiber coordinates via the linear part of `childA_A_par`. -/
def childATap_fiberMap (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) (y : Euc 2) : Euc 2 :=
  WithLp.toLp 2
    ![ρ_y * childATap_wInOff ε_t1 sgn y 0,
      (if sgn_y then -ρ_y else ρ_y) * childATap_wInOff ε_t1 sgn y 1]

lemma contDiff_childATap_fiberMap (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    ContDiff ℝ ∞ (childATap_fiberMap sgn_y sgn ρ_y ε_t1) := by
  have hEq : childATap_fiberMap sgn_y sgn ρ_y ε_t1 = fun y : Euc 2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => ρ_y * childATap_wInOff ε_t1 sgn y 0
        | ⟨1, _⟩ => (if sgn_y then -ρ_y else ρ_y) * childATap_wInOff ε_t1 sgn y 1) := by
    funext y; ext i; fin_cases i <;> simp [childATap_fiberMap]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_childATap_wInOff ε_t1 sgn))
  · exact contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_childATap_wInOff ε_t1 sgn))

lemma childATap_fiberMap_zero (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    childATap_fiberMap sgn_y sgn ρ_y ε_t1 0 = 0 := by
  unfold childATap_fiberMap
  rw [childATap_wInOff_zero]
  ext i; fin_cases i <;> simp

lemma childATap_fiberMap_norm_eq (sgn_y sgn : Bool) {ρ_y : ℝ} (hρ : 0 ≤ ρ_y) (ε_t1 : ℝ) (y : Euc 2) :
    ‖childATap_fiberMap sgn_y sgn ρ_y ε_t1 y‖ = ρ_y * ‖childATap_wInOff ε_t1 sgn y‖ := by
  have hsq : ‖childATap_fiberMap sgn_y sgn ρ_y ε_t1 y‖ ^ 2 = (ρ_y * ‖childATap_wInOff ε_t1 sgn y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold childATap_fiberMap
    cases sgn_y <;> simp [Real.norm_eq_abs, mul_pow] <;> ring
  nlinarith [norm_nonneg (childATap_fiberMap sgn_y sgn ρ_y ε_t1 y),
    mul_nonneg hρ (norm_nonneg (childATap_wInOff ε_t1 sgn y))]

lemma childATap_fiberMap_norm_le (sgn_y sgn : Bool) {ρ_y ε_t1 : ℝ}
    (hρ : 0 < ρ_y) (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖childATap_fiberMap sgn_y sgn ρ_y ε_t1 y‖ ≤ ρ_y := by
  rw [childATap_fiberMap_norm_eq sgn_y sgn hρ.le ε_t1 y]
  have hlt := childATap_wInOff_norm_lt_13_16 hε1 hε1_le sgn hy
  nlinarith

lemma childATap_fiberMap_bij_fderiv (sgn_y sgn : Bool) {ρ_y ε_t1 : ℝ}
    (hρ : ρ_y ≠ 0) (hε1 : 0 < ε_t1) {y : Euc 2} (hy : ‖y‖ < 4) :
    Function.Bijective (fderiv ℝ (childATap_fiberMap sgn_y sgn ρ_y ε_t1) y) := by
  let S : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => ρ_y • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => (if sgn_y then -ρ_y else ρ_y) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hEq : childATap_fiberMap sgn_y sgn ρ_y ε_t1 = S ∘ childATap_wInOff ε_t1 sgn := by
    funext u; cases sgn_y <;> ext i <;> fin_cases i <;> simp [childATap_fiberMap, S]
  rw [hEq, fderiv_comp y S.differentiableAt ((contDiff_childATap_wInOff ε_t1 sgn).differentiable (by simp) y), S.fderiv]
  have hS_inj : Function.Injective S := fun v₁ v₂ h => by
    have h0 := congrArg (fun w : Euc 2 => w 0) h
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change ρ_y * v₁ 0 = ρ_y * v₂ 0 at h0
    change (if sgn_y then -ρ_y else ρ_y) * v₁ 1 = (if sgn_y then -ρ_y else ρ_y) * v₂ 1 at h1
    have h1_ne : (if sgn_y then -ρ_y else ρ_y) ≠ 0 := by cases sgn_y <;> simp [hρ]
    ext i; fin_cases i
    · exact mul_left_cancel₀ hρ h0
    · exact mul_left_cancel₀ h1_ne h1
  have hS_bij : Function.Bijective S :=
    ⟨hS_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hS_inj⟩
  exact hS_bij.comp (childATap_wInOff_bij_fderiv hε1 sgn hy)

lemma childATap_A_par_snd_wShrink (sgn_y sgn : Bool) (o_y ρ_y τ s ε_t1 σ_tiny r : ℝ) (u y : Euc 2) :
    euc4SndCLM (childA_A_par sgn_y o_y ρ_y
      (euc2ProdToEuc4 (u, childATap_wShrink τ s ε_t1 sgn σ_tiny r y))) =
      WithLp.toLp 2 ![ρ_y * (8 * τ), o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)] +
        childATap_sigma σ_tiny r • childATap_fiberMap sgn_y sgn ρ_y ε_t1 y := by
  unfold childA_A_par childATap_wShrink childATap_fiberMap
  have hsnd : ∀ a b : Euc 2, euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := fun a b => by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hsnd, hsnd]
  ext i; fin_cases i
  · change ρ_y * (8 * τ + childATap_sigma σ_tiny r * childATap_wInOff ε_t1 sgn y 0) =
      ρ_y * (8 * τ) + childATap_sigma σ_tiny r * (ρ_y * childATap_wInOff ε_t1 sgn y 0)
    ring
  · change o_y + (if sgn_y then -ρ_y else ρ_y) *
        (8 * s + childATap_sigma σ_tiny r * childATap_wInOff ε_t1 sgn y 1) =
      (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)) +
        childATap_sigma σ_tiny r * ((if sgn_y then -ρ_y else ρ_y) * childATap_wInOff ε_t1 sgn y 1)
    ring

end ChildATapNormalFiber

/-! ## Section 3: 2D Orthogonal Basis & Unit-Circle Angle Bound -/

section ChildATap2DGeom

/-- Quarter-turn `J(u) = (-u 1, u 0)` on `Euc 2`. -/
def childATap_perp2D (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-u 1, u 0]

lemma norm_childATap_perp2D (u : Euc 2) : ‖childATap_perp2D u‖ = ‖u‖ := by
  have hsq : ‖childATap_perp2D u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [childATap_perp2D, Real.norm_eq_abs]; ring
  nlinarith [norm_nonneg (childATap_perp2D u), norm_nonneg u]

lemma inner_self_childATap_perp2D (u : Euc 2) : ⟪u, childATap_perp2D u⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [childATap_perp2D]; ring

lemma childATap_decomp_ortho {θ : Euc 2} (hθ : ‖θ‖ = 1) (v : Euc 2) :
    v = ⟪θ, v⟫ • θ + ⟪childATap_perp2D θ, v⟫ • childATap_perp2D θ := by
  have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ
    rw [hθ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have hi1 : ⟪θ, v⟫ = θ 0 * v 0 + θ 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hi2 : ⟪childATap_perp2D θ, v⟫ = (-θ 1) * v 0 + θ 0 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [childATap_perp2D, mul_comm]
  ext i; fin_cases i
  · change v 0 = ⟪θ, v⟫ * θ 0 + ⟪childATap_perp2D θ, v⟫ * (-θ 1)
    rw [hi1, hi2]
    calc v 0 = (θ 0 ^ 2 + θ 1 ^ 2) * v 0 := by rw [hsq, one_mul]
      _ = (θ 0 * v 0 + θ 1 * v 1) * θ 0 + (-θ 1 * v 0 + θ 0 * v 1) * -θ 1 := by ring
  · change v 1 = ⟪θ, v⟫ * θ 1 + ⟪childATap_perp2D θ, v⟫ * θ 0
    rw [hi1, hi2]
    calc v 1 = (θ 0 ^ 2 + θ 1 ^ 2) * v 1 := by rw [hsq, one_mul]
      _ = (θ 0 * v 0 + θ 1 * v 1) * θ 1 + (-θ 1 * v 0 + θ 0 * v 1) * θ 0 := by ring

lemma childATap_norm_sq_ortho {θ : Euc 2} (hθ : ‖θ‖ = 1) (v : Euc 2) :
    ‖v‖ ^ 2 = ⟪θ, v⟫ ^ 2 + ⟪childATap_perp2D θ, v⟫ ^ 2 := by
  conv_lhs => rw [childATap_decomp_ortho hθ v]
  rw [norm_add_sq_real, norm_smul, norm_smul, hθ, norm_childATap_perp2D, hθ,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_self_childATap_perp2D]
  ring

lemma childATap_rotAngle2D_eq_linComb (α : ℝ) (u : Euc 2) :
    rotAngle2D α u = Real.cos α • u + Real.sin α • childATap_perp2D u := by
  ext i; fin_cases i <;> simp [rotAngle2D, childATap_perp2D] <;> ring

lemma childATap_hasDerivAt_rotAngle2D (u : Euc 2) (α : ℝ) :
    HasDerivAt (fun s : ℝ => rotAngle2D s u) (childATap_perp2D (rotAngle2D α u)) α := by
  have hEq : (fun s : ℝ => rotAngle2D s u) =
      fun s => Real.cos s • u + Real.sin s • childATap_perp2D u :=
    funext fun s => childATap_rotAngle2D_eq_linComb s u
  rw [hEq]
  have h1 := ((Real.hasDerivAt_cos α).smul_const u).add
    ((Real.hasDerivAt_sin α).smul_const (childATap_perp2D u))
  convert h1 using 1
  ext i; fin_cases i <;> simp [rotAngle2D, childATap_perp2D] <;> ring

/-- Geodesic rotation angle between two unit vectors in `Euc 2`:
`∃ α, |α| ≤ 2 * ‖θ₂ - θ₁‖ ∧ rotAngle2D α θ₁ = θ₂`. -/
lemma childATap_unit_rot_angle {θ₁ θ₂ : Euc 2} (h1 : ‖θ₁‖ = 1) (h2 : ‖θ₂‖ = 1) :
    ∃ α : ℝ, |α| ≤ 2 * ‖θ₂ - θ₁‖ ∧ rotAngle2D α θ₁ = θ₂ := by
  set c : ℝ := ⟪θ₁, θ₂⟫
  set s : ℝ := ⟪childATap_perp2D θ₁, θ₂⟫
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have := childATap_norm_sq_ortho h1 θ₂; rw [h2, one_pow] at this; exact this.symm
  have hc_le1 : c ≤ 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
  have hc_ge1 : -1 ≤ c := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
  set α0 : ℝ := Real.arccos c
  have hα0_nn : 0 ≤ α0 := Real.arccos_nonneg c
  have hα0_pi : α0 ≤ Real.pi := Real.arccos_le_pi c
  have hcos_α0 : Real.cos α0 = c := Real.cos_arccos hc_ge1 hc_le1
  have hsin_nn : 0 ≤ Real.sin α0 := Real.sin_nonneg_of_nonneg_of_le_pi hα0_nn hα0_pi
  have hsin_sq : Real.sin α0 ^ 2 = s ^ 2 := by
    have := Real.cos_sq_add_sin_sq α0; rw [hcos_α0] at this; linarith
  set α : ℝ := if 0 ≤ s then α0 else -α0
  refine ⟨α, ?_, ?_⟩
  · have hα_abs : |α| = α0 := by
      dsimp only [α]; split_ifs
      · exact abs_of_nonneg hα0_nn
      · rw [abs_neg]; exact abs_of_nonneg hα0_nn
    rw [hα_abs]
    have hdiff_sq : ‖θ₂ - θ₁‖ ^ 2 = (2 * Real.sin (α0 / 2)) ^ 2 := by
      have h1_eq : ‖θ₂ - θ₁‖ ^ 2 = 2 - 2 * c := by
        rw [norm_sub_sq_real, h1, h2, real_inner_comm]; ring
      have hcos2 : Real.cos α0 = 1 - 2 * Real.sin (α0 / 2) ^ 2 := by
        have h2a := Real.cos_two_mul (α0 / 2)
        have hcs2 := Real.cos_sq_add_sin_sq (α0 / 2)
        rw [show 2 * (α0 / 2) = α0 by ring] at h2a
        linarith
      rw [h1_eq, ← hcos_α0, hcos2]; ring
    have hsin_half_nn : 0 ≤ Real.sin (α0 / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hnorm_eq : ‖θ₂ - θ₁‖ = 2 * Real.sin (α0 / 2) := by
      nlinarith [norm_nonneg (θ₂ - θ₁), hsin_half_nn]
    have hjordan : 2 / Real.pi * (α0 / 2) ≤ Real.sin (α0 / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hmul : α0 ≤ 4 * Real.sin (α0 / 2) := by
      have h1 : α0 / Real.pi ≤ Real.sin (α0 / 2) := by
        have : 2 / Real.pi * (α0 / 2) = α0 / Real.pi := by field_simp [hpi_pos.ne']
        linarith
      have h2 : α0 ≤ 4 * (α0 / Real.pi) := by
        rw [mul_div_assoc', le_div_iff₀ hpi_pos]; nlinarith
      linarith
    linarith
  · rw [childATap_rotAngle2D_eq_linComb]
    have hcos_α : Real.cos α = c := by
      dsimp only [α]; split_ifs
      · exact hcos_α0
      · rw [Real.cos_neg]; exact hcos_α0
    have hsin_α : Real.sin α = s := by
      dsimp only [α]; split_ifs with hs
      · nlinarith
      · rw [Real.sin_neg]; nlinarith
    rw [hcos_α, hsin_α, ← childATap_decomp_ortho h1 θ₂]

end ChildATap2DGeom

#print axioms Poincare4DModern.Core.contDiff_childATap_tProf
#print axioms Poincare4DModern.Core.deriv_childATap_tProf_r_neg
#print axioms Poincare4DModern.Core.childATap_wShrink_norm_lt_15_16
#print axioms Poincare4DModern.Core.childATap_A_par_snd_wShrink
#print axioms Poincare4DModern.Core.childATap_unit_rot_angle

end Poincare4DModern.Core
