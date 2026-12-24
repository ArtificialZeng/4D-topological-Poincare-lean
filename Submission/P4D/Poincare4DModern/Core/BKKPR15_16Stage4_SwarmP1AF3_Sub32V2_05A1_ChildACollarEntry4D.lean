import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A4_PullbackAndHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module 05A1: Shell-to-Collar Entry Immersion (`childA_entryMap`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A1_ChildACollarEntry4D`)

First modular layer of the `Sub2.5` longitude top-cap (`ChildA`) L-taper engine, operating directly
on the concrete pinched shell-torus boundary `s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn ∘ torusBasisAMap`
and the opposite Stage-1 cap collar transition `tr : S2BCollarTransition G V_inj C_opp (!isB)` from
`S2B_04A2..04A4`:

1. **Section 1 — Smooth Scalar Entry Profiles (`childA_gRamp`, `childA_fRamp`, `childA_tProf`, `childA_lam`)**:
   - `childA_tProf ε_s ε_t0 r y`: equals `ε_s + ε_t0 * cos((1/8) * y 1)` at `r = 1`, strictly
     decreases in `r` on `(15/16, 1]`, becomes `y`-independent on `r ≤ 63/64`, and flattens to the
     constant `ε_s + 3 * ε_t0` on `r ≤ 15/16`.
   - `childA_lam c_Lam r`: equals `1` on `[61/64, ∞)`, strictly increases on `(-∞, 61/64)`, and is
     linear `1 - c_Lam * (61/64 - r)` on `(-∞, 59/64]`.
   - Decoupling: `∂(childA_tProf)/∂y ≡ 0` everywhere `childA_lam'(r) ≠ 0` (`r ≤ 63/64`),
     eliminating any `ε_t0 / ε_t1` ratio constraint!
2. **Section 2 — Exact `torusBasisAMap` Identification & `childA_polarOut` Smooth Left-Inverse**:
   - `childA_shellPinched_at_basisA_eq_collarOutPt`: exact algebraic equality identifying
     `s2bShellPinched isB ... (torusBasisAMap p)` with `s2bCollarOutPt (!isB) (rotAngle2D φ (-p.1.1))
     (childA_wIn τ s ε_t1 sgn p.1.2) (childA_t0 ε_s ε_t0 p.1.2)` for BOTH Case A and Case B.
   - `childA_wIn_norm_lt_13_16`, `childA_wIn_norm_lt_15_16`, `childA_wIn_bij_fderiv`, `childA_wIn_injOn`.
   - `childA_polarOut isB (x, w) := s2bCollarOutPt (!isB) (‖x‖⁻¹ • x) w (‖x‖ - 1)` and explicit
     `C^∞` left-inverse `childA_polarOutInv isB`, proving `ContDiffOn ∞`, `InjOn`, and bijective
     4D `fderiv` on `childA_polarOutDom = {1/2 < ‖x‖ < 3/2, ‖w‖ < 2}`!
3. **Section 3 — Master Collar-Entry Immersion (`childA_exists_collar_entry`)**:
   - For any `tr : S2BCollarTransition G V_inj C_opp (!isB)` and `r_lo ∈ [1/2, 1)`, constructs
     `δ_entry, c_Lam > 0` such that `childA_entryMap` is a `C^∞` 4D immersion on an open neighborhood
     of `{29/32 ≤ ‖x‖ ≤ 1, ‖y‖ ≤ 1}` with:
     - exact agreement with `tr.H_inv ∘ s2bShellPinched ... ∘ torusBasisAMap` on `attachingRegion`,
     - bijective 4D `fderiv` everywhere on `{29/32 ≤ ‖x‖ ≤ 1, ‖y‖ ≤ 1}` (via the exact scalar
       `ρ_v` sign proof — zero `ε_t0 / ε_t1` ratio!),
     - image strictly inside `{r_lo < ‖u‖ < 1, ‖v‖ < 15/16}` (`⊆ tr.W_col`),
     - 100% disjointness from `tr.H_inv '' (s2bShellPinched ... '' swarmFullThickTorus4D)` on
       `{29/32 ≤ ‖x‖ < 1, ‖y‖ ≤ 1}` (via strict monotonicity of `ρ_v`!),
     - clean constant-`t` factorization `(childA_lam c_Lam ‖x‖ • u_flat, v_flat)` on `{29/32 ≤ ‖x‖ ≤ 15/16}`
       with uniform `C^1` proximity `< η_c1` to `(rotAngle2D φ (-x/‖x‖), childA_wIn y)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Smooth Scalar Entry Profiles (`childA_gRamp`, `childA_fRamp`, `childA_tProf`, `childA_lam`) -/

section ChildAScalarProfiles

private lemma childA_hasDerivAt_const_sub_id (c s : ℝ) :
    HasDerivAt (fun t : ℝ => c - t) (-1) s := by
  convert (hasDerivAt_const s c).sub (hasDerivAt_id s) using 1
  · funext t; rfl
  · norm_num

private lemma childA_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma childA_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma childA_fst_euc2ProdCLM (p : Euc 2 × Euc 2) :
    euc4FstCLM (euc2ProdToEuc4CLM p) = p.1 :=
  childA_fst_euc2Prod p.1 p.2

private lemma childA_snd_euc2ProdCLM (p : Euc 2 × Euc 2) :
    euc4SndCLM (euc2ProdToEuc4CLM p) = p.2 :=
  childA_snd_euc2Prod p.1 p.2

private lemma childA_contDiffAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x := by
  have hEq : (fun u : Euc 2 => ‖u‖) = fun u => Real.sqrt (‖u‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg u)).symm
  rw [hEq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    s2b_contDiff_norm_sq_euc2'.contDiffAt

private lemma childA_abs_coord_le_norm (u : Euc 2) (i : Fin 2) :
    |u i| ≤ ‖u‖ :=
  Real.norm_eq_abs (u i) ▸ PiLp.norm_apply_le u i

private lemma childA_norm_euc2Prod_zero (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [euc2ProdToEuc4, mkEuc4, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]

/-- Smooth capping ramp on `ℝ`: `g(0) = 0`, `g'(s) > 0` on `[0, 1/16)`, and `g(s) = 1/16` on `[1/16, ∞)`. -/
def childA_gRamp (s : ℝ) : ℝ :=
  s + Real.smoothTransition (16 * s) * (1 / 16 - s)

lemma contDiff_childA_gRamp : ContDiff ℝ ∞ childA_gRamp :=
  contDiff_id.add
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_const.sub contDiff_id))

lemma childA_gRamp_zero : childA_gRamp 0 = 0 := by
  unfold childA_gRamp
  rw [mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero]

lemma childA_gRamp_eq_const {s : ℝ} (hs : 1 / 16 ≤ s) : childA_gRamp s = 1 / 16 := by
  unfold childA_gRamp
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * s), one_mul]
  ring

lemma childA_gRamp_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ childA_gRamp s ∧ childA_gRamp s ≤ 1 / 16 := by
  unfold childA_gRamp
  have hτ0 : 0 ≤ Real.smoothTransition (16 * s) := Real.smoothTransition.nonneg _
  have hτ1 : Real.smoothTransition (16 * s) ≤ 1 := Real.smoothTransition.le_one _
  by_cases h16 : s ≤ 1 / 16
  · constructor <;> nlinarith
  · push Not at h16
    rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * s)]
    constructor <;> linarith

lemma childA_gRamp_pos {s : ℝ} (hs : 0 < s) : 0 < childA_gRamp s := by
  unfold childA_gRamp
  have hτ0 : 0 ≤ Real.smoothTransition (16 * s) := Real.smoothTransition.nonneg _
  have hτ1 : Real.smoothTransition (16 * s) ≤ 1 := Real.smoothTransition.le_one _
  by_cases h16 : s ≤ 1 / 16
  · nlinarith
  · push Not at h16
    rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * s)]
    linarith

lemma deriv_childA_gRamp_nonneg {s : ℝ} (_hs : 0 ≤ s) : 0 ≤ deriv childA_gRamp s := by
  by_cases h16 : 1 / 16 < s
  · have hev : childA_gRamp =ᶠ[𝓝 s] fun _ => (1 / 16 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h16] with t ht
      exact childA_gRamp_eq_const ht.le
    rw [hev.deriv_eq, deriv_const]
  · push Not at h16
    have hd_τ : HasDerivAt (fun t => Real.smoothTransition (16 * t))
        (deriv Real.smoothTransition (16 * s) * 16) s := by
      have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (16 * s)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => 16 * t) 16 s := by
        simpa using (hasDerivAt_id s).const_mul (16 : ℝ)
      simpa [Function.comp_def] using h1.comp s h2
    have hd_sub : HasDerivAt (fun t : ℝ => (1 / 16 : ℝ) - t) (-1) s :=
      childA_hasDerivAt_const_sub_id (1 / 16 : ℝ) s
    have hd : HasDerivAt childA_gRamp
        (1 + (deriv Real.smoothTransition (16 * s) * 16 * (1 / 16 - s) +
          Real.smoothTransition (16 * s) * (-1))) s :=
      (hasDerivAt_id s).add (hd_τ.mul hd_sub)
    rw [hd.deriv]
    have hτ1 : Real.smoothTransition (16 * s) ≤ 1 := Real.smoothTransition.le_one _
    have hd0 : 0 ≤ deriv Real.smoothTransition (16 * s) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith

lemma deriv_childA_gRamp_pos {s : ℝ} (_hs0 : 0 ≤ s) (hs16 : s < 1 / 16) :
    0 < deriv childA_gRamp s := by
  have hd_τ : HasDerivAt (fun t => Real.smoothTransition (16 * t))
      (deriv Real.smoothTransition (16 * s) * 16) s := by
    have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (16 * s)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => 16 * t) 16 s := by
      simpa using (hasDerivAt_id s).const_mul (16 : ℝ)
    simpa [Function.comp_def] using h1.comp s h2
  have hd_sub : HasDerivAt (fun t : ℝ => (1 / 16 : ℝ) - t) (-1) s :=
    childA_hasDerivAt_const_sub_id (1 / 16 : ℝ) s
  have hd : HasDerivAt childA_gRamp
      (1 + (deriv Real.smoothTransition (16 * s) * 16 * (1 / 16 - s) +
        Real.smoothTransition (16 * s) * (-1))) s :=
    (hasDerivAt_id s).add (hd_τ.mul hd_sub)
  rw [hd.deriv]
  have hτ_lt1 : Real.smoothTransition (16 * s) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have hd0 : 0 ≤ deriv Real.smoothTransition (16 * s) :=
    Real.smoothTransition.monotone.deriv_nonneg
  nlinarith

/-- Smooth turn-on ramp on `ℝ`: `f(s) = 0` on `(-∞, 0]`, `f'(s) > 0` on `(0, ∞)`, and `f(s) = s` on `[1/32, ∞)`. -/
def childA_fRamp (s : ℝ) : ℝ :=
  Real.smoothTransition (32 * s) * s

lemma contDiff_childA_fRamp : ContDiff ℝ ∞ childA_fRamp :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_id

lemma childA_fRamp_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : childA_fRamp s = 0 := by
  unfold childA_fRamp
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 32 * s ≤ 0), zero_mul]

lemma childA_fRamp_eq_id {s : ℝ} (hs : 1 / 32 ≤ s) : childA_fRamp s = s := by
  unfold childA_fRamp
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 32 * s), one_mul]

lemma childA_fRamp_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ childA_fRamp s ∧ childA_fRamp s ≤ s := by
  unfold childA_fRamp
  have h0 := Real.smoothTransition.nonneg (32 * s)
  have h1 := Real.smoothTransition.le_one (32 * s)
  exact ⟨mul_nonneg h0 hs, by nlinarith⟩

lemma deriv_childA_fRamp_nonneg (s : ℝ) : 0 ≤ deriv childA_fRamp s := by
  by_cases hs : s ≤ 0
  · by_cases hs0 : s < 0
    · have hev : childA_fRamp =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs0] with t ht
        exact childA_fRamp_zero_of_nonpos ht.le
      rw [hev.deriv_eq, deriv_const]
    · have h0 : s = 0 := le_antisymm hs (not_lt.mp hs0)
      subst h0
      have hd_τ : HasDerivAt (fun t => Real.smoothTransition (32 * t))
          (deriv Real.smoothTransition (32 * 0) * 32) 0 := by
        have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (32 * 0)).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => 32 * t) 32 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (32 : ℝ)
        simpa [Function.comp_def] using h1.comp 0 h2
      have hd : HasDerivAt childA_fRamp
          (deriv Real.smoothTransition (32 * 0) * 32 * 0 + Real.smoothTransition (32 * 0) * 1) 0 :=
        hd_τ.mul (hasDerivAt_id 0)
      rw [hd.deriv]; simp [Real.smoothTransition.zero_of_nonpos le_rfl]
  · push Not at hs
    have hd_τ : HasDerivAt (fun t => Real.smoothTransition (32 * t))
        (deriv Real.smoothTransition (32 * s) * 32) s := by
      have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (32 * s)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => 32 * t) 32 s := by
        simpa using (hasDerivAt_id s).const_mul (32 : ℝ)
      simpa [Function.comp_def] using h1.comp s h2
    have hd : HasDerivAt childA_fRamp
        (deriv Real.smoothTransition (32 * s) * 32 * s + Real.smoothTransition (32 * s) * 1) s :=
      hd_τ.mul (hasDerivAt_id s)
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg (32 * s)
    have hd0 : 0 ≤ deriv Real.smoothTransition (32 * s) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith

lemma deriv_childA_fRamp_pos {s : ℝ} (hs : 0 < s) : 0 < deriv childA_fRamp s := by
  have hd_τ : HasDerivAt (fun t => Real.smoothTransition (32 * t))
      (deriv Real.smoothTransition (32 * s) * 32) s := by
    have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (32 * s)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => 32 * t) 32 s := by
      simpa using (hasDerivAt_id s).const_mul (32 : ℝ)
    simpa [Function.comp_def] using h1.comp s h2
  have hd : HasDerivAt childA_fRamp
      (deriv Real.smoothTransition (32 * s) * 32 * s + Real.smoothTransition (32 * s) * 1) s :=
    hd_τ.mul (hasDerivAt_id s)
  rw [hd.deriv]
  have hpos : 0 < Real.smoothTransition (32 * s) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have hd0 : 0 ≤ deriv Real.smoothTransition (32 * s) :=
    Real.smoothTransition.monotone.deriv_nonneg
  nlinarith

/-- Boundary outward offset `t₀(y) = ε_s + ε_t0 * cos((1/8) * y 1)` at `r = 1`. -/
def childA_t0 (ε_s ε_t0 : ℝ) (y : Euc 2) : ℝ :=
  ε_s + ε_t0 * Real.cos ((1 / 8 : ℝ) * y 1)

lemma contDiff_childA_t0 (ε_s ε_t0 : ℝ) : ContDiff ℝ ∞ (childA_t0 ε_s ε_t0) :=
  contDiff_const.add (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)))

/-- Outward radial collar profile `t(r, y)`:
- at `r = 1`: equals `childA_t0 ε_s ε_t0 y`,
- on `r ∈ (15/16, 1]`: strictly decreasing in `r` (`∂t/∂r < 0`),
- on `r ≤ 63/64`: independent of `y` (`∂t/∂y = 0`),
- on `r ≤ 15/16`: constant `ε_s + 3 * ε_t0`! -/
def childA_tProf (ε_s ε_t0 r : ℝ) (y : Euc 2) : ℝ :=
  (1 - Real.smoothTransition (64 * (1 - r))) * childA_t0 ε_s ε_t0 y +
    Real.smoothTransition (64 * (1 - r)) * (ε_s + 2 * ε_t0) +
    16 * ε_t0 * childA_gRamp (1 - r)

lemma contDiff_childA_tProf (ε_s ε_t0 : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childA_tProf ε_s ε_t0 q.1 q.2) := by
  have hτ : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => Real.smoothTransition (64 * (1 - q.1))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  have ht0 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childA_t0 ε_s ε_t0 q.2) :=
    (contDiff_childA_t0 ε_s ε_t0).comp contDiff_snd
  have hg : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => childA_gRamp (1 - q.1)) :=
    contDiff_childA_gRamp.comp (contDiff_const.sub contDiff_fst)
  exact (((contDiff_const.sub hτ).mul ht0).add (hτ.mul contDiff_const)).add (contDiff_const.mul hg)

lemma childA_tProf_at_one (ε_s ε_t0 : ℝ) (y : Euc 2) :
    childA_tProf ε_s ε_t0 1 y = childA_t0 ε_s ε_t0 y := by
  unfold childA_tProf
  rw [sub_self, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl, childA_gRamp_zero]
  ring

lemma childA_tProf_indep_y {ε_s ε_t0 r : ℝ} (hr : r ≤ 63 / 64) (y : Euc 2) :
    childA_tProf ε_s ε_t0 r y = (ε_s + 2 * ε_t0) + 16 * ε_t0 * childA_gRamp (1 - r) := by
  unfold childA_tProf
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 64 * (1 - r))]
  ring

lemma childA_tProf_const {ε_s ε_t0 r : ℝ} (hr : r ≤ 15 / 16) (y : Euc 2) :
    childA_tProf ε_s ε_t0 r y = ε_s + 3 * ε_t0 := by
  rw [childA_tProf_indep_y (by linarith) y, childA_gRamp_eq_const (by linarith)]
  ring

lemma childA_tProf_bounds {ε_s ε_t0 r : ℝ} (_hεs : 0 < ε_s) (hεt0 : 0 < ε_t0)
    (hεt0_le : ε_t0 ≤ ε_s / 16) (hr : r ≤ 1) (y : Euc 2) :
    ε_s / 2 < childA_tProf ε_s ε_t0 r y ∧ childA_tProf ε_s ε_t0 r y ≤ ε_s + 3 * ε_t0 := by
  unfold childA_tProf childA_t0
  have hcos1 := Real.neg_one_le_cos ((1 / 8 : ℝ) * y 1)
  have hcos2 := Real.cos_le_one ((1 / 8 : ℝ) * y 1)
  have hτ0 := Real.smoothTransition.nonneg (64 * (1 - r))
  have hτ1 := Real.smoothTransition.le_one (64 * (1 - r))
  have hg := childA_gRamp_bounds (show 0 ≤ 1 - r by linarith)
  have hlo : ε_s - ε_t0 ≤ ε_s + ε_t0 * Real.cos ((1 / 8 : ℝ) * y 1) := by nlinarith
  have hhi : ε_s + ε_t0 * Real.cos ((1 / 8 : ℝ) * y 1) ≤ ε_s + ε_t0 := by nlinarith
  constructor <;> nlinarith

lemma childA_tProf_gt_t0 {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0) (hr : r < 1) (y : Euc 2) :
    childA_t0 ε_s ε_t0 y < childA_tProf ε_s ε_t0 r y := by
  unfold childA_tProf
  have hcos2 := Real.cos_le_one ((1 / 8 : ℝ) * y 1)
  have hτ0 := Real.smoothTransition.nonneg (64 * (1 - r))
  have hg := childA_gRamp_pos (show 0 < 1 - r by linarith)
  have hdiff : 0 ≤ (ε_s + 2 * ε_t0) - childA_t0 ε_s ε_t0 y := by
    unfold childA_t0; nlinarith
  nlinarith

lemma deriv_childA_tProf_r_nonpos {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0) (hr : r ≤ 1) (y : Euc 2) :
    deriv (fun s => childA_tProf ε_s ε_t0 s y) r ≤ 0 := by
  have hd_τ : HasDerivAt (fun s => Real.smoothTransition (64 * (1 - s)))
      (deriv Real.smoothTransition (64 * (1 - r)) * (-64)) r := by
    have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (64 * (1 - r))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 64 * (1 - s)) (-64) r := by
      have h := (childA_hasDerivAt_const_sub_id 1 r).const_mul (64 : ℝ)
      convert h using 1; norm_num
    simpa [Function.comp_def] using h1.comp r h2
  have hd_g : HasDerivAt (fun s => childA_gRamp (1 - s))
      (deriv childA_gRamp (1 - r) * (-1)) r := by
    have h1 := (contDiff_childA_gRamp.differentiable (by simp) (1 - r)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r :=
      childA_hasDerivAt_const_sub_id 1 r
    simpa [Function.comp_def] using h1.comp r h2
  have hd : HasDerivAt (fun s => childA_tProf ε_s ε_t0 s y)
      ((-(deriv Real.smoothTransition (64 * (1 - r)) * (-64))) * childA_t0 ε_s ε_t0 y +
        (deriv Real.smoothTransition (64 * (1 - r)) * (-64)) * (ε_s + 2 * ε_t0) +
        16 * ε_t0 * (deriv childA_gRamp (1 - r) * (-1))) r := by
    unfold childA_tProf
    have h1 := ((((hasDerivAt_const r (1 : ℝ)).sub hd_τ).mul_const (childA_t0 ε_s ε_t0 y)).add
      (hd_τ.mul_const (ε_s + 2 * ε_t0))).add (hd_g.const_mul (16 * ε_t0))
    convert h1 using 1; ring
  rw [hd.deriv]
  have hcos2 := Real.cos_le_one ((1 / 8 : ℝ) * y 1)
  have hdiff : 0 ≤ (ε_s + 2 * ε_t0) - childA_t0 ε_s ε_t0 y := by unfold childA_t0; nlinarith
  have hdτ0 : 0 ≤ deriv Real.smoothTransition (64 * (1 - r)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hdg0 := deriv_childA_gRamp_nonneg (show 0 ≤ 1 - r by linarith)
  nlinarith

lemma deriv_childA_tProf_r_neg {ε_s ε_t0 r : ℝ} (hεt0 : 0 < ε_t0)
    (hr0 : 15 / 16 < r) (hr1 : r ≤ 1) (y : Euc 2) :
    deriv (fun s => childA_tProf ε_s ε_t0 s y) r < 0 := by
  have hd_τ : HasDerivAt (fun s => Real.smoothTransition (64 * (1 - s)))
      (deriv Real.smoothTransition (64 * (1 - r)) * (-64)) r := by
    have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (64 * (1 - r))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 64 * (1 - s)) (-64) r := by
      have h := (childA_hasDerivAt_const_sub_id 1 r).const_mul (64 : ℝ)
      convert h using 1; norm_num
    simpa [Function.comp_def] using h1.comp r h2
  have hd_g : HasDerivAt (fun s => childA_gRamp (1 - s))
      (deriv childA_gRamp (1 - r) * (-1)) r := by
    have h1 := (contDiff_childA_gRamp.differentiable (by simp) (1 - r)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r :=
      childA_hasDerivAt_const_sub_id 1 r
    simpa [Function.comp_def] using h1.comp r h2
  have hd : HasDerivAt (fun s => childA_tProf ε_s ε_t0 s y)
      ((-(deriv Real.smoothTransition (64 * (1 - r)) * (-64))) * childA_t0 ε_s ε_t0 y +
        (deriv Real.smoothTransition (64 * (1 - r)) * (-64)) * (ε_s + 2 * ε_t0) +
        16 * ε_t0 * (deriv childA_gRamp (1 - r) * (-1))) r := by
    unfold childA_tProf
    have h1 := ((((hasDerivAt_const r (1 : ℝ)).sub hd_τ).mul_const (childA_t0 ε_s ε_t0 y)).add
      (hd_τ.mul_const (ε_s + 2 * ε_t0))).add (hd_g.const_mul (16 * ε_t0))
    convert h1 using 1; ring
  rw [hd.deriv]
  have hcos2 := Real.cos_le_one ((1 / 8 : ℝ) * y 1)
  have hdiff : 0 ≤ (ε_s + 2 * ε_t0) - childA_t0 ε_s ε_t0 y := by unfold childA_t0; nlinarith
  have hdτ0 : 0 ≤ deriv Real.smoothTransition (64 * (1 - r)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hdg_pos := deriv_childA_gRamp_pos (show 0 ≤ 1 - r by linarith) (show 1 - r < 1 / 16 by linarith)
  nlinarith

/-- Overlapping radial scaling factor `Lam(r)`: `= 1` on `[61/64, ∞)`, strictly increasing on
`(-∞, 61/64)`, and linear `1 - c_Lam * (61/64 - r)` on `(-∞, 59/64]`. -/
def childA_lam (c_Lam r : ℝ) : ℝ :=
  1 - c_Lam * childA_fRamp (61 / 64 - r)

lemma contDiff_childA_lam (c_Lam : ℝ) : ContDiff ℝ ∞ (childA_lam c_Lam) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_childA_fRamp.comp (contDiff_const.sub contDiff_id)))

lemma childA_lam_eq_one {c_Lam r : ℝ} (hr : 61 / 64 ≤ r) : childA_lam c_Lam r = 1 := by
  unfold childA_lam
  rw [childA_fRamp_zero_of_nonpos (by linarith), mul_zero, sub_zero]

lemma childA_lam_linear {c_Lam r : ℝ} (hr : r ≤ 59 / 64) :
    childA_lam c_Lam r = 1 - c_Lam * (61 / 64 - r) := by
  unfold childA_lam
  rw [childA_fRamp_eq_id (by linarith)]

lemma childA_lam_bounds {c_Lam r : ℝ} (hc : 0 < c_Lam) (hr0 : 29 / 32 ≤ r) (_hr1 : r ≤ 1) :
    1 - c_Lam / 16 ≤ childA_lam c_Lam r ∧ childA_lam c_Lam r ≤ 1 := by
  unfold childA_lam
  by_cases h61 : 61 / 64 ≤ r
  · rw [childA_fRamp_zero_of_nonpos (by linarith)]; constructor <;> linarith
  · push Not at h61
    have hf := childA_fRamp_bounds (show 0 ≤ 61 / 64 - r by linarith)
    constructor <;> nlinarith

lemma childA_lam_lt_one {c_Lam r : ℝ} (hc : 0 < c_Lam) (hr : r < 61 / 64) :
    childA_lam c_Lam r < 1 := by
  unfold childA_lam childA_fRamp
  have hpos : 0 < Real.smoothTransition (32 * (61 / 64 - r)) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have hdiff : 0 < 61 / 64 - r := by linarith
  have hmul : 0 < Real.smoothTransition (32 * (61 / 64 - r)) * (61 / 64 - r) :=
    mul_pos hpos hdiff
  nlinarith

lemma deriv_childA_lam_nonneg {c_Lam : ℝ} (hc : 0 < c_Lam) (r : ℝ) :
    0 ≤ deriv (childA_lam c_Lam) r := by
  have hd_f : HasDerivAt (fun s => childA_fRamp (61 / 64 - s))
      (deriv childA_fRamp (61 / 64 - r) * (-1)) r := by
    have h1 := (contDiff_childA_fRamp.differentiable (by simp) (61 / 64 - r)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 61 / 64 - s) (-1) r :=
      childA_hasDerivAt_const_sub_id (61 / 64 : ℝ) r
    simpa [Function.comp_def] using h1.comp r h2
  have hd : HasDerivAt (childA_lam c_Lam) (-(c_Lam * (deriv childA_fRamp (61 / 64 - r) * (-1)))) r := by
    unfold childA_lam
    have h := (hasDerivAt_const r (1 : ℝ)).sub (hd_f.const_mul c_Lam)
    convert h using 1; ring
  rw [hd.deriv]
  have hf0 := deriv_childA_fRamp_nonneg (61 / 64 - r)
  nlinarith

lemma deriv_childA_lam_pos {c_Lam r : ℝ} (hc : 0 < c_Lam) (hr : r < 61 / 64) :
    0 < deriv (childA_lam c_Lam) r := by
  have hd_f : HasDerivAt (fun s => childA_fRamp (61 / 64 - s))
      (deriv childA_fRamp (61 / 64 - r) * (-1)) r := by
    have h1 := (contDiff_childA_fRamp.differentiable (by simp) (61 / 64 - r)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 61 / 64 - s) (-1) r :=
      childA_hasDerivAt_const_sub_id (61 / 64 : ℝ) r
    simpa [Function.comp_def] using h1.comp r h2
  have hd : HasDerivAt (childA_lam c_Lam) (-(c_Lam * (deriv childA_fRamp (61 / 64 - r) * (-1)))) r := by
    unfold childA_lam
    have h := (hasDerivAt_const r (1 : ℝ)).sub (hd_f.const_mul c_Lam)
    convert h using 1; ring
  rw [hd.deriv]
  have hf0 := deriv_childA_fRamp_pos (show 0 < 61 / 64 - r by linarith)
  nlinarith

end ChildAScalarProfiles

/-! ## Section 2: Exact `basisA` Identification (`childA_wIn`) & `childA_polarOut` Smooth Left-Inverse -/

section ChildABasisAAndPolarOut

/-- Normal-fiber target coordinate `w_in(y)` of `s2bShellPinched ... (torusBasisAMap (θ, y))` in
`s2bCollarOutPt (!isB)` coordinates. -/
def childA_wIn (τ s ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) : Euc 2 :=
  let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * y 1) torusBaseE0)
  let t0 := (1 / 8 : ℝ) * y 0
  WithLp.toLp 2 ![8 * (τ + ε_t1 * w 1), 8 * (s + (t0 - (1 / 2 : ℝ) * Real.sin t0))]

lemma childA_wIn_apply0 (τ s ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) :
    childA_wIn τ s ε_t1 sgn y 0 =
      8 * (τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1))) := by
  unfold childA_wIn
  cases sgn <;> simp [tgReflY2D, rotAngle2D_torusBaseE0]

lemma childA_wIn_apply1 (τ s ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) :
    childA_wIn τ s ε_t1 sgn y 1 =
      8 * (s + ((1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0))) := by
  unfold childA_wIn; simp

lemma childA_tgReflY2D_rotBase_apply0 (b : Bool) (t : ℝ) :
    (tgReflY2D b (rotAngle2D t torusBaseE0)) 0 = Real.cos t := by
  cases b <;> simp [tgReflY2D, rotAngle2D_torusBaseE0]

/-- **Exact Algebraic Identification (`childA_shellPinched_at_basisA_eq_collarOutPt`)**:
For BOTH Case A (`isB = false`) and Case B (`isB = true`), `s2bShellPinched isB ... (torusBasisAMap p)`
is literally `s2bCollarOutPt (!isB) (rotAngle2D φ (-p.1.1)) (childA_wIn ... p.1.2) (childA_t0 ... p.1.2)`. -/
lemma childA_shellPinched_at_basisA_eq_collarOutPt
    (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      s2bCollarOutPt (!isB) (rotAngle2D φ (-p.1.1.1))
        (childA_wIn τ s ε_t1 sgn p.1.2.1) (childA_t0 ε_s ε_t0 p.1.2.1) := by
  have hw0 : (tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)) 0 =
      Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) :=
    childA_tgReflY2D_rotBase_apply0 (!sgn) _
  have h80 : (1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn p.1.2.1 0 =
      τ + ε_t1 * (tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)) 1 := by
    unfold childA_wIn; simp only [Matrix.cons_val_zero]; ring
  have h81 : (1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn p.1.2.1 1 =
      s + ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)) := by
    unfold childA_wIn; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  cases isB
  · rw [s2bShellPinchedA_at_basisA]
    simp only [s2bCollarOutPt, Bool.not_false, ↓reduceIte, childA_t0, hw0, h80, h81, add_assoc]
  · rw [s2bShellPinchedB_at_basisA]
    simp only [s2bCollarOutPt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, childA_t0, hw0, h80, h81, add_assoc]

lemma childA_wIn_norm_lt_13_16 {τ s ε_t1 : ℝ} (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) (sgn : Bool) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖childA_wIn τ s ε_t1 sgn y‖ < 13 / 16 := by
  have hy0 : |y 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y (0 : Fin 2)).trans hy
  have ht0 : |(1 / 8 : ℝ) * y 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hpinch : |(1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0)| ≤ 5 / 64 := by
    have h1 := s2b_pinch_anti_angle_bound ht0; linarith
  have hsin : |Real.sin ((1 / 8 : ℝ) * y 1)| ≤ 1 := Real.abs_sin_le_one _
  have hc0 : |childA_wIn τ s ε_t1 sgn y 0| ≤ 33 / 128 := by
    rw [childA_wIn_apply0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)| ≤ 1 := by
      split_ifs <;> simpa [abs_neg] using hsin
    have h2 : |τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1))| ≤
        |τ| + |ε_t1| * |if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)| := by
      have habs := abs_add_le τ (ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)))
      rwa [abs_mul] at habs
    rw [abs_of_pos hε1] at h2
    nlinarith
  have hc1 : |childA_wIn τ s ε_t1 sgn y 1| ≤ 3 / 4 := by
    rw [childA_wIn_apply1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 := abs_add_le s ((1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0))
    linarith
  have hsq : ‖childA_wIn τ s ε_t1 sgn y‖ ^ 2 < (13 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have h0sq : |childA_wIn τ s ε_t1 sgn y 0| ^ 2 ≤ (33 / 128 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have h1sq : |childA_wIn τ s ε_t1 sgn y 1| ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hc1 2
    nlinarith
  nlinarith [norm_nonneg (childA_wIn τ s ε_t1 sgn y)]

lemma childA_wIn_norm_lt_15_16 {τ s ε_t1 : ℝ} (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) (sgn : Bool) {y : Euc 2} (hy : ‖y‖ < 9 / 8) :
    ‖childA_wIn τ s ε_t1 sgn y‖ < 15 / 16 := by
  have hy0 : |y 0| < 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y (0 : Fin 2)).trans_lt hy
  have hpinch : |(1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0)| ≤ 45 / 512 := by
    have hlow : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 → (3 / 4 : ℝ) * x ≤ Real.sin x := fun x hx0 hx4 => by
      let h (u : ℝ) : ℝ := Real.sin u - (3 / 4 : ℝ) * u
      have hmono : MonotoneOn h (Set.Icc 0 (1 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
          (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
          (fun u _ => ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).const_mul (3 / 4 : ℝ))).differentiableAt.differentiableWithinAt)
          fun u hu => ?_
        have hhd : HasDerivAt h (Real.cos u - (3 / 4 : ℝ) * 1) u :=
          (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).const_mul (3 / 4 : ℝ))
        rw [hhd.deriv]
        have hu1 := (interior_Icc (a := (0 : ℝ)) (b := 1 / 4) ▸ hu).1
        have hu2 := (interior_Icc (a := (0 : ℝ)) (b := 1 / 4) ▸ hu).2
        have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
          have := Real.cos_two_mul (u / 2)
          have hcs := Real.cos_sq_add_sin_sq (u / 2)
          rw [show 2 * (u / 2) = u by ring] at this; linarith
        have hs2 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        nlinarith
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx4⟩ hx0
      dsimp only [h] at this; simp only [Real.sin_zero, mul_zero, sub_zero] at this; linarith
    set x := (1 / 8 : ℝ) * y 0
    have hx_abs : |x| ≤ 9 / 64 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx_abs
      have h1 := hlow x hx0 (by linarith)
      have h2 : Real.sin x ≤ x := Real.sin_le hx0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
      rw [abs_of_nonpos hx0] at hx_abs
      have h1 := hlow (-x) hnx0 (by linarith)
      have h2 : Real.sin (-x) ≤ -x := Real.sin_le hnx0
      rw [Real.sin_neg] at h1 h2
      rw [abs_of_nonpos (by linarith)]; linarith
  have hsin : |Real.sin ((1 / 8 : ℝ) * y 1)| ≤ 1 := Real.abs_sin_le_one _
  have hc0 : |childA_wIn τ s ε_t1 sgn y 0| ≤ 33 / 128 := by
    rw [childA_wIn_apply0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)| ≤ 1 := by
      split_ifs <;> simpa [abs_neg] using hsin
    have h2 : |τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1))| ≤
        |τ| + |ε_t1| * |if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)| := by
      have habs := abs_add_le τ (ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)))
      rwa [abs_mul] at habs
    rw [abs_of_pos hε1] at h2
    nlinarith
  have hc1 : |childA_wIn τ s ε_t1 sgn y 1| ≤ 53 / 64 := by
    rw [childA_wIn_apply1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 := abs_add_le s ((1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0))
    linarith
  have hsq : ‖childA_wIn τ s ε_t1 sgn y‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have h0sq : |childA_wIn τ s ε_t1 sgn y 0| ^ 2 ≤ (33 / 128 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have h1sq : |childA_wIn τ s ε_t1 sgn y 1| ^ 2 ≤ (53 / 64 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hc1 2
    nlinarith
  nlinarith [norm_nonneg (childA_wIn τ s ε_t1 sgn y)]

lemma contDiff_childA_wIn (τ s ε_t1 : ℝ) (sgn : Bool) :
    ContDiff ℝ ∞ (childA_wIn τ s ε_t1 sgn) := by
  have hEq : childA_wIn τ s ε_t1 sgn = fun y : Euc 2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => 8 * (τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1)
            else -Real.sin ((1 / 8 : ℝ) * y 1)))
        | ⟨1, _⟩ => 8 * (s + ((1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0)))) := by
    funext y; ext i; fin_cases i
    · exact childA_wIn_apply0 τ s ε_t1 sgn y
    · exact childA_wIn_apply1 τ s ε_t1 sgn y
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · have hsin1 : ContDiff ℝ ∞ (fun y : Euc 2 => Real.sin ((1 / 8 : ℝ) * y 1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    cases sgn
    · simpa using contDiff_const.mul (contDiff_const.add (contDiff_const.mul hsin1))
    · simpa using contDiff_const.mul (contDiff_const.add (contDiff_const.mul hsin1.neg))
  · have hy0 : ContDiff ℝ ∞ (fun y : Euc 2 => (1 / 8 : ℝ) * y 0) :=
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    exact contDiff_const.mul (contDiff_const.add (hy0.sub (contDiff_const.mul (Real.contDiff_sin.comp hy0))))

lemma childA_wIn_bij_fderiv {τ s ε_t1 : ℝ} (hε1 : 0 < ε_t1) (sgn : Bool)
    {y : Euc 2} (hy : ‖y‖ < 4) :
    Function.Bijective (fderiv ℝ (childA_wIn τ s ε_t1 sgn) y) := by
  set c0 : ℝ := if !sgn then ε_t1 * Real.cos ((1 / 8 : ℝ) * y 1) else -(ε_t1 * Real.cos ((1 / 8 : ℝ) * y 1))
  set c1 : ℝ := 1 - (1 / 2 : ℝ) * Real.cos ((1 / 8 : ℝ) * y 0)
  have hc0_ne : c0 ≠ 0 := by
    have hy1 : |y 1| < 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y (1 : Fin 2)).trans_lt hy
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * y 1) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hy1).1, Real.two_le_pi],
        by linarith [(abs_lt.mp hy1).2, Real.two_le_pi]⟩
    dsimp only [c0]; split_ifs <;> nlinarith
  have hc1_ne : c1 ≠ 0 := by
    dsimp only [c1]; linarith [Real.cos_le_one ((1 / 8 : ℝ) * y 0)]
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => c0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | ⟨1, _⟩ => c1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hfd : HasFDerivAt (childA_wIn τ s ε_t1 sgn) L y := by
    have hEq : childA_wIn τ s ε_t1 sgn = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        fun u : Euc 2 => fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => 8 * (τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * u 1)
              else -Real.sin ((1 / 8 : ℝ) * u 1)))
          | ⟨1, _⟩ => 8 * (s + ((1 / 8 : ℝ) * u 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * u 0))) := by
      funext u; ext i; fin_cases i
      · exact childA_wIn_apply0 τ s ε_t1 sgn u
      · exact childA_wIn_apply1 τ s ε_t1 sgn u
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp y
      (hasFDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have hp1 : HasFDerivAt (fun u : Euc 2 => (1 / 8 : ℝ) * u 1)
          ((1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (1 / 8 : ℝ)
      have hsin := (Real.hasDerivAt_sin ((1 / 8 : ℝ) * y 1)).comp_hasFDerivAt y hp1
      cases sgn
      · dsimp only [Bool.not_false, ↓reduceIte]
        have h1 := (((hsin.const_mul ε_t1).const_add τ).const_mul 8)
        convert h1 using 1
        · funext u; rfl
        · ext v; simp [c0]; ring
      · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have h1 := (((hsin.neg.const_mul ε_t1).const_add τ).const_mul 8)
        convert h1 using 1
        · funext u; rfl
        · ext v; simp [c0]; ring
    · have hp0 : HasFDerivAt (fun u : Euc 2 => (1 / 8 : ℝ) * u 0)
          ((1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (1 / 8 : ℝ)
      have hsin := (Real.hasDerivAt_sin ((1 / 8 : ℝ) * y 0)).comp_hasFDerivAt y hp0
      have h1 := (((hp0.sub (hsin.const_mul (1 / 2 : ℝ))).const_add s).const_mul 8)
      convert h1 using 1
      · funext u; rfl
      · ext v; simp [c1]; ring
  rw [hfd.fderiv]
  have hinj : Function.Injective L := fun v₁ v₂ h => by
    have h0 := congrArg (fun w : Euc 2 => w 0) h
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change c0 * v₁ 1 = c0 * v₂ 1 at h0
    change c1 * v₁ 0 = c1 * v₂ 0 at h1
    ext i; fin_cases i
    · exact mul_left_cancel₀ hc1_ne h1
    · exact mul_left_cancel₀ hc0_ne h0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Open domain `{1/2 < ‖x‖ < 3/2, ‖w‖ < 2}` of the polar outward collar diffeomorphism
`childA_polarOut isB`. -/
def childA_polarOutDom : Set Euc4 :=
  {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 3 / 2 ∧ ‖euc4SndCLM z‖ < 2}

lemma isOpen_childA_polarOutDom : IsOpen childA_polarOutDom :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))

/-- Polar outward collar map `childA_polarOut isB (x, w) = s2bCollarOutPt (!isB) (‖x‖⁻¹ • x) w (‖x‖ - 1)`.
At `‖x‖ = 1` it agrees with `s2bCollarOutPt (!isB) x w 0 = torusBasisB/AMap`. -/
def childA_polarOut (isB : Bool) (z : Euc4) : Euc4 :=
  s2bCollarOutPt (!isB) (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) (euc4SndCLM z) (‖euc4FstCLM z‖ - 1)

/-- Explicit `C^∞` left-inverse of `childA_polarOut isB` on its image in `torusThickOpenDom`. -/
def childA_polarOutInv (isB : Bool) (p : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (‖torusThickInvV p‖ • (if !isB then torusThickInvPhi p else torusThickInvTheta p),
     WithLp.toLp 2
       ![8 * Real.arcsin (-((if !isB then torusThickInvTheta p else torusThickInvPhi p) 1)),
         8 * Real.arcsin (if !isB then -((‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)
           else (‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)])

lemma contDiffOn_childA_polarOut (isB : Bool) :
    ContDiffOn ℝ ∞ (childA_polarOut isB) childA_polarOutDom := by
  have hx_ne : ∀ z ∈ childA_polarOutDom, euc4FstCLM z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (by linarith [hz.1])
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) childA_polarOutDom := fun z hz =>
    ((childA_contDiffAt_norm_euc2 (hx_ne z hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hinv : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) childA_polarOutDom :=
    (hnorm.inv fun z hz => by linarith [hz.1]).smul euc4FstCLM.contDiff.contDiffOn
  have hEq : childA_polarOut isB =
      (fun p : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt (!isB) p.1.1 p.1.2 p.2) ∘
        (fun z : Euc4 => ((‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z), ‖euc4FstCLM z‖ - 1)) := rfl
  rw [hEq]
  exact (s2b_contDiff_collarOutPt (!isB)).comp_contDiffOn
    ((hinv.prodMk euc4SndCLM.contDiff.contDiffOn).prodMk (hnorm.sub contDiffOn_const))

/-- Open domain of `childA_polarOutInv isB` inside `torusThickOpenDom`. -/
def childA_polarOutImgDom (isB : Bool) : Set Euc4 :=
  torusThickOpenDom ∩
    {p : Euc4 | 1 / 2 < ‖torusThickInvV p‖ ∧
      |(if !isB then torusThickInvTheta p else torusThickInvPhi p) 1| < 1 ∧
      |(‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1| < 1}

lemma isOpen_childA_polarOutImgDom (isB : Bool) : IsOpen (childA_polarOutImgDom isB) := by
  have hInv_c := contDiffOn_torusThickInv.continuousOn
  have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom := continuous_fst.comp_continuousOn hInv_c
  have hφ_c : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hInv_c
  have hv_c : ContinuousOn torusThickInvV torusThickOpenDom :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hInv_c
  have hU1 : IsOpen (torusThickOpenDom ∩ {p | 1 / 2 < ‖torusThickInvV p‖}) :=
    hv_c.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_lt continuous_const continuous_id)
  have hα_c : ContinuousOn (fun p => (if !isB then torusThickInvTheta p else torusThickInvPhi p) 1)
      torusThickOpenDom := by
    cases isB
    · change ContinuousOn (fun p => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (torusThickInvTheta p)) torusThickOpenDom
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hθ_c
    · change ContinuousOn (fun p => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (torusThickInvPhi p)) torusThickOpenDom
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hφ_c
  have hU2 : IsOpen (torusThickOpenDom ∩ {p | |(if !isB then torusThickInvTheta p else torusThickInvPhi p) 1| < 1}) :=
    hα_c.abs.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_lt continuous_id continuous_const)
  have huv_c : ContinuousOn (fun p => (‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)
      (torusThickOpenDom ∩ {p | 1 / 2 < ‖torusThickInvV p‖}) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (((hv_c.mono inter_subset_left).norm.inv₀ fun p hp => by
          have h : 1 / 2 < ‖torusThickInvV p‖ := hp.2; linarith).smul
        (hv_c.mono inter_subset_left))
  have hU3 : IsOpen ((torusThickOpenDom ∩ {p | 1 / 2 < ‖torusThickInvV p‖}) ∩
      {p | |(‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1| < 1}) :=
    huv_c.abs.isOpen_inter_preimage hU1 (isOpen_lt continuous_id continuous_const)
  have hEq : childA_polarOutImgDom isB =
      ((torusThickOpenDom ∩ {p | 1 / 2 < ‖torusThickInvV p‖}) ∩
        {p | |(‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1| < 1}) ∩
      (torusThickOpenDom ∩ {p | |(if !isB then torusThickInvTheta p else torusThickInvPhi p) 1| < 1}) := by
    ext p; simp [childA_polarOutImgDom]; tauto
  rw [hEq]; exact hU3.inter hU2

lemma contDiffOn_childA_polarOutInv (isB : Bool) :
    ContDiffOn ℝ ∞ (childA_polarOutInv isB) (childA_polarOutImgDom isB) := by
  have hsub : childA_polarOutImgDom isB ⊆ torusThickOpenDom := inter_subset_left
  have hInv := contDiffOn_torusThickInv.mono hsub
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta (childA_polarOutImgDom isB) :=
    contDiff_fst.comp_contDiffOn hInv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi (childA_polarOutImgDom isB) :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hInv
  have hv : ContDiffOn ℝ ∞ torusThickInvV (childA_polarOutImgDom isB) :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hInv
  have hv_ne : ∀ p ∈ childA_polarOutImgDom isB, torusThickInvV p ≠ 0 := fun p hp =>
    norm_pos_iff.mp (by linarith [hp.2.1])
  have hrv : ContDiffOn ℝ ∞ (fun p => ‖torusThickInvV p‖) (childA_polarOutImgDom isB) := fun p hp =>
    ((childA_contDiffAt_norm_euc2 (hv_ne p hp)).comp p
      (hv.contDiffAt ((isOpen_childA_polarOutImgDom isB).mem_nhds hp))).contDiffWithinAt
  have huv : ContDiffOn ℝ ∞ (fun p => ‖torusThickInvV p‖⁻¹ • torusThickInvV p) (childA_polarOutImgDom isB) :=
    (hrv.inv fun p hp => by linarith [hp.2.1]).smul hv
  have hθo : ContDiffOn ℝ ∞ (fun p => if !isB then torusThickInvPhi p else torusThickInvTheta p)
      (childA_polarOutImgDom isB) := by cases isB <;> simpa using (by first | exact hφ | exact hθ)
  have hα : ContDiffOn ℝ ∞ (fun p => if !isB then torusThickInvTheta p else torusThickInvPhi p)
      (childA_polarOutImgDom isB) := by cases isB <;> simpa using (by first | exact hθ | exact hφ)
  have harc_at : ∀ {t : ℝ}, |t| < 1 → ContDiffAt ℝ ∞ Real.arcsin t := fun {t} ht =>
    (Real.contDiffAt_arcsin (by linarith [(abs_lt.mp ht).1]) (by linarith [(abs_lt.mp ht).2]))
  have hw0 : ContDiffOn ℝ ∞ (fun p => 8 * Real.arcsin (-((if !isB then torusThickInvTheta p else torusThickInvPhi p) 1)))
      (childA_polarOutImgDom isB) := by
    refine contDiffOn_const.mul fun p hp => ?_
    have hf : ContDiffAt ℝ ∞ (fun q => -((if !isB then torusThickInvTheta q else torusThickInvPhi q) 1)) p :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hα).neg.contDiffAt
        ((isOpen_childA_polarOutImgDom isB).mem_nhds hp))
    exact ((harc_at (by simpa [abs_neg] using hp.2.2.1)).comp p hf).contDiffWithinAt
  have hw1 : ContDiffOn ℝ ∞ (fun p => 8 * Real.arcsin
      (if !isB then -((‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)
       else (‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)) (childA_polarOutImgDom isB) := by
    refine contDiffOn_const.mul fun p hp => ?_
    have hf1 : ContDiffAt ℝ ∞ (fun q => (‖torusThickInvV q‖⁻¹ • torusThickInvV q) 1) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn huv).contDiffAt
        ((isOpen_childA_polarOutImgDom isB).mem_nhds hp)
    cases isB
    · simp only [Bool.not_false, ↓reduceIte]
      change ContDiffWithinAt ℝ ∞
        (Real.arcsin ∘ fun q => -((‖torusThickInvV q‖⁻¹ • torusThickInvV q) 1))
        (childA_polarOutImgDom false) p
      exact ((harc_at (by rw [abs_neg]; exact hp.2.2.2)).comp p hf1.neg).contDiffWithinAt
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ContDiffWithinAt ℝ ∞
        (Real.arcsin ∘ fun q => (‖torusThickInvV q‖⁻¹ • torusThickInvV q) 1)
        (childA_polarOutImgDom true) p
      exact ((harc_at hp.2.2.2).comp p hf1).contDiffWithinAt
  have hpi : ContDiffOn ℝ ∞ (fun p : Euc4 => WithLp.toLp 2
      ![8 * Real.arcsin (-((if !isB then torusThickInvTheta p else torusThickInvPhi p) 1)),
        8 * Real.arcsin (if !isB then -((‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)
          else (‖torusThickInvV p‖⁻¹ • torusThickInvV p) 1)]) (childA_polarOutImgDom isB) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact hw0
    · exact hw1
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hrv.smul hθo).prodMk hpi)

lemma childA_polarOut_leftInv (isB : Bool) {z : Euc4} (hz : z ∈ childA_polarOutDom) :
    childA_polarOut isB z ∈ childA_polarOutImgDom isB ∧
    childA_polarOutInv isB (childA_polarOut isB z) = z := by
  set x := euc4FstCLM z
  set w := euc4SndCLM z
  have hx0 : 0 < ‖x‖ := by linarith [hz.1]
  have hθ_n : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, inv_mul_cancel₀ hx0.ne']
  have ha_n : ‖rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hw0 : |w 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans_lt hz.2.2
  have hw1 : |w 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans_lt hz.2.2
  have ht0_lt : |(1 / 8 : ℝ) * w 0| < 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have ht1_lt : |(1 / 8 : ℝ) * w 1| < 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hsin0_lt : |Real.sin ((1 / 8 : ℝ) * w 0)| < 1 :=
    (Real.abs_sin_le_abs).trans_lt (ht0_lt.trans (by norm_num))
  have hsin1_lt : |Real.sin ((1 / 8 : ℝ) * w 1)| < 1 :=
    (Real.abs_sin_le_abs).trans_lt (ht1_lt.trans (by norm_num))
  have harc0 : Real.arcsin (Real.sin ((1 / 8 : ℝ) * w 0)) = (1 / 8 : ℝ) * w 0 :=
    Real.arcsin_sin (by linarith [(abs_lt.mp ht0_lt).1, Real.two_le_pi])
      (by linarith [(abs_lt.mp ht0_lt).2, Real.two_le_pi])
  have harc1 : Real.arcsin (Real.sin ((1 / 8 : ℝ) * w 1)) = (1 / 8 : ℝ) * w 1 :=
    Real.arcsin_sin (by linarith [(abs_lt.mp ht1_lt).1, Real.two_le_pi])
      (by linarith [(abs_lt.mp ht1_lt).2, Real.two_le_pi])
  have h1x : 1 + (‖x‖ - 1) = ‖x‖ := by ring
  have hbase_v : ∀ u : Euc 2, ‖u‖ = 1 →
      |(‖x‖ • u) 0| < 2 ∧ |(‖x‖ • u) 1| < 2 ∧ ‖‖x‖ • u‖ = ‖x‖ := fun u hu => by
    have hn : ‖‖x‖ • u‖ = ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hx0.le, hu, mul_one]
    exact ⟨((Real.norm_eq_abs ((‖x‖ • u) 0) ▸ PiLp.norm_apply_le (‖x‖ • u) (0 : Fin 2)).trans_eq hn).trans_lt (by linarith [hz.2.1]),
           ((Real.norm_eq_abs ((‖x‖ • u) 1) ▸ PiLp.norm_apply_le (‖x‖ • u) (1 : Fin 2)).trans_eq hn).trans_lt (by linarith [hz.2.1]), hn⟩
  cases isB
  · have hv_n : ‖rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    obtain ⟨hv0, hv1, hvn⟩ := hbase_v _ hv_n
    have hEq_out : childA_polarOut false z =
        torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) (‖x‖⁻¹ • x)
          (‖x‖ • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0) := by
      unfold childA_polarOut s2bCollarOutPt
      simp only [Bool.not_false, ↓reduceIte]
      change torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) (‖x‖⁻¹ • x)
        ((1 + (‖x‖ - 1)) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0) = _
      rw [h1x]
    obtain ⟨hTh, hPh, hV, hDom⟩ := torusThickInv_leftInverse_open ha_n hθ_n hv0 hv1
    rw [hEq_out]
    refine ⟨⟨hDom, ?_, ?_, ?_⟩, ?_⟩
    · rw [hV, hvn]; exact hz.1
    · simp only [Bool.not_false, ↓reduceIte]
      rw [hTh, rotAngle2D_torusAntiE0]
      change |-Real.sin ((1 / 8 : ℝ) * w 0)| < 1
      rw [abs_neg]; exact hsin0_lt
    · rw [hV, hvn, smul_smul, inv_mul_cancel₀ hx0.ne', one_smul, rotAngle2D_torusAntiE0]
      change |-Real.sin ((1 / 8 : ℝ) * w 1)| < 1
      rw [abs_neg]; exact hsin1_lt
    · unfold childA_polarOutInv
      simp only [Bool.not_false, ↓reduceIte]
      rw [hTh, hPh, hV, hvn, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul,
        smul_smul, inv_mul_cancel₀ hx0.ne', one_smul]
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
      have hw_eq : (WithLp.toLp 2
          ![8 * Real.arcsin (-((WithLp.toLp 2 ![-Real.cos ((1 / 8 : ℝ) * w 0), -Real.sin ((1 / 8 : ℝ) * w 0)] : Euc 2) 1)),
            8 * Real.arcsin (-((WithLp.toLp 2 ![-Real.cos ((1 / 8 : ℝ) * w 1), -Real.sin ((1 / 8 : ℝ) * w 1)] : Euc 2) 1))] : Euc 2) = w := by
        ext i; fin_cases i
        · change 8 * Real.arcsin (-(-Real.sin ((1 / 8 : ℝ) * w 0))) = w 0
          rw [neg_neg, harc0]; ring
        · change 8 * Real.arcsin (-(-Real.sin ((1 / 8 : ℝ) * w 1))) = w 1
          rw [neg_neg, harc1]; ring
      rw [hw_eq]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · have hv_n : ‖rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    obtain ⟨hv0, hv1, hvn⟩ := hbase_v _ hv_n
    have hEq_out : childA_polarOut true z =
        torusThickMap (‖x‖⁻¹ • x) (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0)
          (‖x‖ • rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0) := by
      unfold childA_polarOut s2bCollarOutPt
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change torusThickMap (‖x‖⁻¹ • x) (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0)
        ((1 + (‖x‖ - 1)) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0) = _
      rw [h1x]
    obtain ⟨hTh, hPh, hV, hDom⟩ := torusThickInv_leftInverse_open hθ_n ha_n hv0 hv1
    rw [hEq_out]
    refine ⟨⟨hDom, ?_, ?_, ?_⟩, ?_⟩
    · rw [hV, hvn]; exact hz.1
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hPh, rotAngle2D_torusAntiE0]
      change |-Real.sin ((1 / 8 : ℝ) * w 0)| < 1
      rw [abs_neg]; exact hsin0_lt
    · rw [hV, hvn, smul_smul, inv_mul_cancel₀ hx0.ne', one_smul, rotAngle2D_torusBaseE0]
      change |Real.sin ((1 / 8 : ℝ) * w 1)| < 1
      exact hsin1_lt
    · unfold childA_polarOutInv
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hTh, hPh, hV, hvn, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul,
        smul_smul, inv_mul_cancel₀ hx0.ne', one_smul]
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
      have hw_eq : (WithLp.toLp 2
          ![8 * Real.arcsin (-((WithLp.toLp 2 ![-Real.cos ((1 / 8 : ℝ) * w 0), -Real.sin ((1 / 8 : ℝ) * w 0)] : Euc 2) 1)),
            8 * Real.arcsin ((WithLp.toLp 2 ![Real.cos ((1 / 8 : ℝ) * w 1), Real.sin ((1 / 8 : ℝ) * w 1)] : Euc 2) 1)] : Euc 2) = w := by
        ext i; fin_cases i
        · change 8 * Real.arcsin (-(-Real.sin ((1 / 8 : ℝ) * w 0))) = w 0
          rw [neg_neg, harc0]; ring
        · change 8 * Real.arcsin (Real.sin ((1 / 8 : ℝ) * w 1)) = w 1
          rw [harc1]; ring
      rw [hw_eq]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma childA_polarOut_bij_fderiv (isB : Bool) {z : Euc4} (hz : z ∈ childA_polarOutDom) :
    Function.Bijective (fderiv ℝ (childA_polarOut isB) z) := by
  have h1 : DifferentiableAt ℝ (childA_polarOut isB) z :=
    ((contDiffOn_childA_polarOut isB).contDiffAt (isOpen_childA_polarOutDom.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (childA_polarOutInv isB) (childA_polarOut isB z) :=
    ((contDiffOn_childA_polarOutInv isB).contDiffAt
      ((isOpen_childA_polarOutImgDom isB).mem_nhds (childA_polarOut_leftInv isB hz).1)).differentiableAt (by simp)
  have hev : (childA_polarOutInv isB ∘ childA_polarOut isB) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_childA_polarOutDom.mem_nhds hz] with w hw
    exact (childA_polarOut_leftInv isB hw).2
  have hcomp : (fderiv ℝ (childA_polarOutInv isB) (childA_polarOut isB z)).comp
      (fderiv ℝ (childA_polarOut isB) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (childA_polarOut isB) z) := fun v₁ v₂ h => by
    have h₁ := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h₂ := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    calc v₁ = fderiv ℝ (childA_polarOutInv isB) (childA_polarOut isB z) (fderiv ℝ (childA_polarOut isB) z v₁) := by
          simpa using h₁.symm
      _ = fderiv ℝ (childA_polarOutInv isB) (childA_polarOut isB z) (fderiv ℝ (childA_polarOut isB) z v₂) := by rw [h]
      _ = v₂ := by simpa using h₂
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma childA_polarOut_norm_torusThickInvV (isB : Bool) {z : Euc4} (hz : z ∈ childA_polarOutDom) :
    ‖torusThickInvV (childA_polarOut isB z)‖ = ‖euc4FstCLM z‖ := by
  have h1 := (childA_polarOut_leftInv isB hz).2
  have hfst := congrArg (fun q : Euc4 => ‖euc4FstCLM q‖) h1
  unfold childA_polarOutInv at hfst
  dsimp only at hfst
  have hθ_n : ‖if !isB then torusThickInvPhi (childA_polarOut isB z)
      else torusThickInvTheta (childA_polarOut isB z)‖ = 1 := by
    have hDom : childA_polarOut isB z ∈ torusThickOpenDom := (childA_polarOut_leftInv isB hz).1.1
    cases isB
    · simp only [Bool.not_false, ↓reduceIte]; unfold torusThickInvPhi
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hDom.2.2.1]),
        inv_mul_cancel₀ (by linarith [hDom.2.2.1])]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; unfold torusThickInvTheta
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hDom.1]),
        inv_mul_cancel₀ (by linarith [hDom.1])]
  have hfst_simp : ∀ a b : Euc 2, euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := fun a b => by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hfst_simp, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hθ_n, mul_one] at hfst
  exact hfst

end ChildABasisAAndPolarOut

/-! ## Section 3: Master Collar-Entry Immersion (`childA_entryMap`, `childA_exists_collar_entry`) -/

section ChildACollarEntryImmersion

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pre-composition map sending `(x, y)` (`r = ‖x‖`) into `childA_polarOutDom`:
`Ψ_pre(x, y) = ((1 + childA_tProf ε_s ε_t0 ‖x‖ y) • rotAngle2D φ (-‖x‖⁻¹ • x), childA_wIn τ s ε_t1 sgn y)`. -/
def childA_prePolar (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    ((1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)) •
      rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
     childA_wIn τ s ε_t1 sgn (euc4SndCLM z))

/-- Open entry annulus `{7/8 < ‖x‖ < 17/16, ‖y‖ < 9/8}` in `Euc4` containing `{29/32 ≤ ‖x‖ ≤ 1, ‖y‖ ≤ 1}`. -/
def childA_entryAnnulus : Set Euc4 :=
  {z : Euc4 | 7 / 8 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 17 / 16 ∧ ‖euc4SndCLM z‖ < 9 / 8}

lemma isOpen_childA_entryAnnulus : IsOpen childA_entryAnnulus :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))

private lemma childA_contDiff_rotAngle2D (φ : ℝ) :
    ContDiff ℝ ∞ (fun u : Euc 2 => rotAngle2D φ u) := by
  have hEq : (fun u : Euc 2 => rotAngle2D φ u) = fun u =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos φ * u 0 - Real.sin φ * u 1
        | ⟨1, _⟩ => Real.sin φ * u 0 + Real.cos φ * u 1) := by
    funext u; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

lemma contDiffOn_childA_prePolar (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) childA_entryAnnulus := by
  have hx_ne : ∀ z ∈ childA_entryAnnulus, euc4FstCLM z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (by linarith [hz.1])
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) childA_entryAnnulus := fun z hz =>
    ((childA_contDiffAt_norm_euc2 (hx_ne z hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hunit : ContDiffOn ℝ ∞ (fun z : Euc4 => -(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) childA_entryAnnulus :=
    ((hnorm.inv fun z hz => by linarith [hz.1]).smul euc4FstCLM.contDiff.contDiffOn).neg
  have ht0 : ContDiffOn ℝ ∞ ((fun q : ℝ × Euc 2 => childA_tProf ε_s ε_t0 q.1 q.2) ∘
      fun z : Euc4 => (‖euc4FstCLM z‖, euc4SndCLM z)) childA_entryAnnulus :=
    (contDiff_childA_tProf ε_s ε_t0).comp_contDiffOn (hnorm.prodMk euc4SndCLM.contDiff.contDiffOn)
  have ht : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z))
      childA_entryAnnulus :=
    contDiffOn_const.add ht0
  have hrot_u : ContDiffOn ℝ ∞ ((fun u : Euc 2 => rotAngle2D φ u) ∘
      fun z : Euc4 => -(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) childA_entryAnnulus :=
    (childA_contDiff_rotAngle2D φ).comp_contDiffOn hunit
  have hw_u : ContDiffOn ℝ ∞ (childA_wIn τ s ε_t1 sgn ∘ fun z : Euc4 => euc4SndCLM z)
      childA_entryAnnulus :=
    (contDiff_childA_wIn τ s ε_t1 sgn).comp_contDiffOn euc4SndCLM.contDiff.contDiffOn
  have hpair_u : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      ((1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)) •
        rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
       childA_wIn τ s ε_t1 sgn (euc4SndCLM z))) childA_entryAnnulus :=
    (ht.smul hrot_u).prodMk hw_u
  have hEq_pre : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn =
      euc2ProdToEuc4 ∘ fun z : Euc4 =>
        ((1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)) •
          rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
         childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) := rfl
  rw [hEq_pre]
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn hpair_u

/-- Master shell-to-collar entry map in `C_opp`'s `StandardHandle` coordinates:
`childA_entryMap tr isB τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z = (childA_lam c_Lam ‖x‖ • u_p, v_p)`
where `(u_p, v_p) = tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))`. -/
def childA_entryMap
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (childA_lam c_Lam ‖euc4FstCLM z‖ •
        euc4FstCLM (tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))),
     euc4SndCLM (tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))))

/-- Constant-`t` collar map `(θ, y) ↦ tr.H_inv (childA_polarOut isB ((1 + t_c) • rotAngle2D φ (-θ), childA_wIn y))`
matching `childA_entryMap` on `{29/32 ≤ ‖x‖ ≤ 15/16}` up to radial scaling `childA_lam c_Lam ‖x‖`. -/
def childA_flatCollarMap
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s t_c ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  tr.H_inv (childA_polarOut isB (euc2ProdToEuc4
    ((1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
      childA_wIn τ s ε_t1 sgn (euc4SndCLM z))))

omit [SecondCountableTopology M] in
lemma childA_entryMap_eq_flat_on_inner
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) {z : Euc4}
    (hr : ‖euc4FstCLM z‖ ≤ 15 / 16) :
    childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
      let p := childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z
      euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM p, euc4SndCLM p) := by
  unfold childA_entryMap childA_flatCollarMap childA_prePolar
  rw [childA_tProf_const hr]

lemma childA_prePolar_at_attaching (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn (handleToEuc4 p.1) =
      euc2ProdToEuc4 ((1 + childA_t0 ε_s ε_t0 p.1.2.1) • rotAngle2D φ (-p.1.1.1),
        childA_wIn τ s ε_t1 sgn p.1.2.1) := by
  have hx : euc4FstCLM (handleToEuc4 p.1) = p.1.1.1 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hy : euc4SndCLM (handleToEuc4 p.1) = p.1.2.1 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hxn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  unfold childA_prePolar
  rw [hx, hy, hxn, inv_one, one_smul, childA_tProf_at_one]

lemma childA_polarOut_prePolar_at_attaching
    (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    (_hεs : 0 < ε_s) (hεt0 : 0 < ε_t0) (hεt0_le : ε_t0 ≤ ε_s / 16) (p : attachingRegion) :
    childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn (handleToEuc4 p.1)) =
      s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) := by
  rw [childA_prePolar_at_attaching, childA_shellPinched_at_basisA_eq_collarOutPt]
  unfold childA_polarOut
  have hfst : euc4FstCLM (euc2ProdToEuc4 ((1 + childA_t0 ε_s ε_t0 p.1.2.1) • rotAngle2D φ (-p.1.1.1),
      childA_wIn τ s ε_t1 sgn p.1.2.1)) = (1 + childA_t0 ε_s ε_t0 p.1.2.1) • rotAngle2D φ (-p.1.1.1) :=
    childA_fst_euc2Prod _ _
  have hsnd : euc4SndCLM (euc2ProdToEuc4 ((1 + childA_t0 ε_s ε_t0 p.1.2.1) • rotAngle2D φ (-p.1.1.1),
      childA_wIn τ s ε_t1 sgn p.1.2.1)) = childA_wIn τ s ε_t1 sgn p.1.2.1 :=
    childA_snd_euc2Prod _ _
  rw [hfst, hsnd]
  have ht0_pos : 0 < 1 + childA_t0 ε_s ε_t0 p.1.2.1 := by
    unfold childA_t0; have := Real.neg_one_le_cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1); nlinarith
  have hrot_n : ‖rotAngle2D φ (-p.1.1.1)‖ = 1 := by
    rw [norm_rotAngle2D, norm_neg, mem_sphere_zero_iff_norm.mp p.2]
  have hnorm : ‖(1 + childA_t0 ε_s ε_t0 p.1.2.1) • rotAngle2D φ (-p.1.1.1)‖ = 1 + childA_t0 ε_s ε_t0 p.1.2.1 := by
    rw [norm_smul, Real.norm_of_nonneg ht0_pos.le, hrot_n, mul_one]
  rw [hnorm, smul_smul, inv_mul_cancel₀ ht0_pos.ne', one_smul, add_sub_cancel_left]

omit [SecondCountableTopology M] in
lemma childA_entryMap_at_attaching
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} (sgn : Bool) (c_Lam : ℝ)
    (hεs : 0 < ε_s) (hεt0 : 0 < ε_t0) (hεt0_le : ε_t0 ≤ ε_s / 16) (p : attachingRegion) :
    childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (handleToEuc4 p.1) =
      tr.H_inv (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p)) := by
  have hx : euc4FstCLM (handleToEuc4 p.1) = p.1.1.1 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hxn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  unfold childA_entryMap
  rw [hx, hxn, childA_lam_eq_one (by norm_num), one_smul,
    childA_polarOut_prePolar_at_attaching isB τ φ s ε_s ε_t0 ε_t1 sgn hεs hεt0 hεt0_le p]
  exact euc2ProdToEuc4_euc4ToEuc2Prod _

/-- Elementary directional derivative of `x ↦ ‖x‖` in `Euc 2`: `fderiv ‖·‖ x v = ⟪x / ‖x‖, v⟫`. -/
private lemma childA_fderiv_norm_euc2 {x : Euc 2} (hx : x ≠ 0) (v : Euc 2) :
    fderiv ℝ (fun u : Euc 2 => ‖u‖) x v = ⟪‖x‖⁻¹ • x, v⟫ := by
  have hsq : HasFDerivAt (fun u : Euc 2 => ‖u‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => (u 0) ^ 2 + (u 1) ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    rw [h1]
    have hd0 := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hd1 := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    convert hd0.add hd1 using 1
    · funext u; rfl
    · ext w
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hn : HasFDerivAt (fun u : Euc 2 => ‖u‖) (fderiv ℝ (fun u : Euc 2 => ‖u‖) x) x :=
    ((childA_contDiffAt_norm_euc2 hx).differentiableAt (by simp)).hasFDerivAt
  have hsq2 : HasFDerivAt (fun u : Euc 2 => ‖u‖ ^ 2)
      ((2 * ‖x‖) • fderiv ℝ (fun u : Euc 2 => ‖u‖) x) x := by
    have hpow := (hasDerivAt_pow 2 ‖x‖).comp_hasFDerivAt x hn
    rw [show ((2 : ℕ) * ‖x‖ ^ (2 - 1) : ℝ) = 2 * ‖x‖ by norm_num] at hpow
    exact hpow
  have heq := hsq.unique hsq2
  have hv := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) heq
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul] at hv
  rw [real_inner_smul_left]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hxn]; linarith

/-- Radial-tangential `fderiv` of `x ↦ r(‖x‖, y) • rotAngle2D φ (-(‖x‖⁻¹ • x))` when `∂r/∂‖x‖` is known. -/
private lemma childA_prePolar_fderiv_fst
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) {z : Euc4} (hz : z ∈ childA_entryAnnulus)
    (v : Euc4) (hv_y : euc4SndCLM v = 0) :
    let x := euc4FstCLM z
    let y := euc4SndCLM z
    let vx := euc4FstCLM v
    let θ := ‖x‖⁻¹ • x
    let ρ := 1 + childA_tProf ε_s ε_t0 ‖x‖ y
    let dρ := deriv (fun r => childA_tProf ε_s ε_t0 r y) ‖x‖
    euc4FstCLM (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) =
      (dρ * ⟪θ, vx⟫) • rotAngle2D φ (-θ) +
        (ρ / ‖x‖) • rotAngle2D φ (-(vx - ⟪θ, vx⟫ • θ)) := by
  intro x y vx θ ρ dρ
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let rotCLM : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos φ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
            Real.sin φ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | ⟨1, _⟩ => Real.sin φ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            Real.cos φ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hrot_eq : ∀ u : Euc 2, rotAngle2D φ u = rotCLM u := fun u => by
    ext i; fin_cases i <;> simp [rotAngle2D, rotCLM]
  have hf_eq : (fun w : Euc4 => euc4FstCLM (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn w)) =
      fun w => (1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM w‖ (euc4SndCLM w)) •
        rotCLM (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w)) := by
    funext w; unfold childA_prePolar
    rw [childA_fst_euc2Prod, hrot_eq]
  have hd_norm : HasFDerivAt (fun w : Euc4 => ‖euc4FstCLM w‖)
      ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM) z :=
    (((childA_contDiffAt_norm_euc2 hx_ne).differentiableAt (by simp)).hasFDerivAt).comp z euc4FstCLM.hasFDerivAt
  have hd_inv : HasFDerivAt (fun w : Euc4 => ‖euc4FstCLM w‖⁻¹)
      ((-(‖x‖ ^ 2)⁻¹) • ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM)) z :=
    (hasDerivAt_inv hx_pos.ne').comp_hasFDerivAt z hd_norm
  have hd_unit : HasFDerivAt (fun w : Euc4 => -(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))
      (-(((‖x‖⁻¹ : ℝ) • euc4FstCLM) +
        ((-(‖x‖ ^ 2)⁻¹) • ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM)).smulRight x)) z := by
    have hs := hd_inv.smul euc4FstCLM.hasFDerivAt
    convert hs.neg using 1
  have hd_rot := rotCLM.hasFDerivAt.comp z hd_unit
  have hd_t : HasFDerivAt (fun w : Euc4 => 1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM w‖ (euc4SndCLM w))
      ((fderiv ℝ (fun q : ℝ × Euc 2 => childA_tProf ε_s ε_t0 q.1 q.2) (‖x‖, y)).comp
        (((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM).prod euc4SndCLM)) z := by
    have h1 := ((contDiff_childA_tProf ε_s ε_t0).differentiable (by simp) (‖x‖, y)).hasFDerivAt.comp z
      (hd_norm.prodMk euc4SndCLM.hasFDerivAt)
    exact h1.const_add (1 : ℝ)
  have hd_prod := hd_t.smul hd_rot
  have hd_lhs : HasFDerivAt (fun w : Euc4 => euc4FstCLM (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn w))
      (euc4FstCLM.comp (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z)) z :=
    euc4FstCLM.hasFDerivAt.comp z
      (((contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
        (isOpen_childA_entryAnnulus.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  rw [hf_eq] at hd_lhs
  have hEq_fd := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (hd_lhs.unique hd_prod)
  have hdt_v : fderiv ℝ (fun q : ℝ × Euc 2 => childA_tProf ε_s ε_t0 q.1 q.2) (‖x‖, y)
      (fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx, 0) = dρ * ⟪θ, vx⟫ := by
    have hline : HasDerivAt (fun r : ℝ => childA_tProf ε_s ε_t0 r y)
        (fderiv ℝ (fun q : ℝ × Euc 2 => childA_tProf ε_s ε_t0 q.1 q.2) (‖x‖, y) (1, 0)) ‖x‖ := by
      have h1 := ((contDiff_childA_tProf ε_s ε_t0).differentiable (by simp) (‖x‖, y)).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => (r, y)) (1, (0 : Euc 2)) ‖x‖ :=
        (hasDerivAt_id ‖x‖).prodMk (hasDerivAt_const ‖x‖ y)
      exact h1.comp_hasDerivAt ‖x‖ h2
    have hsm : ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx : ℝ), (0 : Euc 2)) =
        (fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx) • ((1 : ℝ), (0 : Euc 2)) := by
      ext <;> simp
    rw [hsm, map_smul, smul_eq_mul, ← hline.deriv, childA_fderiv_norm_euc2 hx_ne vx]
    ring
  have hu_v : -(‖x‖⁻¹ • vx + (-(‖x‖ ^ 2)⁻¹ * (fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx)) • x) =
      (‖x‖⁻¹ : ℝ) • (-(vx - ⟪θ, vx⟫ • θ)) := by
    rw [childA_fderiv_norm_euc2 hx_ne vx]
    dsimp only [θ]
    rw [smul_smul, smul_neg, smul_sub, smul_smul, neg_sub, sub_eq_add_neg, neg_add]
    have hxn : ‖x‖ ≠ 0 := hx_pos.ne'
    have hcoeff : -(‖x‖ ^ 2)⁻¹ * ⟪‖x‖⁻¹ • x, vx⟫ = -(‖x‖⁻¹ * (⟪‖x‖⁻¹ • x, vx⟫ * ‖x‖⁻¹)) := by
      field_simp [hxn]
    rw [hcoeff, neg_smul, neg_neg, add_comm]
  change euc4FstCLM ((fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z) v) =
    ρ • rotCLM (-(‖x‖⁻¹ • vx + (-(‖x‖ ^ 2)⁻¹ * (fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx)) • x)) +
    (fderiv ℝ (fun q : ℝ × Euc 2 => childA_tProf ε_s ε_t0 q.1 q.2) (‖x‖, y)
      (fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx, euc4SndCLM v)) • rotCLM (-θ) at hEq_fd
  rw [hv_y] at hEq_fd
  rw [hEq_fd, hdt_v, hu_v, map_smul, smul_smul, ← hrot_eq, ← hrot_eq, ← div_eq_mul_inv, add_comm]

/-- `fderiv` of `childA_prePolar` is bijective whenever `deriv (childA_tProf · y) ‖x‖ ≠ 0` (in particular
on `{15/16 < ‖x‖ ≤ 1, ‖y‖ ≤ 1}`). -/
lemma childA_prePolar_bij_fderiv {τ φ s ε_s ε_t0 ε_t1 : ℝ} (sgn : Bool)
    (hεs : 0 < ε_s) (hεt0 : 0 < ε_t0) (hεt0_le : ε_t0 ≤ ε_s / 16) (hε1 : 0 < ε_t1)
    {z : Euc4} (hz : z ∈ childA_entryAnnulus) (hr0 : 15 / 16 < ‖euc4FstCLM z‖) (hr1 : ‖euc4FstCLM z‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z) := by
  have hinj : Function.Injective (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z) := by
    intro v₁ v₂ hEq
    suffices h0 : ∀ v : Euc4, fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v = 0 → v = 0 by
      exact sub_eq_zero.mp (h0 (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
    intro v hv
    have hsnd_eq : (fun w : Euc4 => euc4SndCLM (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn w)) =
        childA_wIn τ s ε_t1 sgn ∘ euc4SndCLM := by
      funext w; unfold childA_prePolar; rw [childA_snd_euc2Prod]; rfl
    have hfd_s : euc4SndCLM (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) =
        fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z) (euc4SndCLM v) := by
      have h1 : HasFDerivAt (fun w : Euc4 => euc4SndCLM (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn w))
          (euc4SndCLM.comp (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z)) z :=
        euc4SndCLM.hasFDerivAt.comp z
          (((contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
            (isOpen_childA_entryAnnulus.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (childA_wIn τ s ε_t1 sgn ∘ euc4SndCLM)
          ((fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z)).comp euc4SndCLM) z :=
        ((contDiff_childA_wIn τ s ε_t1 sgn).differentiable (by simp) _).hasFDerivAt.comp z
          euc4SndCLM.hasFDerivAt
      rw [hsnd_eq] at h1
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
    have hvy : euc4SndCLM v = 0 := by
      have h0 : fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z) (euc4SndCLM v) = 0 := by
        rw [← hfd_s, hv, map_zero]
      exact (childA_wIn_bij_fderiv hε1 sgn (by linarith [hz.2.2])).1 (h0.trans (map_zero _).symm)
    have hfst0 := childA_prePolar_fderiv_fst τ φ s ε_s ε_t0 ε_t1 sgn hz v hvy
    rw [hv, map_zero] at hfst0
    set x := euc4FstCLM z
    set vx := euc4FstCLM v
    set θ := ‖x‖⁻¹ • x
    set ρ := 1 + childA_tProf ε_s ε_t0 ‖x‖ (euc4SndCLM z)
    set dρ := deriv (fun r => childA_tProf ε_s ε_t0 r (euc4SndCLM z)) ‖x‖
    have hθ_n : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.1]),
        inv_mul_cancel₀ (by linarith [hz.1])]
    have hrot_inj : ∀ u : Euc 2, rotAngle2D φ u = 0 → u = 0 := fun u hu => by
      have hn : ‖u‖ = 0 := by rw [← norm_rotAngle2D φ u, hu, norm_zero]
      exact norm_eq_zero.mp hn
    have hlin : (dρ * ⟪θ, vx⟫) • (-θ) + (ρ / ‖x‖) • (-(vx - ⟪θ, vx⟫ • θ)) = 0 := by
      apply hrot_inj
      have hlin_rot : rotAngle2D φ ((dρ * ⟪θ, vx⟫) • (-θ) + (ρ / ‖x‖) • (-(vx - ⟪θ, vx⟫ • θ))) =
          (dρ * ⟪θ, vx⟫) • rotAngle2D φ (-θ) + (ρ / ‖x‖) • rotAngle2D φ (-(vx - ⟪θ, vx⟫ • θ)) := by
        ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
      rw [hlin_rot]; exact hfst0.symm
    have horth : ⟪θ, vx - ⟪θ, vx⟫ • θ⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ_n]; ring
    have hinner := congrArg (fun u : Euc 2 => ⟪θ, u⟫) hlin
    simp only [inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
      hθ_n, horth, inner_zero_right, mul_zero, neg_zero, add_zero, one_pow] at hinner
    have hdρ_neg : dρ < 0 := deriv_childA_tProf_r_neg hεt0 hr0 hr1 (euc4SndCLM z)
    have hθv : ⟪θ, vx⟫ = 0 := by nlinarith
    rw [hθv, mul_zero, zero_smul, zero_add, zero_smul, sub_zero] at hlin
    have hρ_pos : 0 < ρ := by
      have hb := childA_tProf_bounds hεs hεt0 hεt0_le hr1 (euc4SndCLM z)
      dsimp only [ρ]; linarith
    have hρx_ne : ρ / ‖x‖ ≠ 0 := div_ne_zero hρ_pos.ne' (by linarith [hz.1])
    have hvx : vx = 0 := by
      have := smul_eq_zero.mp hlin
      rcases this with h1 | h2
      · exact (hρx_ne h1).elim
      · exact neg_eq_zero.mp h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
    change euc2ProdToEuc4 (vx, euc4SndCLM v) = 0
    rw [hvx, hvy]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

omit [SecondCountableTopology M] in
/-- Helper A: Uniform tangential `C^0`/`C^1` proximity of
`q ↦ tr.H_inv (s2bCollarOutPt (!isB) (u / ‖u‖) w t) - (u / ‖u‖, w)` near `t = 0` on
`{‖u‖ = 1, ‖w‖ ≤ 7/8}`. -/
private lemma childA_tangOut_c1_proximity
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {η_c1 : ℝ} (hηc1 : 0 < η_c1) :
    ∃ δ_T : ℝ, 0 < δ_T ∧
      ∀ {t : ℝ} {q : Euc4}, 0 < t → t < δ_T → ‖euc4FstCLM q‖ = 1 → ‖euc4SndCLM q‖ ≤ 7 / 8 →
        ‖tr.H_inv (s2bCollarOutPt (!isB) (euc4FstCLM q) (euc4SndCLM q) t) - q‖ < η_c1 ∧
        ‖fderiv ℝ (fun q' : Euc4 =>
          tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') (euc4SndCLM q') t) -
            euc2ProdToEuc4 (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q', euc4SndCLM q')) q‖ < η_c1 := by
  let Q_base : Set Euc4 :=
    {q : Euc4 | 1 / 2 < ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ < 3 / 2 ∧ ‖euc4SndCLM q‖ < 1}
  have hQbase_open : IsOpen Q_base :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let tangOut : ℝ × Euc4 → Euc4 := fun p =>
    s2bCollarOutPt (!isB) (‖euc4FstCLM p.2‖⁻¹ • euc4FstCLM p.2) (euc4SndCLM p.2) p.1
  have htangOut_cd : ContDiffOn ℝ ∞ tangOut (Set.univ ×ˢ Q_base) := by
    have hq_ne : ∀ p : ℝ × Euc4, p ∈ Set.univ ×ˢ Q_base → euc4FstCLM p.2 ≠ 0 := fun p hp =>
      norm_pos_iff.mp (by linarith [hp.2.1])
    have hnorm : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => ‖euc4FstCLM p.2‖) (Set.univ ×ˢ Q_base) :=
      fun p hp => ((childA_contDiffAt_norm_euc2 (hq_ne p hp)).comp p
        (euc4FstCLM.contDiff.comp contDiff_snd).contDiffAt).contDiffWithinAt
    have hunit : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => ‖euc4FstCLM p.2‖⁻¹ • euc4FstCLM p.2)
        (Set.univ ×ˢ Q_base) :=
      (hnorm.inv fun p hp => by linarith [hp.2.1]).smul (euc4FstCLM.contDiff.comp contDiff_snd).contDiffOn
    have hEq_t : tangOut = (fun q : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt (!isB) q.1.1 q.1.2 q.2) ∘
        (fun p : ℝ × Euc4 => ((‖euc4FstCLM p.2‖⁻¹ • euc4FstCLM p.2, euc4SndCLM p.2), p.1)) := rfl
    rw [hEq_t]
    exact (s2b_contDiff_collarOutPt (!isB)).comp_contDiffOn
      ((hunit.prodMk (euc4SndCLM.contDiff.comp contDiff_snd).contDiffOn).prodMk contDiffOn_fst)
  let U_T : Set (ℝ × Euc4) := (Set.univ ×ˢ Q_base) ∩ tangOut ⁻¹' tr.V_col
  have hUT_open : IsOpen U_T :=
    htangOut_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hQbase_open) tr.hV_open
  let H_tang : ℝ × Euc4 → Euc4 := fun p =>
    tr.H_inv (tangOut p) - euc2ProdToEuc4 (‖euc4FstCLM p.2‖⁻¹ • euc4FstCLM p.2, euc4SndCLM p.2)
  have hHtang_cd : ContDiffOn ℝ ∞ H_tang U_T := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => tr.H_inv (tangOut p)) U_T :=
      tr.hHinv_cd.comp (htangOut_cd.mono inter_subset_left) fun _ hp => hp.2
    have hq_ne : ∀ p ∈ U_T, euc4FstCLM p.2 ≠ 0 := fun p hp => norm_pos_iff.mp (by linarith [hp.1.2.1])
    have hnorm : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => ‖euc4FstCLM p.2‖) U_T := fun p hp =>
      ((childA_contDiffAt_norm_euc2 (hq_ne p hp)).comp p
        (euc4FstCLM.contDiff.comp contDiff_snd).contDiffAt).contDiffWithinAt
    have hunit : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => ‖euc4FstCLM p.2‖⁻¹ • euc4FstCLM p.2) U_T :=
      (hnorm.inv fun p hp => by linarith [hp.1.2.1]).smul (euc4FstCLM.contDiff.comp contDiff_snd).contDiffOn
    exact h1.sub (contDiff_euc2ProdToEuc4.comp_contDiffOn
      (hunit.prodMk (euc4SndCLM.contDiff.comp contDiff_snd).contDiffOn))
  have hHtang_zero : ∀ q ∈ Q_base, (0, q) ∈ U_T ∧ H_tang (0, q) = 0 := fun q hq => by
    have hqn : 0 < ‖euc4FstCLM q‖ := by linarith [hq.1]
    have hu_n : ‖‖euc4FstCLM q‖⁻¹ • euc4FstCLM q‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqn, inv_mul_cancel₀ hqn.ne']
    let z_u : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)
    have hzu_att : z_u ∈ s2bAttachingCompact :=
      ⟨by rw [childA_fst_euc2Prod, hu_n], by rw [childA_snd_euc2Prod]; exact hq.2.2.le⟩
    let p_att : attachingRegion :=
      ⟨(⟨‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, mem_closedBall_zero_iff.mpr hu_n.le⟩,
        ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr hq.2.2.le⟩), mem_sphere_zero_iff_norm.mpr hu_n⟩
    have hEq_out : tangOut (0, q) = if !isB then torusBasisBMap p_att else torusBasisAMap p_att :=
      s2bCollarOutPt_zero (!isB) p_att
    have hmem_V : tangOut (0, q) ∈ tr.V_col := hEq_out ▸ tr.hBdy_sub p_att
    refine ⟨⟨⟨trivial, hq⟩, hmem_V⟩, ?_⟩
    have hHz : tr.H z_u = tangOut (0, q) := by
      rw [hEq_out]; exact tr.hH_att p_att
    dsimp only [H_tang]; rw [← hHz, tr.hH_left z_u (tr.hAtt_sub hzu_att), sub_self]
  let dHtang : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p =>
    (fderiv ℝ H_tang p).comp (ContinuousLinearMap.inr ℝ ℝ Euc4)
  have hdHtang_cont : ContinuousOn dHtang U_T :=
    ((ContinuousLinearMap.compL ℝ Euc4 (ℝ × Euc4) Euc4).flip
      (ContinuousLinearMap.inr ℝ ℝ Euc4)).continuous.comp_continuousOn
      (hHtang_cd.continuousOn_fderiv_of_isOpen hUT_open (by simp))
  have hdHtang_eq : ∀ p ∈ U_T, dHtang p = fderiv ℝ (fun q => H_tang (p.1, q)) p.2 := fun p hp => by
    have hd1 : DifferentiableAt ℝ H_tang p := (hHtang_cd.contDiffAt (hUT_open.mem_nhds hp)).differentiableAt (by simp)
    have hd2 : HasFDerivAt (fun q : Euc4 => (p.1, q)) (ContinuousLinearMap.inr ℝ ℝ Euc4) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
    exact (hd1.hasFDerivAt.comp p.2 hd2).fderiv.symm
  let K_tang : Set Euc4 := {q : Euc4 | ‖euc4FstCLM q‖ = 1 ∧ ‖euc4SndCLM q‖ ≤ 7 / 8}
  have hKtang_cpt : IsCompact K_tang :=
    s2bAttachingCompact_isCompact.of_isClosed_subset
      ((isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      fun q hq => ⟨hq.1, by linarith [hq.2]⟩
  have hK0_cpt : IsCompact (({(0 : ℝ)} : Set ℝ) ×ˢ K_tang) := isCompact_singleton.prod hKtang_cpt
  let U_T_good : Set (ℝ × Euc4) :=
    U_T ∩ {p : ℝ × Euc4 | ‖H_tang p‖ < η_c1 ∧ ‖dHtang p‖ < η_c1}
  have hUTgood_open : IsOpen U_T_good :=
    have h1 := hHtang_cd.continuousOn.norm.isOpen_inter_preimage hUT_open
      (isOpen_lt continuous_id continuous_const)
    have h2 := hdHtang_cont.norm.isOpen_inter_preimage hUT_open
      (isOpen_lt continuous_id continuous_const)
    have hEq : U_T_good = (U_T ∩ {p | ‖H_tang p‖ < η_c1}) ∩ (U_T ∩ {p | ‖dHtang p‖ < η_c1}) := by
      ext p; simp [U_T_good]; tauto
    hEq ▸ h1.inter h2
  have hK0_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ K_tang ⊆ U_T_good := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    have ht0 : t = 0 := ht; subst ht0
    have hqQ : q ∈ Q_base := ⟨by linarith [hq.1], by linarith [hq.1], by linarith [hq.2]⟩
    obtain ⟨h0U, h0val⟩ := hHtang_zero q hqQ
    have hfd0 : dHtang (0, q) = 0 := by
      rw [hdHtang_eq (0, q) h0U]
      have hev : (fun q' : Euc4 => H_tang (0, q')) =ᶠ[𝓝 q] fun _ => (0 : Euc4) := by
        filter_upwards [hQbase_open.mem_nhds hqQ] with q' hq'
        exact (hHtang_zero q' hq').2
      rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨h0U, by rw [h0val, norm_zero]; exact hηc1, by rw [hfd0, norm_zero]; exact hηc1⟩
  obtain ⟨δ_T, hδT0, hδT_sub⟩ := hK0_cpt.exists_thickening_subset_open hUTgood_open hK0_sub
  refine ⟨δ_T, hδT0, fun {t q} ht0 ht_lt hq1 hq2 => ?_⟩
  have hdist_T : dist (t, q) (0, q) < δ_T := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact ht_lt
  have hgood := hδT_sub (Metric.mem_thickening_iff.mpr ⟨(0, q), ⟨rfl, ⟨hq1, hq2⟩⟩, hdist_T⟩)
  refine ⟨?_, ?_⟩
  · have hEq : H_tang (t, q) = tr.H_inv (s2bCollarOutPt (!isB) (euc4FstCLM q) (euc4SndCLM q) t) - q := by
      dsimp only [H_tang, tangOut]
      rw [hq1, inv_one, one_smul]
      have hq_id : euc2ProdToEuc4 (euc4FstCLM q, euc4SndCLM q) = q := euc2ProdToEuc4_euc4ToEuc2Prod q
      rw [hq_id]
    rw [← hEq]; exact hgood.2.1
  · rw [← hdHtang_eq (t, q) hgood.1]; exact hgood.2.2

omit [SecondCountableTopology M] in
/-- Helper B: Bijective 4D `fderiv` of `childA_entryMap` at every `z ∈ K_ent`
(zero `ε_t0 / ε_t1` ratio via the exact `ρ_v` scalar sign identity). -/
private lemma childA_entry_bijective_fderiv
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {τ φ s ε_s ε_t0 ε_t1 c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hcLam0 : 0 < c_Lam) (hcLam_le : c_Lam ≤ 1 / 2)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1)
    (hpre_dom : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z ∈ childA_polarOutDom)
    (hpre_V : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ tr.V_col)
    (hp0_W : tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)) ∈ tr.W_col)
    (hp0_rad : fderiv ℝ (fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1)
      (tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)))
      (euc2ProdToEuc4 (euc4FstCLM (tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))), 0)) < 0) :
    Function.Bijective (fderiv ℝ (childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam) z) := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  let U_H : Set Euc4 := childA_polarOutDom ∩ childA_polarOut isB ⁻¹' tr.V_col
  have hUH_open : IsOpen U_H :=
    (contDiffOn_childA_polarOut isB).continuousOn.isOpen_inter_preimage isOpen_childA_polarOutDom tr.hV_open
  let H_out : Euc4 → Euc4 := fun q => tr.H_inv (childA_polarOut isB q)
  have hHout_cd : ContDiffOn ℝ ∞ H_out U_H :=
    tr.hHinv_cd.comp ((contDiffOn_childA_polarOut isB).mono inter_subset_left) fun _ hq => hq.2
  have hHout_bij : ∀ q ∈ U_H, Function.Bijective (fderiv ℝ H_out q) := fun q hq => by
    have h1 : DifferentiableAt ℝ (childA_polarOut isB) q :=
      ((contDiffOn_childA_polarOut isB).contDiffAt
        (isOpen_childA_polarOutDom.mem_nhds hq.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ tr.H_inv (childA_polarOut isB q) :=
      (tr.hHinv_cd.contDiffAt (tr.hV_open.mem_nhds hq.2)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (tr.H_inv ∘ childA_polarOut isB) q)
    rw [fderiv_comp q h2 h1]
    exact (tr.hHinv_bij _ hq.2).comp (childA_polarOut_bij_fderiv isB hq.1)
  have hz_ann : z ∈ childA_entryAnnulus := ⟨by linarith, by linarith, by linarith⟩
  have hpre_UH : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z ∈ U_H := ⟨hpre_dom, hpre_V⟩
  let E := childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  by_cases hr61 : 61 / 64 < ‖euc4FstCLM z‖
  · have hev : E =ᶠ[𝓝 z] H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn := by
      filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hr61] with w hw
      dsimp only [E, childA_entryMap, H_out, Function.comp_apply]
      rw [childA_lam_eq_one hw.le, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod _
    rw [hev.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z :=
      ((contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
        (isOpen_childA_entryAnnulus.mem_nhds hz_ann)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) :=
      (hHout_cd.contDiffAt (hUH_open.mem_nhds hpre_UH)).differentiableAt (by simp)
    rw [fderiv_comp z hd2 hd1]
    exact (hHout_bij _ hpre_UH).comp
      (childA_prePolar_bij_fderiv sgn hp.hεs0 hp.hεt0_pos hεt0_le hp.hεt1_pos hz_ann (by linarith) hz2)
  · push Not at hr61
    have hr63 : ‖euc4FstCLM z‖ < 63 / 64 := by linarith
    let U_ent : Set Euc4 := childA_entryAnnulus ∩ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn ⁻¹' U_H
    have hUent_open : IsOpen U_ent :=
      (contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).continuousOn.isOpen_inter_preimage
        isOpen_childA_entryAnnulus hUH_open
    have hz_ent : z ∈ U_ent := ⟨hz_ann, hpre_UH⟩
    set x := euc4FstCLM z
    set y := euc4SndCLM z
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    set θ := ‖x‖⁻¹ • x
    have hθ_n : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith),
        inv_mul_cancel₀ (by linarith)]
    set q0 := childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z
    set p0 := H_out q0
    set Lam0 := childA_lam c_Lam ‖x‖
    set dLam0 := deriv (childA_lam c_Lam) ‖x‖
    have hLam0_b := childA_lam_bounds hcLam0 hz1 hz2
    have hLam0_pos : 0 < Lam0 := by dsimp only [Lam0]; linarith
    have hd_pre : DifferentiableAt ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z :=
      ((contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
        (isOpen_childA_entryAnnulus.mem_nhds hz_ann)).differentiableAt (by simp)
    have hd_Hout : DifferentiableAt ℝ H_out q0 :=
      (hHout_cd.contDiffAt (hUH_open.mem_nhds hpre_UH)).differentiableAt (by simp)
    have hd_Hp : DifferentiableAt ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z :=
      hd_Hout.comp z hd_pre
    have hd_norm : HasFDerivAt (fun w : Euc4 => ‖euc4FstCLM w‖)
        ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM) z :=
      (((childA_contDiffAt_norm_euc2 hx_ne).differentiableAt (by simp)).hasFDerivAt).comp z euc4FstCLM.hasFDerivAt
    have hd_lam : HasFDerivAt (fun w : Euc4 => childA_lam c_Lam ‖euc4FstCLM w‖)
        (dLam0 • ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM)) z := by
      have h1 := ((contDiff_childA_lam c_Lam).differentiable (by simp) ‖x‖).hasDerivAt
      change HasFDerivAt (childA_lam c_Lam ∘ fun w : Euc4 => ‖euc4FstCLM w‖) _ z
      exact h1.comp_hasFDerivAt z hd_norm
    have hfst_hd := hd_lam.smul (euc4FstCLM.hasFDerivAt.comp z hd_Hp.hasFDerivAt)
    have hsnd_hd := euc4SndCLM.hasFDerivAt.comp z hd_Hp.hasFDerivAt
    have hd_E : HasFDerivAt E
        (euc2ProdToEuc4CLM.comp
          (((Lam0 • (euc4FstCLM.comp (fderiv ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z))) +
            (dLam0 • ((fderiv ℝ (fun u : Euc 2 => ‖u‖) x).comp euc4FstCLM)).smulRight (euc4FstCLM p0)).prod
            (euc4SndCLM.comp (fderiv ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z)))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hfst_hd.prodMk hsnd_hd)
    let ρ_v : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
    have hρv_cd : ContDiffOn ℝ ∞ ρ_v tr.W_col :=
      (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
        (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
          tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
    have hρv_Hout : ∀ q ∈ U_H, ρ_v (H_out q) = ‖euc4FstCLM q‖ ^ 2 - 1 := fun q hq => by
      dsimp only [ρ_v, H_out]
      rw [tr.hH_right _ hq.2, childA_polarOut_norm_torusThickInvV isB hq.1]
    have hinj : Function.Injective (fderiv ℝ E z) := by
      intro v₁ v₂ hEq
      suffices h0 : ∀ v : Euc4, fderiv ℝ E z v = 0 → v = 0 by
        exact sub_eq_zero.mp (h0 (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
      intro v hv
      set vx := euc4FstCLM v
      set vy := euc4SndCLM v
      have hEv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hd_E.fderiv
      rw [hv] at hEv
      have hfst0 : (dLam0 * ⟪θ, vx⟫) • euc4FstCLM p0 +
          Lam0 • euc4FstCLM (fderiv ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) = 0 := by
        have hf1 := congrArg euc4FstCLM hEv.symm
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          childA_fst_euc2ProdCLM, map_zero] at hf1
        change Lam0 • euc4FstCLM (fderiv ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) +
          (dLam0 * fderiv ℝ (fun u : Euc 2 => ‖u‖) x vx) • euc4FstCLM p0 = 0 at hf1
        rw [childA_fderiv_norm_euc2 hx_ne vx, add_comm] at hf1
        exact hf1
      have hsnd0 : euc4SndCLM (fderiv ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) = 0 := by
        have hs1 := congrArg euc4SndCLM hEv.symm
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          childA_snd_euc2ProdCLM, map_zero] at hs1
        exact hs1
      have hcomb : ((dLam0 / Lam0) * ⟪θ, vx⟫) • euc2ProdToEuc4 (euc4FstCLM p0, 0) +
          fderiv ℝ H_out q0 (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) = 0 := by
        have hcp := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) (fderiv_comp z hd_Hout hd_pre)
        rw [ContinuousLinearMap.comp_apply] at hcp
        rw [← hcp]
        set wH := fderiv ℝ (H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v
        change ((dLam0 / Lam0) * ⟪θ, vx⟫) • euc2ProdToEuc4 (euc4FstCLM p0, 0) + wH = 0
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod wH]
        have hfst' : ((dLam0 / Lam0) * ⟪θ, vx⟫) • euc4FstCLM p0 + euc4FstCLM wH = 0 := by
          have hsc := congrArg (fun u : Euc 2 => Lam0⁻¹ • u) hfst0
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hLam0_pos.ne', one_smul, smul_zero] at hsc
          rw [div_eq_mul_inv]; convert hsc using 2; congr 1; ring
        have hadd : ((dLam0 / Lam0) * ⟪θ, vx⟫) • euc2ProdToEuc4 (euc4FstCLM p0, 0) +
            euc2ProdToEuc4 (euc4FstCLM wH, euc4SndCLM wH) =
            euc2ProdToEuc4 (((dLam0 / Lam0) * ⟪θ, vx⟫) • euc4FstCLM p0 + euc4FstCLM wH, euc4SndCLM wH) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        change ((dLam0 / Lam0) * ⟪θ, vx⟫) • euc2ProdToEuc4 (euc4FstCLM p0, 0) +
          euc2ProdToEuc4 (euc4FstCLM wH, euc4SndCLM wH) = 0
        rw [hadd, hfst', hsnd0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hd_ρv : DifferentiableAt ℝ ρ_v p0 :=
        (hρv_cd.contDiffAt (tr.hW_open.mem_nhds hp0_W)).differentiableAt (by simp)
      let t_pure : ℝ → ℝ := fun r => (ε_s + 2 * ε_t0) + 16 * ε_t0 * childA_gRamp (1 - r)
      have hev_ρ : (ρ_v ∘ H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) =ᶠ[𝓝 z]
          fun w : Euc4 => (1 + t_pure ‖euc4FstCLM w‖) ^ 2 - 1 := by
        filter_upwards [hUent_open.mem_nhds hz_ent,
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hr63] with w hwU hw63
        simp only [Function.comp_apply]
        rw [hρv_Hout _ hwU.2]
        unfold childA_prePolar
        rw [childA_fst_euc2Prod, childA_tProf_indep_y hw63.le]
        have hwn : 0 < ‖euc4FstCLM w‖ := by linarith [hwU.1.1]
        have hrot_n : ‖rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))‖ = 1 := by
          rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn,
            inv_mul_cancel₀ hwn.ne']
        have h1tp : 0 ≤ 1 + t_pure ‖euc4FstCLM w‖ := by
          dsimp only [t_pure]
          nlinarith [hp.hεs0, hp.hεt0_pos, (childA_gRamp_bounds (show 0 ≤ 1 - ‖euc4FstCLM w‖ by linarith)).1]
        rw [norm_smul, Real.norm_of_nonneg h1tp, hrot_n, mul_one]
      have hdt_pure : HasDerivAt (fun r : ℝ => (1 + t_pure r) ^ 2 - 1)
          (2 * (1 + t_pure ‖x‖) * deriv t_pure ‖x‖) ‖x‖ := by
        have hg_d : HasDerivAt t_pure (deriv t_pure ‖x‖) ‖x‖ :=
          ((contDiff_const.add (contDiff_const.mul
            (contDiff_childA_gRamp.comp (contDiff_const.sub contDiff_id)))).differentiable (by simp) ‖x‖).hasDerivAt
        have h1 := ((hasDerivAt_pow 2 (1 + t_pure ‖x‖)).comp ‖x‖ (hg_d.const_add 1)).sub_const 1
        convert h1 using 1
        · funext r; rfl
        · ring
      have hfd_ρ_rhs : fderiv ℝ ρ_v p0 (fderiv ℝ H_out q0 (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v)) =
          2 * (1 + t_pure ‖x‖) * deriv t_pure ‖x‖ * ⟪θ, vx⟫ := by
        have h1 : fderiv ℝ (ρ_v ∘ H_out ∘ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v =
            fderiv ℝ ρ_v p0 (fderiv ℝ H_out q0 (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v)) := by
          rw [fderiv_comp z hd_ρv (hd_Hout.comp z hd_pre), fderiv_comp z hd_Hout hd_pre]
          rfl
        rw [← h1, hev_ρ.fderiv_eq]
        change fderiv ℝ ((fun r : ℝ => (1 + t_pure r) ^ 2 - 1) ∘ fun w : Euc4 => ‖euc4FstCLM w‖) z v = _
        rw [(hdt_pure.comp_hasFDerivAt z hd_norm).fderiv]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [childA_fderiv_norm_euc2 hx_ne vx]
      have hscalar := congrArg (fun w : Euc4 => fderiv ℝ ρ_v p0 w) hcomb
      rw [map_add, map_smul, smul_eq_mul, map_zero, hfd_ρ_rhs] at hscalar
      have hdLam_nn : 0 ≤ dLam0 := deriv_childA_lam_nonneg hcLam0 ‖x‖
      have htp_eq_ev : t_pure =ᶠ[𝓝 ‖x‖] fun r => childA_tProf ε_s ε_t0 r y := by
        filter_upwards [Iio_mem_nhds hr63] with r hr
        exact (childA_tProf_indep_y hr.le y).symm
      have hdt_eq : deriv t_pure ‖x‖ = deriv (fun r => childA_tProf ε_s ε_t0 r y) ‖x‖ := htp_eq_ev.deriv_eq
      have hdt_np : deriv t_pure ‖x‖ ≤ 0 := hdt_eq ▸ deriv_childA_tProf_r_nonpos hp.hεt0_pos hz2 y
      have h1tp_pos : 0 < 1 + t_pure ‖x‖ := by
        dsimp only [t_pure]
        nlinarith [hp.hεs0, hp.hεt0_pos, (childA_gRamp_bounds (show 0 ≤ 1 - ‖x‖ by linarith)).1]
      have hrad_neg : fderiv ℝ ρ_v p0 (euc2ProdToEuc4 (euc4FstCLM p0, 0)) < 0 := hp0_rad
      have hfactor_neg : (dLam0 / Lam0) * fderiv ℝ ρ_v p0 (euc2ProdToEuc4 (euc4FstCLM p0, 0)) +
          2 * (1 + t_pure ‖x‖) * deriv t_pure ‖x‖ < 0 := by
        by_cases hlt61 : ‖x‖ < 61 / 64
        · have hdLam_pos : 0 < dLam0 := deriv_childA_lam_pos hcLam0 hlt61
          have h1 : (dLam0 / Lam0) * fderiv ℝ ρ_v p0 (euc2ProdToEuc4 (euc4FstCLM p0, 0)) < 0 :=
            mul_neg_of_pos_of_neg (div_pos hdLam_pos hLam0_pos) hrad_neg
          nlinarith
        · have hgt15 : 15 / 16 < ‖x‖ := by linarith
          have hdt_neg : deriv t_pure ‖x‖ < 0 := hdt_eq ▸ deriv_childA_tProf_r_neg hp.hεt0_pos hgt15 hz2 y
          have h1 : (dLam0 / Lam0) * fderiv ℝ ρ_v p0 (euc2ProdToEuc4 (euc4FstCLM p0, 0)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdLam_nn hLam0_pos.le) hrad_neg.le
          nlinarith
      have hθv : ⟪θ, vx⟫ = 0 := by
        have hprod : ⟪θ, vx⟫ * ((dLam0 / Lam0) * fderiv ℝ ρ_v p0 (euc2ProdToEuc4 (euc4FstCLM p0, 0)) +
            2 * (1 + t_pure ‖x‖) * deriv t_pure ‖x‖) = 0 := by linarith
        exact (mul_eq_zero.mp hprod).resolve_right hfactor_neg.ne
      rw [hθv, mul_zero, zero_smul, zero_add] at hcomb
      have hpre0 : fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v = 0 :=
        (hHout_bij q0 hpre_UH).1 (hcomb.trans (map_zero _).symm)
      have hsnd_eq : (fun w : Euc4 => euc4SndCLM (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn w)) =
          childA_wIn τ s ε_t1 sgn ∘ euc4SndCLM := by
        funext w; unfold childA_prePolar; rw [childA_snd_euc2Prod]; rfl
      have hfd_s : euc4SndCLM (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z v) =
          fderiv ℝ (childA_wIn τ s ε_t1 sgn) y vy := by
        have h1 : HasFDerivAt (fun w : Euc4 => euc4SndCLM (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn w))
            (euc4SndCLM.comp (fderiv ℝ (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn) z)) z :=
          euc4SndCLM.hasFDerivAt.comp z hd_pre.hasFDerivAt
        have h2 : HasFDerivAt (childA_wIn τ s ε_t1 sgn ∘ euc4SndCLM)
            ((fderiv ℝ (childA_wIn τ s ε_t1 sgn) y).comp euc4SndCLM) z :=
          ((contDiff_childA_wIn τ s ε_t1 sgn).differentiable (by simp) y).hasFDerivAt.comp z
            euc4SndCLM.hasFDerivAt
        rw [hsnd_eq] at h1
        exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
      have hvy0 : vy = 0 := by
        have h0 : fderiv ℝ (childA_wIn τ s ε_t1 sgn) y vy = 0 := by rw [← hfd_s, hpre0, map_zero]
        exact (childA_wIn_bij_fderiv hp.hεt1_pos sgn (by linarith)).1 (h0.trans (map_zero _).symm)
      have hfst_p0 := childA_prePolar_fderiv_fst τ φ s ε_s ε_t0 ε_t1 sgn hz_ann v hvy0
      rw [hpre0, map_zero] at hfst_p0
      change (0 : Euc 2) = (deriv (fun r => childA_tProf ε_s ε_t0 r y) ‖x‖ * ⟪θ, vx⟫) • rotAngle2D φ (-θ) +
        ((1 + childA_tProf ε_s ε_t0 ‖x‖ y) / ‖x‖) • rotAngle2D φ (-(vx - ⟪θ, vx⟫ • θ)) at hfst_p0
      rw [hθv, mul_zero, zero_smul, zero_add, zero_smul, sub_zero] at hfst_p0
      have hρ_pos : 0 < 1 + childA_tProf ε_s ε_t0 ‖x‖ y := by
        linarith [(childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 y).1, hp.hεs0]
      have hcoeff_ne : (1 + childA_tProf ε_s ε_t0 ‖x‖ y) / ‖x‖ ≠ 0 :=
        div_ne_zero hρ_pos.ne' (by linarith)
      have hrot0 : rotAngle2D φ (-vx) = 0 :=
        (smul_eq_zero.mp hfst_p0.symm).resolve_left hcoeff_ne
      have hvx0 : vx = 0 := neg_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_rotAngle2D φ (-vx), hrot0, norm_zero]))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
      change euc2ProdToEuc4 (vx, vy) = 0
      rw [hvx0, hvy0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

omit [SecondCountableTopology M] in
/-- Helper C: 100% disjointness of `tr.H (childA_entryMap ... z)` from
`s2bShellPinched ... '' swarmFullThickTorus4D` for all `z ∈ K_ent` with `‖euc4FstCLM z‖ < 1`. -/
private lemma childA_entry_disj_shell
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {τ φ s ε_s ε_t0 ε_t1 c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hε_lt8 : ε_s + 3 * ε_t0 < 1 / 8)
    (hcLam0 : 0 < c_Lam) (hcLam_le : c_Lam ≤ 1 / 2)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hr_lt1 : ‖euc4FstCLM z‖ < 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1)
    (hpre_dom : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z ∈ childA_polarOutDom)
    (hpre_V : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ tr.V_col)
    (hSeg_rad : ∀ Lam_s : ℝ, 1 - c_Lam / 16 ≤ Lam_s → Lam_s ≤ 1 →
      let p := tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))
      euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p) ∈ tr.W_col ∧
      fderiv ℝ (fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1)
        (euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p))
        (euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p)), 0)) < 0) :
    tr.H (childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z) ∉
      s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  let ρ_v : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
  have hρv_cd : ContDiffOn ℝ ∞ ρ_v tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
  rintro ⟨w_sh, hw_sh, hEq_sh⟩
  rcases hw_sh with ⟨θ_w, φ_w, v_w, hθw, hφw, hvw_n, rfl⟩
  have hvw0 : |v_w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_w (0 : Fin 2)).trans hvw_n).trans_lt (by norm_num)
  have hvw1 : |v_w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_w (1 : Fin 2)).trans hvw_n).trans_lt (by norm_num)
  set wv := tgReflY2D (!sgn) v_w
  have hwv_n : ‖wv‖ ≤ 1 := by
    have hsq : ‖wv‖ ^ 2 = ‖v_w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : wv 0 = v_w 0 := rfl
      have h1 : wv 1 = if !sgn then v_w 1 else -v_w 1 := rfl
      rw [h0, h1]
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg wv, norm_nonneg v_w]
  have hwv0_abs : |wv 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv (0 : Fin 2)).trans hwv_n
  have hwv1_abs : |wv 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv (1 : Fin 2)).trans hwv_n
  have hrad_sh := hp.rad_bounds (w0 := wv 0) (by linarith)
  have hang_sh := hp.ang_bounds (w1 := wv 1) (by linarith)
  have hSh_thick :
      ‖torusThickInvV (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))‖ =
        1 + ε_s + ε_t0 * wv 0 ∧
      (if !isB then torusThickInvTheta (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))
       else torusThickInvPhi (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))) =
        rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0 := by
    unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick hvw1]
    have hφp : ‖s2bPinch2D φ_w‖ = 1 := by rw [norm_s2bPinch2D, hφw]
    have ha_n : ‖rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hb_n : ‖rotAngle2D φ (-θ_w)‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθw]
    have hc_n : ‖rotAngle2D s (s2bPinch2D φ_w)‖ = 1 := by rw [norm_rotAngle2D, hφp]
    cases isB
    · simp only [Bool.not_false, ↓reduceIte]
      change ‖torusThickInvV (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _)‖ = _ ∧
        torusThickInvTheta (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _) = _
      rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      have hvn : ‖(1 + ε_s + ε_t0 * wv 0) • rotAngle2D s (s2bPinch2D φ_w)‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad_sh.1]), hc_n, mul_one]
      have hv0' : |((1 + ε_s + ε_t0 * wv 0) • rotAngle2D s (s2bPinch2D φ_w)) 0| < 2 :=
        ((childA_abs_coord_le_norm _ 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2])
      have hv1' : |((1 + ε_s + ε_t0 * wv 0) • rotAngle2D s (s2bPinch2D φ_w)) 1| < 2 :=
        ((childA_abs_coord_le_norm _ 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2])
      obtain ⟨hTh, _, hV, _⟩ := torusThickInv_leftInverse_open ha_n hb_n hv0' hv1'
      exact ⟨by rw [hV, hvn], hTh⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ‖torusThickInvV (s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _)‖ = _ ∧
        torusThickInvPhi (s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _) = _
      rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      have hvn : ‖(-(1 + ε_s + ε_t0 * wv 0)) • rotAngle2D s (s2bPinch2D φ_w)‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hrad_sh.1]), hc_n, mul_one]
      have hv0' : |((-(1 + ε_s + ε_t0 * wv 0)) • rotAngle2D s (s2bPinch2D φ_w)) 0| < 2 :=
        ((childA_abs_coord_le_norm _ 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2])
      have hv1' : |((-(1 + ε_s + ε_t0 * wv 0)) • rotAngle2D s (s2bPinch2D φ_w)) 1| < 2 :=
        ((childA_abs_coord_le_norm _ 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2])
      obtain ⟨_, hPh, hV, _⟩ := torusThickInv_leftInverse_open hb_n ha_n hv0' hv1'
      exact ⟨by rw [hV, hvn], hPh⟩
  by_cases hr61 : 61 / 64 ≤ ‖euc4FstCLM z‖
  · have hE_eq : childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
        tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)) := by
      unfold childA_entryMap
      rw [childA_lam_eq_one hr61, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hHE : tr.H (childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z) =
        childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) := by
      rw [hE_eq]; exact tr.hH_right _ hpre_V
    rw [hHE] at hEq_sh
    set x := euc4FstCLM z
    set y := euc4SndCLM z
    set t_z := childA_tProf ε_s ε_t0 ‖x‖ y
    have ht_gt : childA_t0 ε_s ε_t0 y < t_z := childA_tProf_gt_t0 hp.hεt0_pos hr_lt1 y
    have h1t : 0 < 1 + t_z := by
      linarith [(childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hr_lt1.le y).1, hp.hεs0]
    have h1t_lt : 1 + t_z < 3 / 2 := by
      linarith [(childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hr_lt1.le y).2, hε_lt8]
    have hxn : 0 < ‖x‖ := by linarith
    set θ' := rotAngle2D φ (-(‖x‖⁻¹ • x))
    have hθ'_n : ‖θ'‖ = 1 := by
      dsimp only [θ']; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    have hnorm_E : ‖torusThickInvV (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))‖ = 1 + t_z := by
      rw [childA_polarOut_norm_torusThickInvV isB hpre_dom]
      unfold childA_prePolar
      rw [childA_fst_euc2Prod]
      exact (norm_smul (1 + t_z) θ').trans (by rw [Real.norm_of_nonneg h1t.le, hθ'_n, mul_one])
    have hα_E : (if !isB then torusThickInvTheta (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))
        else torusThickInvPhi (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))) =
        rotAngle2D ((1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn y 0) torusAntiE0 := by
      have hpol_eq : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) =
          s2bCollarOutPt (!isB) θ' (childA_wIn τ s ε_t1 sgn y) t_z := by
        unfold childA_polarOut childA_prePolar
        rw [childA_fst_euc2Prod, childA_snd_euc2Prod]
        have hn : ‖(1 + t_z) • θ'‖ = 1 + t_z := by
          rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ'_n, mul_one]
        change s2bCollarOutPt (!isB) (‖(1 + t_z) • θ'‖⁻¹ • ((1 + t_z) • θ')) (childA_wIn τ s ε_t1 sgn y)
          (‖(1 + t_z) • θ'‖ - 1) = _
        rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
      rw [hpol_eq]; unfold s2bCollarOutPt
      have ha_n : ‖rotAngle2D ((1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn y 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusAntiE0]
      cases isB
      · simp only [Bool.not_false, ↓reduceIte]
        have hvn : ‖(1 + t_z) • rotAngle2D ((1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn y 1) torusAntiE0‖ = 1 + t_z := by
          rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
        exact (torusThickInv_leftInverse_open ha_n hθ'_n
          (((childA_abs_coord_le_norm _ 0).trans_eq hvn).trans_lt (by linarith))
          (((childA_abs_coord_le_norm _ 1).trans_eq hvn).trans_lt (by linarith))).1
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hvn : ‖(1 + t_z) • rotAngle2D ((1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn y 1) torusBaseE0‖ = 1 + t_z := by
          rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
        exact (torusThickInv_leftInverse_open hθ'_n ha_n
          (((childA_abs_coord_le_norm _ 0).trans_eq hvn).trans_lt (by linarith))
          (((childA_abs_coord_le_norm _ 1).trans_eq hvn).trans_lt (by linarith))).2.1
    have hV_eq : 1 + ε_s + ε_t0 * wv 0 = 1 + t_z := by rw [← hSh_thick.1, hEq_sh, hnorm_E]
    have hA_eq : rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0 =
        rotAngle2D ((1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn y 0) torusAntiE0 := by
      rw [← hSh_thick.2, hEq_sh, hα_E]
    set a1 := τ + ε_t1 * wv 1
    set a2 := (1 / 8 : ℝ) * childA_wIn τ s ε_t1 sgn y 0
    have ha2_eq : a2 = τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)) := by
      dsimp only [a2]; rw [childA_wIn_apply0]; ring
    have ha2_abs : |a2| < 1 / 8 := by
      rw [ha2_eq]
      have hsin1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)| ≤ 1 := by
        split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one ((1 / 8 : ℝ) * y 1)
      have h2 := abs_add_le τ (ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)))
      rw [abs_mul, abs_of_pos hp.hεt1_pos] at h2
      nlinarith only [h2, hτ, hsin1, hp.hεt1_pos, hεt1_le]
    have hsin_eq : Real.sin a1 = Real.sin a2 := by
      have h1 := congrArg (fun u : Euc 2 => u 1) hA_eq
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0] at h1
      change -Real.sin a1 = -Real.sin a2 at h1
      linarith
    have ha12 : a1 = a2 := by
      have h1 := Real.arcsin_sin (x := a1) (by linarith [(abs_lt.mp hang_sh).1, Real.two_le_pi])
        (by linarith [(abs_lt.mp hang_sh).2, Real.two_le_pi])
      have h2 := Real.arcsin_sin (x := a2) (by linarith [(abs_lt.mp ha2_abs).1, Real.two_le_pi])
        (by linarith [(abs_lt.mp ha2_abs).2, Real.two_le_pi])
      rw [← h1, hsin_eq, h2]
    have hwv1_eq : wv 1 = if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1) := by
      rw [ha2_eq] at ha12
      exact mul_left_cancel₀ hp.hεt1_pos.ne' (by linarith only [ha12])
    have hwv0_sq : wv 0 ^ 2 ≤ Real.cos ((1 / 8 : ℝ) * y 1) ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq wv
      rw [Fin.sum_univ_two] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * y 1)
      have hwv1_sq : wv 1 ^ 2 = Real.sin ((1 / 8 : ℝ) * y 1) ^ 2 := by
        rw [hwv1_eq]; split_ifs <;> ring
      have hwn2 : ‖wv‖ ^ 2 ≤ 1 := by nlinarith only [hwv_n, norm_nonneg wv]
      linarith only [hsq, hcs, hwv1_sq, hwn2]
    have hcos_pos : 0 < Real.cos ((1 / 8 : ℝ) * y 1) := by
      have hy1 : |y 1| ≤ 1 := (childA_abs_coord_le_norm y 1).trans hz3
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_le.mp hy1).1, Real.two_le_pi],
        by linarith only [(abs_le.mp hy1).2, Real.two_le_pi]⟩
    have hwv0_le : wv 0 ≤ Real.cos ((1 / 8 : ℝ) * y 1) := by nlinarith only [hwv0_sq, hcos_pos]
    unfold childA_t0 at ht_gt
    nlinarith only [hV_eq, ht_gt, hwv0_le, hp.hεt0_pos]
  · push Not at hr61
    set p0 := tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))
    set Lam0 := childA_lam c_Lam ‖euc4FstCLM z‖
    have hLam0_b := childA_lam_bounds hcLam0 hz1 hr_lt1.le
    have hLam0_lt1 : Lam0 < 1 := childA_lam_lt_one hcLam0 hr61
    let g : ℝ → ℝ := fun s => ρ_v (euc2ProdToEuc4 (s • euc4FstCLM p0, euc4SndCLM p0))
    have hg_anti : StrictAntiOn g (Set.Icc Lam0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc Lam0 1) ?_ ?_
      · intro s hs
        have hs_rad := hSeg_rad s (hLam0_b.1.trans hs.1) hs.2
        have hcont_lin : Continuous (fun t : ℝ => euc2ProdToEuc4 (t • euc4FstCLM p0, euc4SndCLM p0)) :=
          contDiff_euc2ProdToEuc4.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
        have hcont_ρ : ContinuousAt ρ_v (euc2ProdToEuc4 (s • euc4FstCLM p0, euc4SndCLM p0)) :=
          (hρv_cd.contDiffAt (tr.hW_open.mem_nhds hs_rad.1)).continuousAt
        have hcont : ContinuousAt g s :=
          ContinuousAt.comp (f := fun t : ℝ => euc2ProdToEuc4 (t • euc4FstCLM p0, euc4SndCLM p0))
            (g := ρ_v) hcont_ρ hcont_lin.continuousAt
        exact hcont.continuousWithinAt
      · intro s hs
        have hs1 := (interior_Icc (a := Lam0) (b := 1) ▸ hs).1
        have hs2 := (interior_Icc (a := Lam0) (b := 1) ▸ hs).2
        have hs_rad := hSeg_rad s (hLam0_b.1.trans hs1.le) hs2.le
        have hs_pos : 0 < s := by linarith
        set u_s := euc2ProdToEuc4 (s • euc4FstCLM p0, euc4SndCLM p0)
        have hlin_d : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (t • euc4FstCLM p0, euc4SndCLM p0))
            (euc2ProdToEuc4 (euc4FstCLM p0, 0)) s := by
          have h0 : HasDerivAt (fun t : ℝ => t • euc4FstCLM p0) (euc4FstCLM p0) s := by
            have := (hasDerivAt_id s).smul_const (euc4FstCLM p0)
            rwa [one_smul] at this
          have h1 : HasDerivAt (fun t : ℝ => (t • euc4FstCLM p0, euc4SndCLM p0))
              (euc4FstCLM p0, (0 : Euc 2)) s :=
            h0.prodMk (hasDerivAt_const s (euc4SndCLM p0))
          exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt s h1
        have hg_d : HasDerivAt g (fderiv ℝ ρ_v u_s (euc2ProdToEuc4 (euc4FstCLM p0, 0))) s := by
          change HasDerivAt (ρ_v ∘ fun t : ℝ => euc2ProdToEuc4 (t • euc4FstCLM p0, euc4SndCLM p0)) _ s
          exact ((hρv_cd.contDiffAt (tr.hW_open.mem_nhds hs_rad.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin_d
        rw [hg_d.deriv]
        have hdir_eq : euc2ProdToEuc4 (euc4FstCLM u_s, 0) = s • euc2ProdToEuc4 (euc4FstCLM p0, 0) := by
          rw [childA_fst_euc2Prod]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        have hneg : fderiv ℝ ρ_v u_s (euc2ProdToEuc4 (euc4FstCLM u_s, 0)) < 0 := hs_rad.2
        rw [hdir_eq, map_smul, smul_eq_mul] at hneg
        nlinarith only [hneg, hs_pos]
    have hg_gt : g 1 < g Lam0 := hg_anti ⟨le_rfl, hLam0_lt1.le⟩ ⟨hLam0_lt1.le, le_rfl⟩ hLam0_lt1
    have hg1_eq : g 1 = (1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)) ^ 2 - 1 := by
      dsimp only [g, ρ_v]
      have hp0_id : euc2ProdToEuc4 (euc4FstCLM p0, euc4SndCLM p0) = p0 := euc2ProdToEuc4_euc4ToEuc2Prod p0
      rw [one_smul, hp0_id, tr.hH_right _ hpre_V,
        childA_polarOut_norm_torusThickInvV isB hpre_dom]
      unfold childA_prePolar
      rw [childA_fst_euc2Prod]
      have h1t : 0 < 1 + childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z) := by
        linarith [(childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hr_lt1.le (euc4SndCLM z)).1, hp.hεs0]
      have hxn : 0 < ‖euc4FstCLM z‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne', mul_one]
    have ht_ge : ε_s + 2 * ε_t0 ≤ childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z) := by
      rw [childA_tProf_indep_y (by linarith)]
      nlinarith only [hp.hεt0_pos, (childA_gRamp_bounds (show 0 ≤ 1 - ‖euc4FstCLM z‖ by linarith only [hr_lt1])).1]
    have hgLam_eq : g Lam0 = ‖torusThickInvV (tr.H (childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z))‖ ^ 2 - 1 := rfl
    rw [hg1_eq, hgLam_eq, ← hEq_sh, hSh_thick.1] at hg_gt
    have hsh_le : 1 + ε_s + ε_t0 * wv 0 ≤ 1 + ε_s + ε_t0 := by
      have := (abs_le.mp hwv0_abs).2; nlinarith only [this, hp.hεt0_pos]
    nlinarith only [hg_gt, ht_ge, hsh_le, hp.hεs0, hp.hεt0_pos, hrad_sh.1]

set_option maxHeartbeats 400000 in
omit [SecondCountableTopology M] in
/-- **Free-`c_Lam` Master Shell-to-Collar Entry Immersion Theorem (`childA_exists_collar_entry_free_cLam`)**:
Same construction as `childA_exists_collar_entry`, with `c_Lam_max` and the negative-radial-derivative
neighborhood `Metric.thickening δ_W s2bAttachingCompact` quantified BEFORE `c_Lam ∈ (0, c_Lam_max]`
and `η_c1 > 0`, so downstream straightening (`05A2B`) can choose `c_Lam` small and then `η_c1 ≪ c_Lam`
independently of `ε_s, ε_t0, ε_t1`. -/
theorem childA_exists_collar_entry_free_cLam
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {r_lo : ℝ} (hrlo0 : 1 / 2 ≤ r_lo) (hrlo1 : r_lo < 1) :
    ∃ (c_Lam_max δ_W : ℝ),
      0 < c_Lam_max ∧ c_Lam_max ≤ 1 / 2 ∧ 0 < δ_W ∧
      (∀ u ∈ Metric.thickening δ_W s2bAttachingCompact,
        u ∈ tr.W_col ∧
        fderiv ℝ (fun q => ‖torusThickInvV (tr.H q)‖ ^ 2 - 1) u
          (euc2ProdToEuc4 (euc4FstCLM u, 0)) < 0) ∧
      ∀ {c_Lam η_c1 : ℝ}, 0 < c_Lam → c_Lam ≤ c_Lam_max → 0 < η_c1 →
        ∃ δ_entry : ℝ, 0 < δ_entry ∧ δ_entry < 1 / 8 ∧
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
            S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
            |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
            ε_s + 3 * ε_t0 < δ_entry →
            ∀ (sgn : Bool),
              let E := childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
              let K_ent : Set Euc4 :=
                {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
              (∃ U_ent : Set Euc4, IsOpen U_ent ∧ K_ent ⊆ U_ent ∧ ContDiffOn ℝ ∞ E U_ent) ∧
              (∀ p : attachingRegion,
                C_opp.disc.extMap (E (handleToEuc4 p.1)) =
                  G (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
              (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ E z)) ∧
              (∀ z ∈ K_ent,
                E z ∈ tr.W_col ∧
                r_lo < ‖euc4FstCLM (E z)‖ ∧ ‖euc4FstCLM (E z)‖ < 1 ∧ ‖euc4SndCLM (E z)‖ < 15 / 16) ∧
              (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
                tr.H (E z) ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
              (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 15 / 16 →
                let p_flat := childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z
                E z = euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM p_flat, euc4SndCLM p_flat) ∧
                ‖p_flat - euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
                  childA_wIn τ s ε_t1 sgn (euc4SndCLM z))‖ < η_c1 ∧
                ‖fderiv ℝ (fun q =>
                  tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
                    euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
                  (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
                    childA_wIn τ s ε_t1 sgn (euc4SndCLM z)))‖ < η_c1) ∧
              (∀ z ∈ K_ent,
                let θ' := rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))
                let w' := childA_wIn τ s ε_t1 sgn (euc4SndCLM z)
                let t_z := childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)
                let p0 := tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))
                childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z ∈ childA_polarOutDom ∧
                childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ tr.V_col ∧
                ‖tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z) - euc2ProdToEuc4 (θ', w')‖ < η_c1 ∧
                (∀ Lam_s : ℝ, 1 - c_Lam / 16 ≤ Lam_s → Lam_s ≤ 1 →
                  euc2ProdToEuc4 (Lam_s • euc4FstCLM p0, euc4SndCLM p0) ∈ Metric.thickening δ_W s2bAttachingCompact)) := by
  -- Step 1: Open neighborhood `U_rad` of `s2bAttachingCompact` where `ρ_v` has strictly negative radial deriv.
  let ρ_v : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
  have hρv_cd : ContDiffOn ℝ ∞ ρ_v tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
  let radDir : Euc4 → ℝ := fun u => fderiv ℝ ρ_v u (euc2ProdToEuc4 (euc4FstCLM u, 0))
  have hrad_cont : ContinuousOn radDir tr.W_col := by
    have hfd_c : ContinuousOn (fderiv ℝ ρ_v) tr.W_col :=
      hρv_cd.continuousOn_fderiv_of_isOpen tr.hW_open (by simp)
    have hdir_c : Continuous (fun u : Euc4 => euc2ProdToEuc4 (euc4FstCLM u, (0 : Euc 2))) :=
      contDiff_euc2ProdToEuc4.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)
    exact ContinuousOn.clm_apply hfd_c hdir_c.continuousOn
  let U_rad : Set Euc4 := tr.W_col ∩ {u : Euc4 | radDir u < 0}
  have hUrad_open : IsOpen U_rad :=
    hrad_cont.isOpen_inter_preimage tr.hW_open (isOpen_lt continuous_id continuous_const)
  obtain ⟨δ_W, hδW0, hδW_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUrad_open
    fun u hu => ⟨tr.hAtt_sub hu, tr.hRad_neg u hu⟩
  -- Step 2: Open neighborhood `U_H` of `s2bAttachingCompact` where `H_out := tr.H_inv ∘ childA_polarOut` is `C^∞`.
  let U_H : Set Euc4 := childA_polarOutDom ∩ childA_polarOut isB ⁻¹' tr.V_col
  have hUH_open : IsOpen U_H :=
    (contDiffOn_childA_polarOut isB).continuousOn.isOpen_inter_preimage isOpen_childA_polarOutDom tr.hV_open
  have hKatt_UH : s2bAttachingCompact ⊆ U_H := fun z hz => by
    refine ⟨⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    let p_att : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    change childA_polarOut isB z ∈ tr.V_col
    have hEq : childA_polarOut isB z = if !isB then torusBasisBMap p_att else torusBasisAMap p_att := by
      unfold childA_polarOut; rw [hz.1, inv_one, one_smul, sub_self]
      exact s2bCollarOutPt_zero (!isB) p_att
    rw [hEq]; exact tr.hBdy_sub p_att
  obtain ⟨δ_U, hδU0, hδU_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUH_open hKatt_UH
  let H_out : Euc4 → Euc4 := fun q => tr.H_inv (childA_polarOut isB q)
  have hHout_cd : ContDiffOn ℝ ∞ H_out U_H :=
    tr.hHinv_cd.comp ((contDiffOn_childA_polarOut isB).mono inter_subset_left) fun _ hq => hq.2
  -- Step 3: Collar pullback threshold `δ_col` & uniform `c_Lam_max` (independent of `η_c1`!).
  set δ_w : ℝ := min (δ_W / 4) (min (1 / 16) ((1 - r_lo) / 4))
  have hδw0 : 0 < δ_w := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  obtain ⟨δ_col, hδcol0, _, hCol_pull⟩ :=
    s2b_collar_pullback_into_open tr (r_lo := (r_lo + 1) / 2) (δ_w := δ_w)
      (by linarith) (by linarith) hδw0
  set c_Lam_max : ℝ := min (1 / 2) (min (4 * δ_W) (4 * (1 - r_lo)))
  have hcLamMax0 : 0 < c_Lam_max := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hcLamMax_le : c_Lam_max ≤ 1 / 2 := min_le_left _ _
  refine ⟨c_Lam_max, δ_W, hcLamMax0, hcLamMax_le, hδW0, hδW_sub, ?_⟩
  intro c_Lam η_c1 hcLam0 hcLam_max hηc1
  have hcLam_le : c_Lam ≤ 1 / 2 := hcLam_max.trans hcLamMax_le
  -- Step 4: Tangential `C^1` proximity threshold `δ_T` (chosen AFTER `η_c1`) & `δ_entry`.
  obtain ⟨δ_T, hδT0, hTang⟩ := childA_tangOut_c1_proximity tr hηc1
  set δ_entry : ℝ := min (1 / 16) (min δ_T (min δ_col (δ_U / 2)))
  have hδent0 : 0 < δ_entry := lt_min (by norm_num) (lt_min hδT0 (lt_min hδcol0 (half_pos hδU0)))
  have hδent8 : δ_entry < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ_entry, hδent0, hδent8, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hε_lt sgn E K_ent
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hε_δT : ε_s + 3 * ε_t0 < δ_T := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_δcol : ε_s + 3 * ε_t0 < δ_col :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_δU : ε_s + 3 * ε_t0 < δ_U / 2 :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hPre_mem : ∀ z ∈ K_ent,
      childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z ∈ U_H ∧
      let p := H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)
      (r_lo + 1) / 2 < ‖euc4FstCLM p‖ ∧ ‖euc4FstCLM p‖ < 1 ∧
      ‖euc4SndCLM p‖ < 15 / 16 ∧
      p ∈ Metric.thickening (δ_W / 2) s2bAttachingCompact := fun z hz => by
    set x := euc4FstCLM z
    set y := euc4SndCLM z
    have hx_pos : 0 < ‖x‖ := by linarith [hz.1]
    set θ' : Euc 2 := rotAngle2D φ (-(‖x‖⁻¹ • x))
    have hθ'_n : ‖θ'‖ = 1 := by
      dsimp only [θ']; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    set w' : Euc 2 := childA_wIn τ s ε_t1 sgn y
    have hw'_lt : ‖w'‖ < 13 / 16 := childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2
    set t_z : ℝ := childA_tProf ε_s ε_t0 ‖x‖ y
    have ht_b := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz.2.1 y
    have htz0 : 0 < t_z := by linarith [hp.hεs0, ht_b.1]
    have htz_col : t_z < δ_col := ht_b.2.trans_lt hε_δcol
    have htz_U : t_z < δ_U / 2 := ht_b.2.trans_lt hε_δU
    set q_att : Euc4 := euc2ProdToEuc4 (θ', w')
    have hq_att : q_att ∈ s2bAttachingCompact :=
      ⟨by rw [childA_fst_euc2Prod, hθ'_n], by rw [childA_snd_euc2Prod]; linarith⟩
    have hdist_pre : dist (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) q_att < δ_U := by
      rw [dist_eq_norm]
      have hsub : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z - q_att = euc2ProdToEuc4 (t_z • θ', 0) := by
        unfold childA_prePolar; dsimp only [q_att, θ', w', t_z, x, y]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
      rw [hsub, childA_norm_euc2Prod_zero, norm_smul, Real.norm_of_nonneg htz0.le, hθ'_n, mul_one]
      linarith
    have hpre_UH : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z ∈ U_H :=
      hδU_sub (Metric.mem_thickening_iff.mpr ⟨q_att, hq_att, hdist_pre⟩)
    have hpol_eq : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) =
        s2bCollarOutPt (!isB) θ' w' t_z := by
      unfold childA_polarOut childA_prePolar
      rw [childA_fst_euc2Prod, childA_snd_euc2Prod]
      have h1t : 0 < 1 + t_z := by linarith
      have hn : ‖(1 + t_z) • θ'‖ = 1 + t_z := by
        rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ'_n, mul_one]
      change s2bCollarOutPt (!isB) (‖(1 + t_z) • θ'‖⁻¹ • ((1 + t_z) • θ')) w' (‖(1 + t_z) • θ'‖ - 1) = _
      rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
    obtain ⟨_, hr_gt, hr_lt, hdu, hdv⟩ := hCol_pull hθ'_n (hw'_lt.le.trans (by norm_num)) htz0 htz_col
    dsimp only [H_out] at *
    rw [hpol_eq]
    have hdv_lt16 : ‖euc4SndCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - w'‖ < 1 / 16 :=
      hdv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdu_W : ‖euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - θ'‖ < δ_W / 4 :=
      hdu.trans_le (min_le_left _ _)
    have hdv_W : ‖euc4SndCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - w'‖ < δ_W / 4 :=
      hdv.trans_le (min_le_left _ _)
    have hv_norm : ‖euc4SndCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z))‖ < 15 / 16 := by
      have htri := norm_sub_norm_le (euc4SndCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z))) w'
      linarith
    have hdist_p : dist (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) q_att < δ_W / 2 := by
      rw [dist_eq_norm]
      set dp := tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z) - q_att
      have hsq : ‖dp‖ ^ 2 = ‖euc4FstCLM dp‖ ^ 2 + ‖euc4SndCLM dp‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        ring
      have hf_eq : euc4FstCLM dp = euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - θ' := by
        dsimp only [dp, q_att]; rw [map_sub, childA_fst_euc2Prod]
      have hs_eq : euc4SndCLM dp = euc4SndCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - w' := by
        dsimp only [dp, q_att]; rw [map_sub, childA_snd_euc2Prod]
      rw [hf_eq, hs_eq] at hsq
      have h1 : ‖euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - θ'‖ ^ 2 < (δ_W / 4) ^ 2 :=
        pow_lt_pow_left₀ hdu_W (norm_nonneg _) (by norm_num)
      have h2 : ‖euc4SndCLM (tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z)) - w'‖ ^ 2 < (δ_W / 4) ^ 2 :=
        pow_lt_pow_left₀ hdv_W (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg dp]
    exact ⟨hpre_UH, hr_gt, hr_lt, hv_norm,
      Metric.mem_thickening_iff.mpr ⟨q_att, hq_att, hdist_p⟩⟩
  have hSeg_th : ∀ z ∈ K_ent, ∀ Lam_s : ℝ, 1 - c_Lam / 16 ≤ Lam_s → Lam_s ≤ 1 →
      let p := H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)
      euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p) ∈ Metric.thickening δ_W s2bAttachingCompact := fun z hz Lam_s hLam0 hLam1 => by
    obtain ⟨_, _, hr_lt, _, hp_th⟩ := hPre_mem z hz
    rcases Metric.mem_thickening_iff.mp hp_th with ⟨q_att, hq_att, hdist⟩
    refine Metric.mem_thickening_iff.mpr ⟨q_att, hq_att, ?_⟩
    set p := H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)
    have hd1 : dist (euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p)) p ≤ c_Lam / 16 := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p) - p =
          euc2ProdToEuc4 ((Lam_s - 1) • euc4FstCLM p, 0) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod p]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2] <;> ring
      rw [hsub, childA_norm_euc2Prod_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hLam1), neg_sub]
      nlinarith [norm_nonneg (euc4FstCLM p)]
    have hcW : c_Lam / 16 ≤ δ_W / 4 := by
      have h1 : c_Lam ≤ 4 * δ_W := hcLam_max.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    exact (dist_triangle _ p _).trans_lt (by linarith)
  have hSeg_rad : ∀ z ∈ K_ent, ∀ Lam_s : ℝ, 1 - c_Lam / 16 ≤ Lam_s → Lam_s ≤ 1 →
      let p := H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)
      euc2ProdToEuc4 (Lam_s • euc4FstCLM p, euc4SndCLM p) ∈ U_rad :=
    fun z hz Lam_s h0 h1 => hδW_sub (hSeg_th z hz Lam_s h0 h1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Smoothness `ContDiffOn ℝ ∞ E U_ent` on an open neighborhood of `K_ent`.
    let U_ent : Set Euc4 := childA_entryAnnulus ∩ childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn ⁻¹' U_H
    have hUent_open : IsOpen U_ent :=
      (contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).continuousOn.isOpen_inter_preimage
        isOpen_childA_entryAnnulus hUH_open
    have hKent_sub : K_ent ⊆ U_ent := fun z hz =>
      ⟨⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩, (hPre_mem z hz).1⟩
    have hHp_cd : ContDiffOn ℝ ∞ (fun z => H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)) U_ent :=
      hHout_cd.comp ((contDiffOn_childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn).mono inter_subset_left) fun _ hz => hz.2
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U_ent := fun z hz =>
      ((childA_contDiffAt_norm_euc2 (norm_pos_iff.mp (by linarith [hz.1.1]))).comp z
        euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hlam : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_lam c_Lam ‖euc4FstCLM z‖) U_ent :=
      (contDiff_childA_lam c_Lam).comp_contDiffOn hnorm
    exact ⟨U_ent, hUent_open, hKent_sub, contDiff_euc2ProdToEuc4.comp_contDiffOn
      ((hlam.smul (euc4FstCLM.contDiff.comp_contDiffOn hHp_cd)).prodMk
        (euc4SndCLM.contDiff.comp_contDiffOn hHp_cd))⟩
  · -- (2) Exact boundary agreement on `attachingRegion`.
    intro p
    dsimp only [E]
    rw [childA_entryMap_at_attaching tr sgn c_Lam hp.hεs0 hp.hεt0_pos hεt0_le p]
    have hp_att : handleToEuc4 p.1 ∈ K_ent := by
      have hx : euc4FstCLM (handleToEuc4 p.1) = p.1.1.1 := childA_fst_euc2Prod _ _
      have hy : euc4SndCLM (handleToEuc4 p.1) = p.1.2.1 := childA_snd_euc2Prod _ _
      have hxn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      exact ⟨by rw [hx, hxn]; norm_num, by rw [hx, hxn], by rw [hy]; exact mem_closedBall_zero_iff.mp p.1.2.2⟩
    have hV : s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) ∈ tr.V_col := by
      rw [← childA_polarOut_prePolar_at_attaching isB τ φ s ε_s ε_t0 ε_t1 sgn hp.hεs0 hp.hεt0_pos hεt0_le p]
      exact (hPre_mem _ hp_att).1.2
    exact tr.hCHinv _ hV
  · -- (3) Bijective 4D `fderiv` at every `z ∈ K_ent`.
    intro z hz
    have hp0_rad : H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ U_rad := by
      have h := hSeg_rad z hz 1 (by linarith) le_rfl
      dsimp only at h
      rw [one_smul] at h
      have hid : euc2ProdToEuc4 (euc4FstCLM (H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)),
          euc4SndCLM (H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))) =
          H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) :=
        euc2ProdToEuc4_euc4ToEuc2Prod _
      rwa [hid] at h
    exact childA_entry_bijective_fderiv tr hp hcLam0 hcLam_le hz.1 hz.2.1 hz.2.2
      (hPre_mem z hz).1.1 (hPre_mem z hz).1.2 hp0_rad.1 hp0_rad.2
  · -- (4) Image bounds: `E z ∈ tr.W_col`, `r_lo < ‖u‖ < 1`, `‖v‖ < 15/16`.
    intro z hz
    obtain ⟨_, hr_gt, hr_lt, hv_lt, _⟩ := hPre_mem z hz
    have hLam_b := childA_lam_bounds hcLam0 hz.1 hz.2.1
    have hE_rad : E z ∈ U_rad := hSeg_rad z hz (childA_lam c_Lam ‖euc4FstCLM z‖) hLam_b.1 hLam_b.2
    have hEfst : euc4FstCLM (E z) = childA_lam c_Lam ‖euc4FstCLM z‖ •
        euc4FstCLM (H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)) := childA_fst_euc2Prod _ _
    have hEsnd : euc4SndCLM (E z) = euc4SndCLM (H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)) :=
      childA_snd_euc2Prod _ _
    have hLam_pos : 0 < childA_lam c_Lam ‖euc4FstCLM z‖ := by linarith
    have hE_norm : ‖euc4FstCLM (E z)‖ =
        childA_lam c_Lam ‖euc4FstCLM z‖ * ‖euc4FstCLM (H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))‖ := by
      rw [hEfst, norm_smul, Real.norm_of_nonneg hLam_pos.le]
    have hcr : c_Lam / 16 ≤ (1 - r_lo) / 4 := by
      have h1 : c_Lam ≤ 4 * (1 - r_lo) := hcLam_max.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    refine ⟨hE_rad.1, ?_, ?_, by rw [hEsnd]; exact hv_lt⟩
    · rw [hE_norm]; nlinarith
    · rw [hE_norm]; nlinarith [norm_nonneg (euc4FstCLM (H_out (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z)))]
  · -- (5) Disjointness of `tr.H (E z)` from `s2bShellPinched ... '' swarmFullThickTorus4D` for `‖x‖ < 1`.
    intro z hz hr_lt1
    exact childA_entry_disj_shell tr hp hτ (hε_lt.trans hδent8) hcLam0 hcLam_le hz.1 hr_lt1 hz.2.2
      (hPre_mem z hz).1.1 (hPre_mem z hz).1.2 (fun Lam_s h0 h1 => hSeg_rad z hz Lam_s h0 h1)
  · -- (6) Clean constant-`t` factorization and uniform `C^0`/`C^1` proximity on `{29/32 ≤ ‖x‖ ≤ 15/16}`.
    intro z hz hr15
    set x := euc4FstCLM z
    set y := euc4SndCLM z
    set t_c := ε_s + 3 * ε_t0
    have hxn : 0 < ‖x‖ := by linarith [hz.1]
    set θ' := rotAngle2D φ (-(‖x‖⁻¹ • x))
    have hθ'_n : ‖θ'‖ = 1 := by
      dsimp only [θ']; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    set w' := childA_wIn τ s ε_t1 sgn y
    have hw'_lt : ‖w'‖ < 13 / 16 := childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2
    set q0 := euc2ProdToEuc4 (θ', w')
    obtain ⟨hC0, hC1⟩ := hTang (t := t_c) (q := q0) (by linarith [hp.hεs0, hp.hεt0_pos]) hε_δT
      (by rw [childA_fst_euc2Prod, hθ'_n]) (by rw [childA_snd_euc2Prod]; linarith)
    have hflat_eq : childA_flatCollarMap tr τ φ s t_c ε_t1 sgn z =
        tr.H_inv (s2bCollarOutPt (!isB) (euc4FstCLM q0) (euc4SndCLM q0) t_c) := by
      unfold childA_flatCollarMap childA_polarOut
      rw [childA_fst_euc2Prod, childA_snd_euc2Prod, childA_fst_euc2Prod, childA_snd_euc2Prod]
      have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
      have hn1 : ‖(1 + t_c) • θ'‖ = 1 + t_c := by
        rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ'_n, mul_one]
      change tr.H_inv (s2bCollarOutPt (!isB) (‖(1 + t_c) • θ'‖⁻¹ • ((1 + t_c) • θ')) w' (‖(1 + t_c) • θ'‖ - 1)) = _
      rw [hn1, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
    refine ⟨childA_entryMap_eq_flat_on_inner tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr15, ?_, hC1⟩
    rw [hflat_eq]; exact hC0
  · -- (7) Domain membership, `C^0` proximity for all `z ∈ K_ent`, and `δ_W`-thickening radial segment.
    intro z hz
    set x := euc4FstCLM z
    set y := euc4SndCLM z
    set t_z := childA_tProf ε_s ε_t0 ‖x‖ y
    have hxn : 0 < ‖x‖ := by linarith [hz.1]
    set θ' := rotAngle2D φ (-(‖x‖⁻¹ • x))
    have hθ'_n : ‖θ'‖ = 1 := by
      dsimp only [θ']; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    set w' := childA_wIn τ s ε_t1 sgn y
    have hw'_lt : ‖w'‖ < 13 / 16 := childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2
    have htz_b := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz.2.1 y
    have htz0 : 0 < t_z := by linarith [hp.hεs0, htz_b.1]
    have htz_T : t_z < δ_T := htz_b.2.trans_lt hε_δT
    set q0 := euc2ProdToEuc4 (θ', w')
    obtain ⟨hC0, _⟩ := hTang (t := t_z) (q := q0) htz0 htz_T
      (by rw [childA_fst_euc2Prod, hθ'_n]) (by rw [childA_snd_euc2Prod]; linarith)
    refine ⟨(hPre_mem z hz).1.1, (hPre_mem z hz).1.2, ?_, fun Lam_s h0 h1 => hSeg_th z hz Lam_s h0 h1⟩
    simpa only [q0, childA_fst_euc2Prod, childA_snd_euc2Prod] using hC0

omit [SecondCountableTopology M] in
/-- **Master Shell-to-Collar Entry Immersion Theorem (`childA_exists_collar_entry`)**:
Corollary of `childA_exists_collar_entry_free_cLam` at `c_Lam := c_Lam_max`. -/
theorem childA_exists_collar_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {r_lo η_c1 : ℝ} (hrlo0 : 1 / 2 ≤ r_lo) (hrlo1 : r_lo < 1) (hηc1 : 0 < η_c1) :
    ∃ (δ_entry c_Lam : ℝ),
      0 < δ_entry ∧ δ_entry < 1 / 8 ∧ 0 < c_Lam ∧ c_Lam ≤ 1 / 2 ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
        ε_s + 3 * ε_t0 < δ_entry →
        ∀ (sgn : Bool),
          let E := childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
          let K_ent : Set Euc4 :=
            {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
          (∃ U_ent : Set Euc4, IsOpen U_ent ∧ K_ent ⊆ U_ent ∧ ContDiffOn ℝ ∞ E U_ent) ∧
          (∀ p : attachingRegion,
            C_opp.disc.extMap (E (handleToEuc4 p.1)) =
              G (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
          (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ E z)) ∧
          (∀ z ∈ K_ent,
            E z ∈ tr.W_col ∧
            r_lo < ‖euc4FstCLM (E z)‖ ∧ ‖euc4FstCLM (E z)‖ < 1 ∧ ‖euc4SndCLM (E z)‖ < 15 / 16) ∧
          (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
            tr.H (E z) ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
          (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 15 / 16 →
            let p_flat := childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z
            E z = euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM p_flat, euc4SndCLM p_flat) ∧
            ‖p_flat - euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
              childA_wIn τ s ε_t1 sgn (euc4SndCLM z))‖ < η_c1 ∧
            ‖fderiv ℝ (fun q =>
              tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
                euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
              (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
                childA_wIn τ s ε_t1 sgn (euc4SndCLM z)))‖ < η_c1) := by
  obtain ⟨c_Lam_max, _, hc0, hc_le, _, _, hfree⟩ := childA_exists_collar_entry_free_cLam tr hrlo0 hrlo1
  obtain ⟨δ_entry, hδ0, hδ8, hspec⟩ := hfree hc0 le_rfl hηc1
  exact ⟨δ_entry, c_Lam_max, hδ0, hδ8, hc0, hc_le, fun hp hτ hφ hs hε sgn =>
    let h := hspec hp hτ hφ hs hε sgn
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩

end ChildACollarEntryImmersion

#print axioms childA_shellPinched_at_basisA_eq_collarOutPt
#print axioms childA_polarOut_bij_fderiv
#print axioms childA_exists_collar_entry_free_cLam
#print axioms childA_exists_collar_entry

end Poincare4DModern.Core
