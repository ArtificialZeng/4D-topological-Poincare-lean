import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_SymSlit4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Body-Push Engine — Module 2B-1: Star-Shaped Planar Disk Builder, Collar Blending & Convex Resolution Cylinder (`OAI_SwarmL4BodyPush_StarDisk4D`)

Provides the clean analytic building blocks that feed `OAI_SwarmL4BodyPush_TeardropStage3_4D`:
1. **Smooth Star-Shaped Angle Lift (`l4BodyPush_exists_starAngleLift`)**:
   For any smooth closed curve `γ : unitCircle → ℂ` avoiding `0` with strictly positive star-shaped
   angular velocity `γ.re * γ.im' - γ.im * γ.re' > 0` and a unique positive-real ray crossing,
   integrates `(γ.re γ.im' - γ.im γ.re') / (2π ‖γ‖²)` to construct a `C^∞` strictly increasing lift
   `α : ℝ → ℝ` satisfying `α (s + 1) = α s + 1`, `deriv α s > 0`, and
   `radialDirection (γ (circleParam s)) = circleParam (α s)`.
2. **Star-Shaped Disk with Prescribed Boundary Radial Slope (`l4BodyPush_starShapedDisk_slope`)**:
   Constructs `d_star : ℂ → ℂ` with `DiffeoOn d_star closedUnitDisk`, equal to `c₀ • z` near `0`,
   matching `(1 - κ (radialDirection z) * (1 - ‖z‖)) • γ (radialDirection z)` on `‖z‖ ∈ [1 - ε₀, 1 + ε₀]`,
   and mapping `ball 0 1` strictly into `{c • γ v | 0 ≤ c < 1, v : unitCircle}`.
3. **Exact Two-Sided Smooth Collar Blend (`l4BodyPush_starShapedDisk_with_collar`)**:
   Blends `d_star` into ANY prescribed smooth two-sided inward collar `Φ_col : unitCircle × ℝ → ℂ`
   (`Φ_col (v, 0) = γ v`, strictly inward normal derivative `c₂(v) > 0`), matching `Φ_col` identically
   on `𝓝ˢ unitCircleSet` while preserving `DiffeoOn d closedUnitDisk` and strict star-shaped interior
   containment (using normal-slope matching `κ = c₂ / c₁` so `β'(r)` cancels in the normal direction!).
4. **Exact Star-Shapedness of `fsKinkTeardropInt` around `(3/4, 0)` (`l4BodyPush_teardropInt_starShaped`)**
   via the elementary identity `(x - 3/4) h'(x) - 2 h(x) = -(2x - 1)((2x - 3/2)² + 3/4) / (4 x²) < 0`.
5. **Convex Resolution Cylinder (`l4BodyPush_resCyl`, `l4BodyPush_thickRes`, `l4BodyPush_capParam`)**
   built from `l4BodyPush_convexAbs` (with `|deriv| ≤ 1`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Smooth Star-Shaped Angle Lift -/

section StarAngleLift

/-- Star-shaped planar angular velocity `x(s) y'(s) - y(s) x'(s)` of `γ : unitCircle → ℂ`. -/
def l4BodyPush_starVel (γ : unitCircle → ℂ) (s : ℝ) : ℝ :=
  (γ (circleParam s)).re * deriv (fun u => (γ (circleParam u)).im) s -
    (γ (circleParam s)).im * deriv (fun u => (γ (circleParam u)).re) s

lemma l4BodyPush_contDiff_curve_re {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (fun s : ℝ => (γ (circleParam s)).re) :=
  contDiff_iff_contDiffAt.mpr fun s =>
    Complex.reCLM.contDiff.contDiffAt.comp s ((smoothAt_circleParam s).thenComp (hsm _)).contDiffAt

lemma l4BodyPush_contDiff_curve_im {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (fun s : ℝ => (γ (circleParam s)).im) :=
  contDiff_iff_contDiffAt.mpr fun s =>
    Complex.imCLM.contDiff.contDiffAt.comp s ((smoothAt_circleParam s).thenComp (hsm _)).contDiffAt

lemma l4BodyPush_contDiff_starVel {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (l4BodyPush_starVel γ) := by
  have hre := l4BodyPush_contDiff_curve_re hsm
  have him := l4BodyPush_contDiff_curve_im hsm
  unfold l4BodyPush_starVel
  exact (hre.mul (contDiff_infty_iff_deriv.mp him).2).sub
    (him.mul (contDiff_infty_iff_deriv.mp hre).2)

private lemma l4BodyPush_circleParam_eq_one_iff {t : ℝ} :
    circleParam t = 1 ↔ ∃ m : ℤ, t = m := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    rw [circleParam_val] at hv
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by simpa [mul_comm, mul_left_comm, mul_assoc] using hv)
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one, one_mul, Complex.re_ofNat, Complex.im_ofNat] at him
    exact mul_left_cancel₀ hpi (by linarith)
  · rintro ⟨m, rfl⟩; exact circleParam_int m

private lemma l4BodyPush_abs_le_of_mem_uIcc_zero {d x : ℝ} (hx : x ∈ uIcc (0 : ℝ) d) : |x| ≤ |d| := by
  rcases le_or_gt 0 d with hd0 | hd0
  · rw [uIcc_of_le hd0] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg hd0]; exact hx.2
  · rw [uIcc_of_ge hd0.le] at hx; rw [abs_of_nonpos hx.2, abs_of_neg hd0]; linarith [hx.1]

private lemma l4BodyPush_radialDirection_val_ne {z : ℂ} (hz : z ≠ 0) :
    (radialDirection z).val = ‖z‖⁻¹ • z := by
  calc (radialDirection z).val
      = ‖z‖⁻¹ • (‖z‖ • (radialDirection z).val) := (inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _).symm
    _ = ‖z‖⁻¹ • z := by rw [scale_radialDirection]

private lemma l4BodyPush_per_int {α : Type*} (f : ℝ → α) (hf : ∀ s, f (s + 1) = f s) (k : ℤ) (s : ℝ) :
    f (s + k) = f s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have he : s + ((↑n + 1 : ℤ) : ℝ) = (s + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [he, hf, ih]
  | pred n ih =>
    have he : (s + ((-↑n - 1 : ℤ) : ℝ)) + 1 = s + ((-↑n : ℤ) : ℝ) := by push_cast; ring
    have h1 := hf (s + ((-↑n - 1 : ℤ) : ℝ))
    rw [he, ih] at h1; exact h1.symm

private lemma l4BodyPush_shift_int (f : ℝ → ℝ) (hf : ∀ s, f (s + 1) = f s + 1) (k : ℤ) (s : ℝ) :
    f (s + k) = f s + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have he : s + ((↑n + 1 : ℤ) : ℝ) = (s + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [he, hf, ih]; push_cast; ring
  | pred n ih =>
    have he : (s + ((-↑n - 1 : ℤ) : ℝ)) + 1 = s + ((-↑n : ℤ) : ℝ) := by push_cast; ring
    have h1 := hf (s + ((-↑n - 1 : ℤ) : ℝ))
    rw [he, ih] at h1; push_cast at h1 ⊢; linarith

private lemma l4BodyPush_contDiffOn_fderiv_dir
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p v) U := by
  have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
    hf.fderivWithin hUo.uniqueDiffOn (by simp)
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hfw.congr fun p hp => (fderivWithin_of_isOpen hUo hp).symm
  exact (ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn hfd

private lemma l4BodyPush_fderiv_per_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : ∀ s d, f (s + 1, d) = f (s, d)) (s d : ℝ) :
    fderiv ℝ f (s + 1, d) = fderiv ℝ f (s, d) := by
  have heq : (fun q : ℝ × ℝ => f (q + (1, 0))) = f :=
    funext fun q => by simpa [Prod.add_def] using hf q.1 q.2
  have h := congrArg (fun g : ℝ × ℝ → E => fderiv ℝ g (s, d)) heq
  rw [fderiv_comp_add_right] at h
  simpa [Prod.add_def] using h

lemma l4BodyPush_starVel_periodic (γ : unitCircle → ℂ) (s : ℝ) :
    l4BodyPush_starVel γ (s + 1) = l4BodyPush_starVel γ s := by
  have hper : ∀ u : ℝ, circleParam (u + 1) = circleParam u := fun u => by
    rw [circleParam_add, circleParam_one, mul_one]
  have hd_re : deriv (fun u => (γ (circleParam u)).re) (s + 1) =
      deriv (fun u => (γ (circleParam u)).re) s := by
    have heq : (fun u => (γ (circleParam u)).re) ∘ (fun u => u + 1) =
        fun u => (γ (circleParam u)).re := funext fun u => by simp [hper]
    have h1 := deriv_comp_add_const (fun u => (γ (circleParam u)).re) (1 : ℝ) s
    simpa [Function.comp_def, hper] using h1.symm
  have hd_im : deriv (fun u => (γ (circleParam u)).im) (s + 1) =
      deriv (fun u => (γ (circleParam u)).im) s := by
    have h1 := deriv_comp_add_const (fun u => (γ (circleParam u)).im) (1 : ℝ) s
    simpa [Function.comp_def, hper] using h1.symm
  unfold l4BodyPush_starVel
  rw [hper s, hd_re, hd_im]

lemma l4BodyPush_hasDerivAt_radialDirection_curve {γ : unitCircle → ℂ}
    (hsm : ∀ u, SmoothAt γ u) (hne : ∀ u, γ u ≠ 0) (s : ℝ) :
    let angVel := l4BodyPush_starVel γ s / (2 * Real.pi * ‖γ (circleParam s)‖ ^ 2)
    HasDerivAt (fun u => (radialDirection (γ (circleParam u))).val)
      ((2 * Real.pi * angVel : ℝ) • (Complex.I * (radialDirection (γ (circleParam s))).val)) s := by
  intro angVel
  set z := γ (circleParam s)
  set xr := deriv (fun u => (γ (circleParam u)).re) s
  set yi := deriv (fun u => (γ (circleParam u)).im) s
  have hzne : z ≠ 0 := hne _
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hr_d : HasDerivAt (fun u => (γ (circleParam u)).re) xr s :=
    ((l4BodyPush_contDiff_curve_re hsm).differentiable (by simp) s).hasDerivAt
  have hi_d : HasDerivAt (fun u => (γ (circleParam u)).im) yi s :=
    ((l4BodyPush_contDiff_curve_im hsm).differentiable (by simp) s).hasDerivAt
  have hnorm_eq : ∀ w : ℂ, ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := fun w => by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  have hnorm_d : HasDerivAt (fun u => ‖γ (circleParam u)‖) ((z.re * xr + z.im * yi) / ‖z‖) s := by
    have hsq : HasDerivAt (fun u => (γ (circleParam u)).re ^ 2 + (γ (circleParam u)).im ^ 2)
        (2 * z.re * xr + 2 * z.im * yi) s :=
      ((hr_d.pow 2).add (hi_d.pow 2)).congr_deriv (by ring)
    have hsq_ne : (γ (circleParam s)).re ^ 2 + (γ (circleParam s)).im ^ 2 ≠ 0 := by
      change z.re ^ 2 + z.im ^ 2 ≠ 0; rw [hns]; exact pow_ne_zero 2 hnorm_pos.ne'
    have hrt : HasDerivAt (fun u => ‖γ (circleParam u)‖)
        ((2 * z.re * xr + 2 * z.im * yi) / (2 * Real.sqrt (z.re ^ 2 + z.im ^ 2))) s :=
      (hsq.sqrt hsq_ne).congr_of_eventuallyEq (Eventually.of_forall fun u => hnorm_eq _)
    refine hrt.congr_deriv ?_
    rw [← hnorm_eq z]
    field_simp [hnorm_pos.ne']
  have hre_div : HasDerivAt (fun u => (γ (circleParam u)).re / ‖γ (circleParam u)‖)
      (-z.im * l4BodyPush_starVel γ s / ‖z‖ ^ 3) s := by
    refine (hr_d.div hnorm_d hnorm_pos.ne').congr_deriv ?_
    unfold l4BodyPush_starVel
    change (xr * ‖z‖ - z.re * ((z.re * xr + z.im * yi) / ‖z‖)) / ‖z‖ ^ 2 =
      -z.im * (z.re * yi - z.im * xr) / ‖z‖ ^ 3
    field_simp [hnorm_pos.ne']
    rw [← hns]; ring
  have him_div : HasDerivAt (fun u => (γ (circleParam u)).im / ‖γ (circleParam u)‖)
      (z.re * l4BodyPush_starVel γ s / ‖z‖ ^ 3) s := by
    refine (hi_d.div hnorm_d hnorm_pos.ne').congr_deriv ?_
    unfold l4BodyPush_starVel
    change (yi * ‖z‖ - z.im * ((z.re * xr + z.im * yi) / ‖z‖)) / ‖z‖ ^ 2 =
      z.re * (z.re * yi - z.im * xr) / ‖z‖ ^ 3
    field_simp [hnorm_pos.ne']
    rw [← hns]; ring
  have htc := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s (hre_div.prodMk him_div)
  refine (htc.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def]
    rw [l4BodyPush_radialDirection_val_ne (hne _)]
    apply Complex.ext <;>
      simp only [Complex.equivRealProdCLM_symm_apply, Complex.real_smul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, zero_mul, zero_add, mul_one, sub_zero, div_eq_inv_mul]
  · rw [l4BodyPush_radialDirection_val_ne hzne]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hzn : ‖γ (circleParam s)‖ = ‖z‖ := rfl
    apply Complex.ext <;>
      simp only [ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, zero_add,
        Complex.add_re, Complex.add_im, mul_zero, add_zero, sub_zero, angVel, hzn]
    · field_simp [hpi, hnorm_pos.ne']
    · field_simp [hpi, hnorm_pos.ne']

/-- **Smooth Star-Shaped Angle Lift (`l4BodyPush_exists_starAngleLift`)**:
Integrates `starVel / (2π ‖γ‖²)` to produce a `C^∞` strictly increasing angle lift `α : ℝ → ℝ`
with `α (s + 1) = α s + 1`, `deriv α s > 0`, and `radialDirection (γ (circleParam s)) = circleParam (α s)`. -/
theorem l4BodyPush_exists_starAngleLift
    {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) (hne : ∀ u, γ u ≠ 0)
    (hvel : ∀ s : ℝ, 0 < l4BodyPush_starVel γ s)
    (hcross : ∃ v₀ : unitCircle, radialDirection (γ v₀) = 1 ∧
      ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀) :
    ∃ α : ℝ → ℝ,
      ContDiff ℝ ∞ α ∧
      (∀ s : ℝ, 0 < deriv α s) ∧
      StrictMono α ∧
      (∀ s : ℝ, α (s + 1) = α s + 1) ∧
      (∀ s : ℝ, radialDirection (γ (circleParam s)) = circleParam (α s)) ∧
      Function.Bijective (fun v : unitCircle => radialDirection (γ v)) := by
  obtain ⟨v₀, hv₀, hv₀_uniq⟩ := hcross
  obtain ⟨s₀, _, hs₀⟩ := circleParam_Ico (0 : ℝ) v₀
  let angVel : ℝ → ℝ := fun s => l4BodyPush_starVel γ s / (2 * Real.pi * ‖γ (circleParam s)‖ ^ 2)
  have hns_cd : ContDiff ℝ ∞ (fun s : ℝ => ‖γ (circleParam s)‖ ^ 2) := by
    have heq : (fun s : ℝ => ‖γ (circleParam s)‖ ^ 2) =
        fun s => (γ (circleParam s)).re ^ 2 + (γ (circleParam s)).im ^ 2 := funext fun s => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((l4BodyPush_contDiff_curve_re hsm).pow 2).add ((l4BodyPush_contDiff_curve_im hsm).pow 2)
  have hω_cd : ContDiff ℝ ∞ angVel :=
    (l4BodyPush_contDiff_starVel hsm).div (contDiff_const.mul hns_cd) fun s => by
      have : 0 < ‖γ (circleParam s)‖ := norm_pos_iff.mpr (hne _)
      positivity
  have hω_pos : ∀ s : ℝ, 0 < angVel s := fun s => by
    have : 0 < ‖γ (circleParam s)‖ := norm_pos_iff.mpr (hne _)
    exact div_pos (hvel s) (by positivity)
  have hω_per : ∀ s : ℝ, angVel (s + 1) = angVel s := fun s => by
    dsimp only [angVel]
    rw [l4BodyPush_starVel_periodic, circleParam_add, circleParam_one, mul_one]
  let α : ℝ → ℝ := fun s => ∫ u in s₀..s, angVel u
  have hα_deriv : ∀ s : ℝ, HasDerivAt α (angVel s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hω_cd.continuous.intervalIntegrable s₀ s)
      (hω_cd.continuous.stronglyMeasurableAtFilter _ _) hω_cd.continuous.continuousAt
  have hα_cd : ContDiff ℝ ∞ α := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hα_deriv s).differentiableAt, ?_⟩
    rw [show deriv α = angVel from funext fun s => (hα_deriv s).deriv]
    exact hω_cd
  have hα_dpos : ∀ s : ℝ, 0 < deriv α s := fun s => by
    rw [(hα_deriv s).deriv]; exact hω_pos s
  have hα_mono : StrictMono α := strictMono_of_deriv_pos hα_dpos
  have hα_s₀ : α s₀ = 0 := intervalIntegral.integral_same
  -- Show `(radialDirection (γ (circleParam s))).val = (circleParam (α s)).val` via zero derivative of quotient!
  have hrad_eq : ∀ s : ℝ, radialDirection (γ (circleParam s)) = circleParam (α s) := by
    let eNeg : ℝ → ℂ := fun s => Complex.exp ((-(2 * Real.pi * α s) : ℝ) * Complex.I)
    let q : ℝ → ℂ := fun s => (radialDirection (γ (circleParam s))).val * eNeg s
    have heNeg_d : ∀ s : ℝ, HasDerivAt eNeg ((-(2 * Real.pi * angVel s) : ℝ) * Complex.I * eNeg s) s := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => -(2 * Real.pi * α u)) (-(2 * Real.pi * angVel s)) s :=
        ((hα_deriv s).const_mul (2 * Real.pi)).neg
      have h2 : HasDerivAt (fun u : ℝ => ((-(2 * Real.pi * α u) : ℝ) : ℂ) * Complex.I)
          (((-(2 * Real.pi * angVel s) : ℝ) : ℂ) * Complex.I) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I
      exact (h2.cexp).congr_deriv (by ring)
    have hq_d : ∀ s : ℝ, HasDerivAt q 0 s := fun s => by
      have h1 := l4BodyPush_hasDerivAt_radialDirection_curve hsm hne s
      have h2 := h1.mul (heNeg_d s)
      refine h2.congr_deriv ?_
      change ((2 * Real.pi * angVel s : ℝ) : ℂ) * (Complex.I * (radialDirection (γ (circleParam s))).val) * eNeg s +
        (radialDirection (γ (circleParam s))).val * (((-(2 * Real.pi * angVel s) : ℝ) : ℂ) * Complex.I * eNeg s) = 0
      push_cast; ring
    have hq_const : ∀ s : ℝ, q s = q s₀ := fun s =>
      is_const_of_deriv_eq_zero (fun u => (hq_d u).differentiableAt) (fun u => (hq_d u).deriv) s s₀
    have hqs₀ : q s₀ = 1 := by
      dsimp only [q, eNeg]
      rw [hs₀, hv₀, hα_s₀]
      simp
    intro s
    apply Subtype.ext
    rw [circleParam_val]
    have hqs : (radialDirection (γ (circleParam s))).val *
        Complex.exp ((-(2 * Real.pi * α s) : ℝ) * Complex.I) = 1 := by
      rw [← hqs₀]; exact hq_const s
    have hmul := congrArg (· * Complex.exp ((2 * Real.pi * α s : ℝ) * Complex.I)) hqs
    change (radialDirection (γ (circleParam s))).val *
        Complex.exp ((-(2 * Real.pi * α s) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * α s : ℝ) * Complex.I) =
      1 * Complex.exp ((2 * Real.pi * α s : ℝ) * Complex.I) at hmul
    rw [mul_assoc, ← Complex.exp_add, one_mul] at hmul
    have hzero : ((-(2 * Real.pi * α s) : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * α s : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one] at hmul
    exact hmul
  -- Show `α (s + 1) - α s` is constant `L = 1`:
  have hα_shift_const : ∀ s : ℝ, α (s + 1) - α s = α (s₀ + 1) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun u => α (u + 1) - α u) 0 s := fun s => by
      have h1 : HasDerivAt (fun u => α (u + 1)) (angVel (s + 1)) s := by
        simpa [Function.comp_def, mul_one] using
          (hα_deriv (s + 1)).comp s ((hasDerivAt_id s).add_const (1 : ℝ))
      exact (h1.sub (hα_deriv s)).congr_deriv (by rw [hω_per s, sub_self])
    intro s
    have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s s₀
    change α (s + 1) - α s = α (s₀ + 1) - α s₀ at hc
    rw [hα_s₀, sub_zero] at hc; exact hc
  have hc_one : circleParam (α (s₀ + 1)) = 1 := by
    rw [← hrad_eq (s₀ + 1), circleParam_add, circleParam_one, mul_one, hs₀, hv₀]
  obtain ⟨m, hm_real⟩ := l4BodyPush_circleParam_eq_one_iff.mp hc_one
  have hm_pos : 0 < m := by
    have hlt : (0 : ℝ) < (m : ℝ) := by rw [← hm_real, ← hα_s₀]; exact hα_mono (by linarith)
    exact_mod_cast hlt
  have hm_eq_one : m = 1 := by
    by_contra hne1
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by
      have : (2 : ℤ) ≤ m := by omega
      exact_mod_cast this
    have hmem : (1 : ℝ) ∈ Ioo (α s₀) (α (s₀ + 1)) := by
      rw [hα_s₀, hm_real]; exact ⟨by norm_num, by linarith⟩
    obtain ⟨s₁, hs₁, hαs₁⟩ := intermediate_value_Ioo (by linarith : s₀ ≤ s₀ + 1)
      hα_cd.continuous.continuousOn hmem
    have hv₁ : radialDirection (γ (circleParam s₁)) = 1 := by
      rw [hrad_eq s₁, hαs₁, circleParam_one]
    have hceq : circleParam s₁ = circleParam s₀ := (hv₀_uniq _ hv₁).trans hs₀.symm
    have hclose : |s₁ - s₀| < 1 := by rw [abs_lt]; constructor <;> linarith [hs₁.1, hs₁.2]
    have := (circleParam_eq_of_close hclose).mp hceq
    linarith [hs₁.1]
  have hα_per : ∀ s : ℝ, α (s + 1) = α s + 1 := fun s => by
    have := hα_shift_const s
    rw [hm_real, hm_eq_one, Int.cast_one] at this
    linarith
  have hbij : Function.Bijective (fun v : unitCircle => radialDirection (γ v)) := by
    constructor
    · intro v₁ v₂ hv
      obtain ⟨s₁, hs₁, rfl⟩ := circleParam_Ico (0 : ℝ) v₁
      obtain ⟨s₂, hs₂, rfl⟩ := circleParam_Ico (0 : ℝ) v₂
      change radialDirection (γ (circleParam s₁)) = radialDirection (γ (circleParam s₂)) at hv
      rw [hrad_eq s₁, hrad_eq s₂] at hv
      have hdiff_lt : |α s₁ - α s₂| < 1 := by
        rw [abs_lt]
        have h1 : α s₁ < α (s₂ + 1) := hα_mono (by linarith [hs₁.2, hs₂.1])
        have h2 : α s₂ < α (s₁ + 1) := hα_mono (by linarith [hs₂.2, hs₁.1])
        rw [hα_per] at h1 h2
        constructor <;> linarith
      rw [(hα_mono.injective ((circleParam_eq_of_close hdiff_lt).mp hv))]
    · intro w
      obtain ⟨t, ht, rfl⟩ := circleParam_Ico (α 0) w
      have hmem : t ∈ Icc (α 0) (α 1) := by
        rw [show (1 : ℝ) = 0 + 1 by norm_num, hα_per]; exact ⟨ht.1, ht.2.le⟩
      obtain ⟨s, _, hαs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        hα_cd.continuous.continuousOn hmem
      exact ⟨circleParam s, by change radialDirection (γ (circleParam s)) = _; rw [hrad_eq s, hαs]⟩
  exact ⟨α, hα_cd, hα_dpos, hα_mono, hα_per, hrad_eq, hbij⟩

end StarAngleLift

/-! ## Section 2 — Explicit `C^∞` Star-Shaped Planar Disk Builder with Prescribed Radial Slope -/

section StarShapedDisk

private lemma l4BodyPush_localDiffeoAt_of_cle
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) (x : E) : LocalDiffeoAt e x :=
  LocalDiffeoAt.of_local_inverse
    ⟨OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of e.contDiff, e, e.hasFDerivAt⟩

private lemma l4BodyPush_localDiffeoAt_real2_of_det_pos
    {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : OAI.GeometricTopology.SmoothEmbedding.SmoothNear f p)
    {a b c d : ℝ}
    (h1 : HasFDerivAt (fun q => (f q).1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (h2 : HasFDerivAt (fun q => (f q).2) (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hdet : a * d - b * c ≠ 0) :
    LocalDiffeoAt f p := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfd : HasFDerivAt f L p := h1.prodMk h2
  let Δ := a * d - b * c
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := L
          invFun := fun v => ((d * v.1 - b * v.2) / Δ, (-c * v.1 + a * v.2) / Δ)
          left_inv := fun ⟨x, y⟩ => by
            apply Prod.ext <;> dsimp only [L, Δ] <;> simp only [ContinuousLinearMap.prod_apply,
              add_apply, smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
            · calc (d * (a * x + b * y) - b * (c * x + d * y)) / (a * d - b * c)
                  = (a * d - b * c) / (a * d - b * c) * x := by ring
                _ = x := by rw [div_self hdet, one_mul]
            · calc (-c * (a * x + b * y) + a * (c * x + d * y)) / (a * d - b * c)
                  = (a * d - b * c) / (a * d - b * c) * y := by ring
                _ = y := by rw [div_self hdet, one_mul]
          right_inv := fun ⟨x, y⟩ => by
            apply Prod.ext <;> dsimp only [L, Δ] <;> simp only [ContinuousLinearMap.prod_apply,
              add_apply, smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
            · calc a * ((d * x - b * y) / (a * d - b * c)) + b * ((-c * x + a * y) / (a * d - b * c))
                  = (a * d - b * c) / (a * d - b * c) * x := by ring
                _ = x := by rw [div_self hdet, one_mul]
            · calc c * ((d * x - b * y) / (a * d - b * c)) + d * ((-c * x + a * y) / (a * d - b * c))
                  = (a * d - b * c) / (a * d - b * c) * y := by ring
                _ = y := by rw [div_self hdet, one_mul]
          map_add' := L.map_add
          map_smul' := L.map_smul }
      continuous_toFun := L.continuous
      continuous_invFun := by fun_prop }
  exact LocalDiffeoAt.of_local_inverse ⟨hf, e, hfd⟩

private lemma l4BodyPush_localDiffeoAt_polar (r s : ℝ) (hr : 0 < r) :
    LocalDiffeoAt (fun q : ℝ × ℝ => q.1 • (circleParam q.2).val) (r, s) := by
  have h2 : LocalDiffeoAt (fun q : ℝ × ℝ => (circleParam q.2, q.1)) (r, s) :=
    (l4BodyPush_localDiffeoAt_of_cle (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (r, s)).join
      ((localDiffeoAt_circleParam s).prodMap (LocalDiffeoAt.id r))
  have h3 := (diffeoOn_fromPolar ℂ).localDiffeoAt (circleParam s, r) hr
  exact (h2.join h3).congrNear (Eventually.of_forall fun _ => rfl)

/-- **Star-Shaped Disk with Prescribed Smooth Boundary Radial Slope (`l4BodyPush_starShapedDisk_slope`)**:
Constructs `d_star : ℂ → ℂ` and `ε₀ ∈ (0, 1/8]` such that:
- `DiffeoOn d_star (closedBall 0 (1 + ε₀ / 2))` (in particular `DiffeoOn d_star closedUnitDisk`),
- `d_star z = (1 - κ (radialDirection z) * (1 - ‖z‖)) • γ (radialDirection z)` on `1 - ε₀ ≤ ‖z‖ ≤ 1 + ε₀`,
- `d_star z = c₀ • z` on `‖z‖ ≤ 1/4`,
- `∀ z ∈ ball 0 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_star z = c • γ v`. -/
theorem l4BodyPush_starShapedDisk_slope
    {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) (hne : ∀ u, γ u ≠ 0)
    (hvel : ∀ s : ℝ, 0 < l4BodyPush_starVel γ s)
    (hcross : ∃ v₀ : unitCircle, radialDirection (γ v₀) = 1 ∧
      ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀)
    {κ : unitCircle → ℝ} (hκ_sm : ∀ u, SmoothAt κ u) (hκ_pos : ∀ u, 0 < κ u) :
    ∃ (d_star : ℂ → ℂ) (ε₀ : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      (∀ v : unitCircle, κ v * (2 * ε₀) ≤ 1 / 4) ∧
      DiffeoOn d_star (closedBall (0 : ℂ) (1 + ε₀ / 2)) ∧
      (∀ z : ℂ, 1 - ε₀ ≤ ‖z‖ → ‖z‖ ≤ 1 + ε₀ →
        d_star z = (1 - κ (radialDirection z) * (1 - ‖z‖)) • γ (radialDirection z)) ∧
      (∀ v : unitCircle, d_star v.val = γ v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_star z = c • γ v) := by
  obtain ⟨α, hα_cd, hα_dpos, hα_mono, hα_per, hrad_eq, hbij⟩ :=
    l4BodyPush_exists_starAngleLift hsm hne hvel hcross
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hsm u).continuousAt
  have hκ_cont : Continuous κ := continuous_iff_continuousAt.mpr fun u => (hκ_sm u).continuousAt
  -- Compactness bounds `r_min ≤ ‖γ v‖` and `κ v ≤ κ_max`:
  obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := unitCircle))
    hγ_cont.norm.continuousOn
  set r_min : ℝ := ‖γ u_min‖
  have hr_min_pos : 0 < r_min := norm_pos_iff.mpr (hne u_min)
  have hγ_ge : ∀ v : unitCircle, r_min ≤ ‖γ v‖ := fun v => hu_min (mem_univ v)
  obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := unitCircle))
    hκ_cont.continuousOn
  set κ_max : ℝ := max 1 (κ u_max)
  have hκ_max_ge1 : 1 ≤ κ_max := le_max_left _ _
  have hκ_le : ∀ v : unitCircle, κ v ≤ κ_max := fun v => (hu_max (mem_univ v)).trans (le_max_right _ _)
  let ε₀ : ℝ := 1 / (8 * κ_max)
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hε₀_le : ε₀ ≤ 1 / 8 := by
    dsimp only [ε₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hκε : ∀ v : unitCircle, κ v * (2 * ε₀) ≤ 1 / 4 := fun v => by
    dsimp only [ε₀]
    have h1 : κ v ≤ κ_max := hκ_le v
    have h2 : κ_max * (2 * (1 / (8 * κ_max))) = 1 / 4 := by field_simp [show κ_max ≠ 0 by linarith]; ring
    nlinarith
  let c₀ : ℝ := r_min / 4
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  let ψ : ℝ → ℝ := fun r => Real.smoothTransition ((r - 1 / 4) / (1 / 4))
  let χ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - 2 * ε₀)) / ε₀)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ_0 : ∀ {r}, r ≤ 1 / 4 → ψ r = 0 := fun hr =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ_1 : ∀ {r}, 1 / 2 ≤ r → ψ r = 1 := fun hr =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ_0 : ∀ {r}, r ≤ 1 - 2 * ε₀ → χ r = 0 := fun hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε₀_pos.le)
  have hχ_1 : ∀ {r}, 1 - ε₀ ≤ r → χ r = 1 := fun hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div hε₀_pos).mpr (by linarith))
  have hχ_dnonneg : ∀ r, 0 ≤ deriv χ r := fun r =>
    (Real.smoothTransition.monotone.comp
      (fun _ _ hxy => div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hε₀_pos.le)).deriv_nonneg
  let R : ℝ → unitCircle → ℝ := fun r v =>
    (1 - χ r) * (c₀ * r) + χ r * ((1 - κ v * (1 - r)) * ‖γ v‖)
  -- `R` strictly increasing in `r` on `(0, 1 + ε₀]` with positive `∂_r R`:
  have hR_deriv : ∀ (r : ℝ) (v : unitCircle),
      HasDerivAt (fun x => R x v)
        ((1 - χ r) * c₀ + χ r * (κ v * ‖γ v‖) +
          deriv χ r * ((1 - κ v * (1 - r)) * ‖γ v‖ - c₀ * r)) r := fun r v => by
    have hχd : HasDerivAt χ (deriv χ r) r := (hχ_cd.differentiable (by simp) r).hasDerivAt
    have h1 : HasDerivAt (fun x => (1 - χ x) * (c₀ * x))
        ((-deriv χ r) * (c₀ * r) + (1 - χ r) * c₀) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub hχd |>.congr_deriv (by ring)).mul
        ((hasDerivAt_id r).const_mul c₀ |>.congr_deriv (by ring))
    have h2 : HasDerivAt (fun x => χ x * ((1 - κ v * (1 - x)) * ‖γ v‖))
        (deriv χ r * ((1 - κ v * (1 - r)) * ‖γ v‖) + χ r * (κ v * ‖γ v‖)) r :=
      hχd.mul ((((hasDerivAt_const r (1 : ℝ)).sub
        (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul (κ v))).mul_const ‖γ v‖).congr_deriv
          (by ring))
    exact (h1.add h2).congr_deriv (by ring)
  have hR_dpos : ∀ (r : ℝ) (v : unitCircle), r ≤ 1 + ε₀ → 0 < deriv (fun x => R x v) r := fun r v hr => by
    rw [(hR_deriv r v).deriv]
    have hχ0 := Real.smoothTransition.nonneg ((r - (1 - 2 * ε₀)) / ε₀)
    have hχ1 := Real.smoothTransition.le_one ((r - (1 - 2 * ε₀)) / ε₀)
    have hbase_pos : 0 < (1 - χ r) * c₀ + χ r * (κ v * ‖γ v‖) := by
      have hk_pos : 0 < κ v * ‖γ v‖ := mul_pos (hκ_pos v) (norm_pos_iff.mpr (hne v))
      have hm : 0 < min c₀ (κ v * ‖γ v‖) := lt_min hc₀_pos hk_pos
      nlinarith [min_le_left c₀ (κ v * ‖γ v‖), min_le_right c₀ (κ v * ‖γ v‖)]
    have hterm_nn : 0 ≤ deriv χ r * ((1 - κ v * (1 - r)) * ‖γ v‖ - c₀ * r) := by
      by_cases hlow : r < 1 - 2 * ε₀
      · have hev : χ =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlow) fun x hx => hχ_0 hx.le
        rw [hev.deriv_eq, deriv_const, zero_mul]
      · push Not at hlow
        have hfac : 3 / 4 ≤ 1 - κ v * (1 - r) := by
          have : 1 - r ≤ 2 * ε₀ := by linarith
          nlinarith [hκε v, hκ_pos v]
        have hgap : 0 ≤ (1 - κ v * (1 - r)) * ‖γ v‖ - c₀ * r := by
          dsimp only [c₀]
          nlinarith [hγ_ge v, hr_min_pos, hr, hε₀_le]
        exact mul_nonneg (hχ_dnonneg r) hgap
    linarith
  have hR_mono : ∀ v : unitCircle, StrictMonoOn (fun x => R x v) (Iic (1 + ε₀)) := fun v =>
    strictMonoOn_of_deriv_pos (convex_Iic _)
      (fun x _ => (hR_deriv x v).continuousAt.continuousWithinAt)
      (fun x hx => hR_dpos x v (by rw [interior_Iic] at hx; exact hx.le))
  have hR_pos : ∀ {r : ℝ} (v : unitCircle), 0 < r → r ≤ 1 + ε₀ → 0 < R r v := fun {r} v hr0 hr1 => by
    have h0 : R 0 v = 0 := by
      dsimp only [R]; rw [hχ_0 (by linarith)]; simp
    rw [← h0]
    exact hR_mono v (show (0 : ℝ) ≤ 1 + ε₀ by linarith) hr1 hr0
  -- Angle map `h_ang r u = circleParam ((1 - ψ r) * s + ψ r * α s)` independent of lift `s`:
  let h_raw : ℝ → ℝ → ℝ := fun r s => (1 - ψ r) * s + ψ r * α s
  have hh_per : ∀ (r s : ℝ), h_raw r (s + 1) = h_raw r s + 1 := fun r s => by
    dsimp only [h_raw]; rw [hα_per s]; ring
  have hh_per_int : ∀ (k : ℤ) (r s : ℝ), h_raw r (s + k) = h_raw r s + k := fun k r s =>
    l4BodyPush_shift_int (h_raw r) (hh_per r) k s
  have hh_well : ∀ (r s₁ s₂ : ℝ), circleParam s₁ = circleParam s₂ →
      circleParam (h_raw r s₁) = circleParam (h_raw r s₂) := fun r s₁ s₂ hs => by
    have hsub : circleParam (s₁ - s₂) = 1 := by
      rw [sub_eq_add_neg, circleParam_add, circleParam_neg, hs, mul_inv_cancel]
    obtain ⟨m, hmr⟩ := l4BodyPush_circleParam_eq_one_iff.mp hsub
    rw [show s₁ = s₂ + (m : ℝ) by linarith, hh_per_int m r s₂, circleParam_add, circleParam_int, mul_one]
  let h_ang : ℝ → unitCircle → unitCircle := fun r u =>
    circleParam (h_raw r (argumentLift 0 u))
  have hh_ang_eq : ∀ (r s : ℝ), h_ang r (circleParam s) = circleParam (h_raw r s) := fun r s =>
    hh_well r _ s (circleParam_argumentLift (a := 0) (z := circleParam s))
  have hh_dpos : ∀ (r s : ℝ), 0 < deriv (h_raw r) s := fun r s => by
    have hd : HasDerivAt (h_raw r) ((1 - ψ r) + ψ r * deriv α s) s :=
      (((hasDerivAt_id s).const_mul (1 - ψ r)).add
        (((hα_cd.differentiable (by simp) s).hasDerivAt).const_mul (ψ r))).congr_deriv (by ring)
    rw [hd.deriv]
    have hψ0 : 0 ≤ ψ r := Real.smoothTransition.nonneg _
    have hψ1 : ψ r ≤ 1 := Real.smoothTransition.le_one _
    have hm : 0 < min 1 (deriv α s) := lt_min one_pos (hα_dpos s)
    nlinarith [min_le_left 1 (deriv α s), min_le_right 1 (deriv α s)]
  have hh_mono : ∀ r : ℝ, StrictMono (h_raw r) := fun r => strictMono_of_deriv_pos (hh_dpos r)
  -- Final map `d_star`:
  let d_star : ℂ → ℂ := fun z =>
    if z = 0 then 0 else R ‖z‖ (radialDirection z) • (h_ang ‖z‖ (radialDirection z)).val
  have hd_polar : ∀ {r s : ℝ}, 0 < r →
      d_star (r • (circleParam s).val) = R r (circleParam s) • (circleParam (h_raw r s)).val := fun {r s} hr => by
    have hne_z : r • (circleParam s).val ≠ 0 := smul_ne_zero hr.ne' (unitSphere.ne _)
    have hnm : ‖r • (circleParam s).val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, unitSphere.unit, mul_one]
    have hrd : radialDirection (r • (circleParam s).val) = circleParam s :=
      radialDirection_fromPolar (q := (circleParam s, r)) hr
    dsimp only [d_star]
    rw [ite_eq_right hne_z, hnm, hrd, hh_ang_eq]
  have hd_near0 : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → d_star z = c₀ • z := fun z hz => by
    by_cases h0 : z = 0
    · subst h0; simp [d_star]
    · dsimp only [d_star]
      rw [ite_eq_right h0]
      have hR_eq : R ‖z‖ (radialDirection z) = c₀ * ‖z‖ := by
        dsimp only [R]; rw [hχ_0 (by linarith)]; simp
      have hh_eq : h_ang ‖z‖ (radialDirection z) = radialDirection z := by
        dsimp only [h_ang, h_raw]; rw [hψ_0 hz]; simp [circleParam_argumentLift]
      rw [hR_eq, hh_eq, mul_smul, scale_radialDirection]
  have hd_outer : ∀ z : ℂ, 1 - ε₀ ≤ ‖z‖ → ‖z‖ ≤ 1 + ε₀ →
      d_star z = (1 - κ (radialDirection z) * (1 - ‖z‖)) • γ (radialDirection z) := fun z hz1 hz2 => by
    have hpos : 0 < ‖z‖ := by linarith
    have hne_z : z ≠ 0 := norm_pos_iff.mp hpos
    dsimp only [d_star]
    rw [ite_eq_right hne_z]
    have hR_eq : R ‖z‖ (radialDirection z) = (1 - κ (radialDirection z) * (1 - ‖z‖)) * ‖γ (radialDirection z)‖ := by
      dsimp only [R]; rw [hχ_1 hz1]; simp
    have hh_eq : h_ang ‖z‖ (radialDirection z) = radialDirection (γ (radialDirection z)) := by
      obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) (radialDirection z)
      rw [← hs, hh_ang_eq, hrad_eq s]
      dsimp only [h_raw]; rw [hψ_1 (by linarith)]; simp
    rw [hR_eq, hh_eq, mul_smul, scale_radialDirection]
  have hd_bdy : ∀ v : unitCircle, d_star v.val = γ v := fun v => by
    have h := hd_outer v.val (by rw [v.unit]; linarith) (by rw [v.unit]; linarith)
    rw [v.unit, radialDirection_at] at h
    simpa using h
  -- `LocalDiffeoAt d_star z` on `closedBall 0 (1 + ε₀ / 2)`:
  have hd_ld : ∀ z ∈ closedBall (0 : ℂ) (1 + ε₀ / 2), LocalDiffeoAt d_star z := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 + ε₀ / 2 := mem_closedBall_zero_iff.mp hz
    by_cases hsmall : ‖z‖ < 1 / 4
    · have hev : d_star =ᶠ[𝓝 z] fun w => c₀ • w :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hsmall)
          fun w hw => hd_near0 w hw.le
      let e : ℂ ≃L[ℝ] ℂ :=
        { toLinearEquiv :=
            { toFun := fun w => c₀ • w
              invFun := fun w => c₀⁻¹ • w
              left_inv := fun w => inv_smul_smul₀ hc₀_pos.ne' w
              right_inv := fun w => smul_inv_smul₀ hc₀_pos.ne' w
              map_add' := fun _ _ => smul_add _ _ _
              map_smul' := fun t w => (smul_comm t c₀ w).symm }
          continuous_toFun := continuous_const_smul c₀
          continuous_invFun := continuous_const_smul c₀⁻¹ }
      exact (l4BodyPush_localDiffeoAt_of_cle e z).congrNear hev
    · push Not at hsmall
      have hr_pos : 0 < ‖z‖ := by linarith
      obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) (radialDirection z)
      set r := ‖z‖
      have hz_eq : r • (circleParam s).val = z := by rw [hs]; exact scale_radialDirection z
      let P : ℝ × ℝ → ℂ := fun q => q.1 • (circleParam q.2).val
      let F : ℝ × ℝ → ℝ × ℝ := fun q => (R q.1 (circleParam q.2), h_raw q.1 q.2)
      have hP_ld : LocalDiffeoAt P (r, s) := l4BodyPush_localDiffeoAt_polar r s hr_pos
      have hPR_ld : LocalDiffeoAt P (F (r, s)) :=
        l4BodyPush_localDiffeoAt_polar _ _ (hR_pos _ hr_pos (by linarith))
      have hR_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => R q.1 (circleParam q.2)) := by
        have hκc : ContDiff ℝ ∞ (fun t : ℝ => κ (circleParam t)) :=
          contDiff_iff_contDiffAt.mpr fun t =>
            ((smoothAt_circleParam t).thenComp (hκ_sm _)).contDiffAt
        have hγn : ContDiff ℝ ∞ (fun t : ℝ => ‖γ (circleParam t)‖) := by
          have hns : ContDiff ℝ ∞ (fun t : ℝ => (γ (circleParam t)).re ^ 2 + (γ (circleParam t)).im ^ 2) :=
            ((l4BodyPush_contDiff_curve_re hsm).pow 2).add ((l4BodyPush_contDiff_curve_im hsm).pow 2)
          have hne0 : ∀ t, (γ (circleParam t)).re ^ 2 + (γ (circleParam t)).im ^ 2 ≠ 0 := fun t => by
            have := Complex.normSq_pos.mpr (hne (circleParam t))
            simpa [Complex.normSq_apply, sq] using this.ne'
          have hrew : (fun t : ℝ => ‖γ (circleParam t)‖) =
              fun t => Real.sqrt ((γ (circleParam t)).re ^ 2 + (γ (circleParam t)).im ^ 2) :=
            funext fun t => by
              rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
          rw [hrew]; exact hns.sqrt hne0
        exact ((contDiff_const.sub (hχ_cd.comp contDiff_fst)).mul (contDiff_const.mul contDiff_fst)).add
          ((hχ_cd.comp contDiff_fst).mul
            (((contDiff_const.sub ((hκc.comp contDiff_snd).mul (contDiff_const.sub contDiff_fst)))).mul
              (hγn.comp contDiff_snd)))
      have hh_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => h_raw q.1 q.2) :=
        ((contDiff_const.sub (hψ_cd.comp contDiff_fst)).mul contDiff_snd).add
          ((hψ_cd.comp contDiff_fst).mul (hα_cd.comp contDiff_snd))
      have hF_cd : ContDiff ℝ ∞ F := hR_cd.prodMk hh_cd
      have hF_ld : LocalDiffeoAt F (r, s) := by
        set a := deriv (fun x => R x (circleParam s)) r
        set b := deriv (fun t => R r (circleParam t)) s
        set c := deriv (fun x => h_raw x s) r
        set d := deriv (h_raw r) s
        have h1_d := ((hR_cd.differentiable (by simp) (r, s)).hasFDerivAt)
        have h1 : HasFDerivAt (fun q => (F q).1)
            (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) := by
          refine h1_d.congr_fderiv (ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_)
          have ha : fderiv ℝ (fun q : ℝ × ℝ => R q.1 (circleParam q.2)) (r, s) (1, 0) = a := by
            have hcomp := h1_d.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r s))
            exact hcomp.deriv.symm
          have hb : fderiv ℝ (fun q : ℝ × ℝ => R q.1 (circleParam q.2)) (r, s) (0, 1) = b := by
            have hcomp := h1_d.comp_hasDerivAt s ((hasDerivAt_const s r).prodMk (hasDerivAt_id s))
            exact hcomp.deriv.symm
          have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          change fderiv ℝ (fun q : ℝ × ℝ => R q.1 (circleParam q.2)) (r, s) (x, y) = _
          conv_lhs => rw [hxy, map_add, map_smul, map_smul, ha, hb]
          simp [mul_comm]
        have h2_d := ((hh_cd.differentiable (by simp) (r, s)).hasFDerivAt)
        have h2 : HasFDerivAt (fun q => (F q).2)
            (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) := by
          refine h2_d.congr_fderiv (ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_)
          have hc : fderiv ℝ (fun q : ℝ × ℝ => h_raw q.1 q.2) (r, s) (1, 0) = c := by
            have hcomp := h2_d.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r s))
            exact hcomp.deriv.symm
          have hd' : fderiv ℝ (fun q : ℝ × ℝ => h_raw q.1 q.2) (r, s) (0, 1) = d := by
            have hcomp := h2_d.comp_hasDerivAt s ((hasDerivAt_const s r).prodMk (hasDerivAt_id s))
            exact hcomp.deriv.symm
          have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          change fderiv ℝ (fun q : ℝ × ℝ => h_raw q.1 q.2) (r, s) (x, y) = _
          conv_lhs => rw [hxy, map_add, map_smul, map_smul, hc, hd']
          simp [mul_comm]
        have ha_pos : 0 < a := hR_dpos r (circleParam s) (by linarith)
        have hd_pos : 0 < d := hh_dpos r s
        have hbc : b * c = 0 := by
          by_cases hr_half : r ≤ 1 / 2
          · have hb0 : b = 0 := by
              have hconst : (fun t => R r (circleParam t)) = fun _ => c₀ * r := funext fun t => by
                dsimp only [R]; rw [hχ_0 (by linarith)]; simp
              change deriv (fun t => R r (circleParam t)) s = 0
              rw [hconst, deriv_const]
            rw [hb0, zero_mul]
          · push Not at hr_half
            have hc0 : c = 0 := by
              have hev : (fun x => h_raw x s) =ᶠ[𝓝 r] fun _ => α s :=
                Filter.eventually_of_mem (Ioi_mem_nhds hr_half) fun x hx => by
                  dsimp only [h_raw]; rw [hψ_1 hx.le]; simp
              change deriv (fun x => h_raw x s) r = 0
              rw [hev.deriv_eq, deriv_const]
            rw [hc0, mul_zero]
        exact l4BodyPush_localDiffeoAt_real2_of_det_pos
          (OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of hF_cd) h1 h2
          (by rw [hbc, sub_zero]; exact (mul_pos ha_pos hd_pos).ne')
      have hev_comp : (d_star ∘ P) =ᶠ[𝓝 (r, s)] (P ∘ F) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hr_pos)
          fun q hq => hd_polar hq
      have hcomp_ld : LocalDiffeoAt (d_star ∘ P) (r, s) := (hF_ld.join hPR_ld).congrNear hev_comp
      rw [← hz_eq]
      exact LocalDiffeoAt.of_comp_localDiffeoAt (f := P) hcomp_ld hP_ld
  -- Global injectivity on `closedBall 0 (1 + ε₀ / 2)`:
  have hd_inj : InjOn d_star (closedBall (0 : ℂ) (1 + ε₀ / 2)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hn₁ : ‖z₁‖ ≤ 1 + ε₀ := (mem_closedBall_zero_iff.mp hz₁).trans (by linarith)
    have hn₂ : ‖z₂‖ ≤ 1 + ε₀ := (mem_closedBall_zero_iff.mp hz₂).trans (by linarith)
    have hnorm_d : ∀ z : ℂ, ‖z‖ ≤ 1 + ε₀ → ‖d_star z‖ = if z = 0 then 0 else R ‖z‖ (radialDirection z) := by
      intro z hz
      by_cases h0 : z = 0
      · subst h0; simp [d_star]
      · dsimp only [d_star]; rw [ite_eq_right h0, ite_eq_right h0, norm_smul, unitSphere.unit, mul_one,
          Real.norm_of_nonneg (hR_pos _ (norm_pos_iff.mpr h0) hz).le]
    by_cases h01 : z₁ = 0
    · subst h01
      by_contra h02
      have hpos : 0 < ‖d_star z₂‖ := by
        rw [hnorm_d z₂ hn₂, ite_eq_right (Ne.symm h02)]; exact hR_pos _ (norm_pos_iff.mpr (Ne.symm h02)) hn₂
      have : d_star 0 = 0 := by simp [d_star]
      rw [← heq, this, norm_zero] at hpos; linarith
    · by_cases h02 : z₂ = 0
      · subst h02
        have hpos : 0 < ‖d_star z₁‖ := by
          rw [hnorm_d z₁ hn₁, ite_eq_right h01]; exact hR_pos _ (norm_pos_iff.mpr h01) hn₁
        have : d_star 0 = 0 := by simp [d_star]
        rw [heq, this, norm_zero] at hpos; linarith
      · have hR1_pos : 0 < R ‖z₁‖ (radialDirection z₁) := hR_pos _ (norm_pos_iff.mpr h01) hn₁
        have hR2_pos : 0 < R ‖z₂‖ (radialDirection z₂) := hR_pos _ (norm_pos_iff.mpr h02) hn₂
        have hReq : R ‖z₁‖ (radialDirection z₁) = R ‖z₂‖ (radialDirection z₂) := by
          have := congrArg norm heq
          rwa [hnorm_d z₁ hn₁, hnorm_d z₂ hn₂, ite_eq_right h01, ite_eq_right h02] at this
        have hang_eq : h_ang ‖z₁‖ (radialDirection z₁) = h_ang ‖z₂‖ (radialDirection z₂) := by
          have hd1 : d_star z₁ = R ‖z₁‖ (radialDirection z₁) • (h_ang ‖z₁‖ (radialDirection z₁)).val := by
            dsimp only [d_star]; rw [ite_eq_right h01]
          have hd2 : d_star z₂ = R ‖z₂‖ (radialDirection z₂) • (h_ang ‖z₂‖ (radialDirection z₂)).val := by
            dsimp only [d_star]; rw [ite_eq_right h02]
          rw [hd1, hd2, hReq] at heq
          exact Subtype.ext (smul_right_injective ℂ hR2_pos.ne' heq)
        have hR_ge_c0 : ∀ (r : ℝ) (v : unitCircle), r ≤ 1 + ε₀ → c₀ * r ≤ R r v := fun r v hr => by
          by_cases hl : r ≤ 1 - 2 * ε₀
          · dsimp only [R]; rw [hχ_0 hl]; simp
          · push Not at hl
            have hχ0 := Real.smoothTransition.nonneg ((r - (1 - 2 * ε₀)) / ε₀)
            have hfac : 3 / 4 ≤ 1 - κ v * (1 - r) := by nlinarith [hκε v, hκ_pos v]
            have hgap : c₀ * r ≤ (1 - κ v * (1 - r)) * ‖γ v‖ := by
              dsimp only [c₀]; nlinarith [hγ_ge v, hr_min_pos, hr, hε₀_le]
            dsimp only [R]; nlinarith
        by_cases h1 : ‖z₁‖ ≤ 1 / 2
        · have hR1_eq : R ‖z₁‖ (radialDirection z₁) = c₀ * ‖z₁‖ := by
            dsimp only [R]; rw [hχ_0 (by linarith)]; simp
          have h2 : ‖z₂‖ ≤ 1 / 2 := by
            by_contra hgt; push Not at hgt
            have := hR_ge_c0 ‖z₂‖ (radialDirection z₂) hn₂
            nlinarith
          have hR2_eq : R ‖z₂‖ (radialDirection z₂) = c₀ * ‖z₂‖ := by
            dsimp only [R]; rw [hχ_0 (by linarith)]; simp
          have hnm_eq : ‖z₁‖ = ‖z₂‖ := mul_left_cancel₀ hc₀_pos.ne' (hR1_eq.symm.trans (hReq.trans hR2_eq))
          rw [hnm_eq] at hang_eq
          obtain ⟨s₁, hs₁, hcs₁⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₁)
          obtain ⟨s₂, hs₂, hcs₂⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₂)
          rw [← hcs₁, ← hcs₂, hh_ang_eq, hh_ang_eq] at hang_eq
          have hdl : |h_raw ‖z₂‖ s₁ - h_raw ‖z₂‖ s₂| < 1 := by
            rw [abs_lt]
            have ha := hh_mono ‖z₂‖ (show s₁ < s₂ + 1 by linarith [hs₁.2, hs₂.1])
            have hb := hh_mono ‖z₂‖ (show s₂ < s₁ + 1 by linarith [hs₂.2, hs₁.1])
            rw [hh_per] at ha hb; constructor <;> linarith
          have hs_eq := (hh_mono ‖z₂‖).injective ((circleParam_eq_of_close hdl).mp hang_eq)
          have hrd_eq : radialDirection z₁ = radialDirection z₂ := by rw [← hcs₁, ← hcs₂, hs_eq]
          rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hnm_eq, hrd_eq]
        · push Not at h1
          have h2 : 1 / 2 < ‖z₂‖ := by
            by_contra hle; push Not at hle
            have hR2_eq : R ‖z₂‖ (radialDirection z₂) = c₀ * ‖z₂‖ := by
              dsimp only [R]; rw [hχ_0 (by linarith)]; simp
            have := hR_ge_c0 ‖z₁‖ (radialDirection z₁) hn₁
            nlinarith
          have ha1 : h_ang ‖z₁‖ (radialDirection z₁) = radialDirection (γ (radialDirection z₁)) := by
            obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₁)
            rw [← hs, hh_ang_eq, hrad_eq s]; dsimp only [h_raw]; rw [hψ_1 h1.le]; simp
          have ha2 : h_ang ‖z₂‖ (radialDirection z₂) = radialDirection (γ (radialDirection z₂)) := by
            obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₂)
            rw [← hs, hh_ang_eq, hrad_eq s]; dsimp only [h_raw]; rw [hψ_1 h2.le]; simp
          rw [ha1, ha2] at hang_eq
          have hrd_eq : radialDirection z₁ = radialDirection z₂ := hbij.1 hang_eq
          rw [hrd_eq] at hReq
          have hnm_eq : ‖z₁‖ = ‖z₂‖ := (hR_mono (radialDirection z₂)).injOn hn₁ hn₂ hReq
          rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hnm_eq, hrd_eq]
  -- Strict star-shaped interior on `ball 0 1`:
  have hd_int : ∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_star z = c • γ v := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases h0 : z = 0
    · subst h0; exact ⟨0, 1, le_rfl, one_pos, by simp [d_star]⟩
    · by_cases hhalf : 1 / 2 ≤ ‖z‖
      · set v := radialDirection z
        have hR_lt : R ‖z‖ v < ‖γ v‖ := by
          have hR1 : R 1 v = ‖γ v‖ := by dsimp only [R]; rw [hχ_1 (by linarith)]; simp
          rw [← hR1]
          exact hR_mono v (show ‖z‖ ≤ 1 + ε₀ by linarith) (show (1 : ℝ) ≤ 1 + ε₀ by linarith) hzn
        have hR_nn : 0 ≤ R ‖z‖ v := (hR_pos v (norm_pos_iff.mpr h0) (by linarith)).le
        have hγ_pos : 0 < ‖γ v‖ := norm_pos_iff.mpr (hne v)
        refine ⟨R ‖z‖ v / ‖γ v‖, v, div_nonneg hR_nn hγ_pos.le, (div_lt_one hγ_pos).mpr hR_lt, ?_⟩
        dsimp only [d_star]; rw [ite_eq_right h0]
        have ha : h_ang ‖z‖ v = radialDirection (γ v) := by
          obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) v
          rw [← hs, hh_ang_eq, hrad_eq s]; dsimp only [h_raw]; rw [hψ_1 hhalf]; simp
        change R ‖z‖ v • (h_ang ‖z‖ v).val = (R ‖z‖ v / ‖γ v‖) • γ v
        rw [ha, l4BodyPush_radialDirection_val_ne (hne v), smul_smul, div_eq_mul_inv]
      · push Not at hhalf
        have hdw_ne : d_star z ≠ 0 := by
          dsimp only [d_star]; rw [ite_eq_right h0]
          exact smul_ne_zero (hR_pos _ (norm_pos_iff.mpr h0) (by linarith)).ne' (unitSphere.ne _)
        obtain ⟨v, hv⟩ := hbij.2 (radialDirection (d_star z))
        have hR_eq : R ‖z‖ (radialDirection z) = c₀ * ‖z‖ := by
          dsimp only [R]; rw [hχ_0 (by linarith)]; simp
        have hnorm_dz : ‖d_star z‖ = c₀ * ‖z‖ := by
          dsimp only [d_star]; rw [ite_eq_right h0, hR_eq, norm_smul, unitSphere.unit, mul_one,
            Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (norm_nonneg z))]
        have hγ_pos : 0 < ‖γ v‖ := norm_pos_iff.mpr (hne v)
        have hlt : ‖d_star z‖ < ‖γ v‖ := by
          rw [hnorm_dz]; dsimp only [c₀]; nlinarith [hγ_ge v, hr_min_pos]
        refine ⟨‖d_star z‖ / ‖γ v‖, v, div_nonneg (norm_nonneg _) hγ_pos.le,
          (div_lt_one hγ_pos).mpr hlt, ?_⟩
        calc d_star z = ‖d_star z‖ • (radialDirection (d_star z)).val := (scale_radialDirection _).symm
          _ = ‖d_star z‖ • (radialDirection (γ v)).val := by rw [← hv]
          _ = (‖d_star z‖ / ‖γ v‖) • γ v := by
              rw [l4BodyPush_radialDirection_val_ne (hne v), smul_smul, div_eq_mul_inv]
  exact ⟨d_star, ε₀, hε₀_pos, hε₀_le, hκε, ⟨hd_ld, hd_inj⟩, hd_outer, hd_bdy, hd_int⟩

/-! ## Section 3 — Exact Two-Sided Smooth Collar Blend (`l4BodyPush_starShapedDisk_with_collar`) -/

/-- Inner product in `ℂ ≅ ℝ²`. -/
private def l4cDot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private lemma l4cDot_add_right (u v w : ℂ) : l4cDot u (v + w) = l4cDot u v + l4cDot u w := by
  simp [l4cDot]; ring

private lemma l4cDot_sub_right (u v w : ℂ) : l4cDot u (v - w) = l4cDot u v - l4cDot u w := by
  simp [l4cDot]; ring

private lemma l4cDot_smul_right (u : ℂ) (c : ℝ) (v : ℂ) : l4cDot u (c • v) = c * l4cDot u v := by
  simp [l4cDot, Complex.real_smul]; ring

private lemma l4cDot_abs_le (u v : ℂ) : |l4cDot u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : (l4cDot u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [l4cDot, Complex.normSq_apply]
    nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
  exact abs_le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Smooth inward normal vector `n_in(s) = (-y'(s), x'(s))` along `γ(circleParam s)`. -/
private def l4cNormal (γ : unitCircle → ℂ) (s : ℝ) : ℂ :=
  toComplex (-deriv (fun u => (γ (circleParam u)).im) s) (deriv (fun u => (γ (circleParam u)).re) s)

private lemma l4cNormal_dot_neg_curve (γ : unitCircle → ℂ) (s : ℝ) :
    l4cDot (l4cNormal γ s) (-(γ (circleParam s))) = l4BodyPush_starVel γ s := by
  simp [l4cDot, l4cNormal, l4BodyPush_starVel]; ring

private lemma l4cNormal_dot_tangent (γ : unitCircle → ℂ) (s : ℝ) :
    l4cDot (l4cNormal γ s)
      (toComplex (deriv (fun u => (γ (circleParam u)).re) s)
        (deriv (fun u => (γ (circleParam u)).im) s)) = 0 := by
  simp [l4cDot, l4cNormal]; ring

set_option maxHeartbeats 1200000 in
/-- **Exact Two-Sided Smooth Collar Blend (`l4BodyPush_starShapedDisk_with_collar`)**:
Given a star-shaped closed curve `γ` and ANY smooth two-sided collar `Φ_col : unitCircle × ℝ → ℂ`
matching `γ` at `d = 0` with strictly inward derivative `V(v) = ∂_d Φ_col(v, 0)`
(`l4BodyPush_inwardDot γ Φ_col s > 0`), produces `d_fin : ℂ → ℂ` such that:
1. `DiffeoOn d_fin closedUnitDisk`,
2. `∀ᶠ z in 𝓝ˢ unitCircleSet, d_fin z = Φ_col (radialDirection z, 1 - ‖z‖)`,
3. `∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_fin z = c • γ v`. -/
theorem l4BodyPush_starShapedDisk_with_collar
    {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) (hne : ∀ u, γ u ≠ 0)
    (hvel : ∀ s : ℝ, 0 < l4BodyPush_starVel γ s)
    (hcross : ∃ v₀ : unitCircle, radialDirection (γ v₀) = 1 ∧
      ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀)
    {Φ_col : unitCircle × ℝ → ℂ}
    (hΦ_sm : ∀ (v : unitCircle) (d : ℝ), |d| < 1 / 2 → SmoothAt Φ_col (v, d))
    (hΦ_0 : ∀ v : unitCircle, Φ_col (v, 0) = γ v)
    (hΦ_in : ∀ s : ℝ,
      0 < (-deriv (fun u => (γ (circleParam u)).im) s) *
            deriv (fun d => (Φ_col (circleParam s, d)).re) 0 +
          deriv (fun u => (γ (circleParam u)).re) s *
            deriv (fun d => (Φ_col (circleParam s, d)).im) 0) :
    ∃ d_fin : ℂ → ℂ,
      DiffeoOn d_fin closedUnitDisk ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet, d_fin z = Φ_col (radialDirection z, 1 - ‖z‖)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_fin z = c • γ v) := by
  classical
  -- Periodic helper functions on `ℝ`:
  let c₁_r : ℝ → ℝ := l4BodyPush_starVel γ
  let c₂_r : ℝ → ℝ := fun s =>
    (-deriv (fun u => (γ (circleParam u)).im) s) *
      deriv (fun d => (Φ_col (circleParam s, d)).re) 0 +
    deriv (fun u => (γ (circleParam u)).re) s *
      deriv (fun d => (Φ_col (circleParam s, d)).im) 0
  have hΦ_cd_strip : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ_col (circleParam p.1, p.2))
      (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    intro p hp
    have hsm_p : SmoothAt (fun q : ℝ × ℝ => Φ_col (circleParam q.1, q.2)) p :=
      (((SmoothAt.fst p).thenComp (smoothAt_circleParam p.1)).mk (SmoothAt.snd p)).thenComp
        (hΦ_sm (circleParam p.1) p.2 (abs_lt.mpr (by constructor <;> linarith [hp.2.1, hp.2.2])))
    exact hsm_p.contDiffAt.contDiffWithinAt
  have hopen_st : IsOpen (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hc₂_cd : ContDiff ℝ ∞ c₂_r := by
    have hre := (contDiff_infty_iff_deriv.mp (l4BodyPush_contDiff_curve_re hsm)).2
    have him := (contDiff_infty_iff_deriv.mp (l4BodyPush_contDiff_curve_im hsm)).2
    have hdΦ_re : ContDiff ℝ ∞ (fun s : ℝ => deriv (fun d => (Φ_col (circleParam s, d)).re) 0) := by
      have hre2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (Φ_col (circleParam p.1, p.2)).re)
          (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
        Complex.reCLM.contDiff.comp_contDiffOn hΦ_cd_strip
      have hdir := l4BodyPush_contDiffOn_fderiv_dir hopen_st hre2 (0, 1)
      have hev : (fun s : ℝ => deriv (fun d => (Φ_col (circleParam s, d)).re) 0) =
          fun s => fderiv ℝ (fun p : ℝ × ℝ => (Φ_col (circleParam p.1, p.2)).re) (s, 0) (0, 1) := by
        funext s
        have hmem : (s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨trivial, by norm_num, by norm_num⟩
        have hd := ((hre2.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
        exact (hd.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0))).deriv
      rw [hev]
      exact contDiffOn_univ.mp (hdir.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s _ => ⟨trivial, by norm_num, by norm_num⟩)
    have hdΦ_im : ContDiff ℝ ∞ (fun s : ℝ => deriv (fun d => (Φ_col (circleParam s, d)).im) 0) := by
      have him2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (Φ_col (circleParam p.1, p.2)).im)
          (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
        Complex.imCLM.contDiff.comp_contDiffOn hΦ_cd_strip
      have hdir := l4BodyPush_contDiffOn_fderiv_dir hopen_st him2 (0, 1)
      have hev : (fun s : ℝ => deriv (fun d => (Φ_col (circleParam s, d)).im) 0) =
          fun s => fderiv ℝ (fun p : ℝ × ℝ => (Φ_col (circleParam p.1, p.2)).im) (s, 0) (0, 1) := by
        funext s
        have hmem : (s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨trivial, by norm_num, by norm_num⟩
        have hd := ((him2.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
        exact (hd.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0))).deriv
      rw [hev]
      exact contDiffOn_univ.mp (hdir.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s _ => ⟨trivial, by norm_num, by norm_num⟩)
    exact (him.neg.mul hdΦ_re).add (hre.mul hdΦ_im)
  have hc₂_per : ∀ s, c₂_r (s + 1) = c₂_r s := fun s => by
    have hper : ∀ u, circleParam (u + 1) = circleParam u := fun u => by
      rw [circleParam_add, circleParam_one, mul_one]
    have hd_re : deriv (fun u => (γ (circleParam u)).re) (s + 1) =
        deriv (fun u => (γ (circleParam u)).re) s := by
      simpa [Function.comp_def, hper] using (deriv_comp_add_const (fun u => (γ (circleParam u)).re) 1 s).symm
    have hd_im : deriv (fun u => (γ (circleParam u)).im) (s + 1) =
        deriv (fun u => (γ (circleParam u)).im) s := by
      simpa [Function.comp_def, hper] using (deriv_comp_add_const (fun u => (γ (circleParam u)).im) 1 s).symm
    dsimp only [c₂_r]; rw [hper s, hd_re, hd_im]
  let κ_r : ℝ → ℝ := fun s => c₂_r s / c₁_r s
  have hκ_r_cd : ContDiff ℝ ∞ κ_r :=
    hc₂_cd.div (l4BodyPush_contDiff_starVel hsm) fun s => (hvel s).ne'
  have hκ_r_per : ∀ s, κ_r (s + 1) = κ_r s := fun s => by
    dsimp only [κ_r, c₁_r]; rw [hc₂_per, l4BodyPush_starVel_periodic]
  have hκ_r_well : ∀ s₁ s₂, circleParam s₁ = circleParam s₂ → κ_r s₁ = κ_r s₂ := fun s₁ s₂ hs => by
    have hsub : circleParam (s₁ - s₂) = 1 := by
      rw [sub_eq_add_neg, circleParam_add, circleParam_neg, hs, mul_inv_cancel]
    obtain ⟨m, hmr⟩ := l4BodyPush_circleParam_eq_one_iff.mp hsub
    rw [show s₁ = s₂ + (m : ℝ) by linarith, l4BodyPush_per_int κ_r hκ_r_per m s₂]
  let κ : unitCircle → ℝ := fun v => κ_r (argumentLift 0 v)
  have hκ_eq : ∀ s, κ (circleParam s) = κ_r s := fun s =>
    hκ_r_well _ s (circleParam_argumentLift (a := 0) (z := circleParam s))
  have hκ_sm : ∀ v, SmoothAt κ v := fun v => by
    by_cases hv : v = circleParam 0
    · have hne_half : v ≠ circleParam (1 / 2) := by
        rw [hv]; intro h
        have := (circleParam_eq_of_close (by norm_num : |(0 : ℝ) - 1 / 2| < 1)).mp h
        norm_num at this
      have hev : κ =ᶠ[𝓝 v] fun u => κ_r (argumentLift (1 / 2) u) :=
        Eventually.of_forall fun u => hκ_r_well _ _
          ((circleParam_argumentLift (a := 0) (z := u)).trans (circleParam_argumentLift (a := 1 / 2) (z := u)).symm)
      exact ((smoothAt_argumentLift hne_half).thenComp (SmoothAt.of_contDiff hκ_r_cd)).congrOfEqOnNhd hev
    · exact (smoothAt_argumentLift hv).thenComp (SmoothAt.of_contDiff hκ_r_cd)
  have hκ_pos : ∀ v, 0 < κ v := fun v => div_pos (hΦ_in _) (hvel _)
  -- Base star-shaped disk `d_star` with exact normal slope `κ`:
  obtain ⟨d_star, ε₀, hε₀_pos, hε₀_le, _, hd_star_diffeo, hd_star_outer, _, hd_star_int⟩ :=
    l4BodyPush_starShapedDisk_slope hsm hne hvel hcross hκ_sm hκ_pos
  obtain ⟨α, hα_cd, hα_dpos, hα_mono, hα_per, hrad_eq, hbij⟩ :=
    l4BodyPush_exists_starAngleLift hsm hne hvel hcross
  -- Define Taylor remainder `g(s, d) := Φ_col(circleParam s, d) - γ(circleParam s) - d • V(s)` on `|d| ≤ 1/4`:
  let γ_r : ℝ → ℂ := fun s => γ (circleParam s)
  let γ'_r : ℝ → ℂ := fun s =>
    toComplex (deriv (fun u => (γ_r u).re) s) (deriv (fun u => (γ_r u).im) s)
  let V_r : ℝ → ℂ := fun s =>
    toComplex (deriv (fun d => (Φ_col (circleParam s, d)).re) 0)
      (deriv (fun d => (Φ_col (circleParam s, d)).im) 0)
  let Φ_r : ℝ × ℝ → ℂ := fun p => Φ_col (circleParam p.1, p.2)
  have hγ_r_cd : ContDiff ℝ ∞ γ_r :=
    contDiff_iff_contDiffAt.mpr fun s => ((smoothAt_circleParam s).thenComp (hsm _)).contDiffAt
  have hγ'_r_cd : ContDiff ℝ ∞ γ'_r :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_infty_iff_deriv.mp (l4BodyPush_contDiff_curve_re hsm)).2.prodMk
        (contDiff_infty_iff_deriv.mp (l4BodyPush_contDiff_curve_im hsm)).2)
  have hγ'_r_hasDeriv : ∀ s, HasDerivAt γ_r (γ'_r s) s := fun s =>
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s
      (((l4BodyPush_contDiff_curve_re hsm).differentiable (by simp) s).hasDerivAt.prodMk
        ((l4BodyPush_contDiff_curve_im hsm).differentiable (by simp) s).hasDerivAt)
  have hΦ_r_hasDeriv_d : ∀ (s d : ℝ), |d| < 1 / 2 →
      HasDerivAt (fun x => Φ_r (s, x))
        (fderiv ℝ Φ_r (s, d) (0, 1)) d := fun s d hd => by
    have hmem : (s, d) ∈ (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) : Set (ℝ × ℝ)) :=
      ⟨trivial, by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
    have hfd := ((hΦ_cd_strip.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt d ((hasDerivAt_const d s).prodMk (hasDerivAt_id d))
  have hV_r_eq : ∀ s, fderiv ℝ Φ_r (s, 0) (0, 1) = V_r s := fun s => by
    have h := hΦ_r_hasDeriv_d s 0 (by norm_num)
    apply Complex.ext
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h).deriv.symm
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h).deriv.symm
  have hV_r_cd : ContDiff ℝ ∞ V_r := by
    have hdir := l4BodyPush_contDiffOn_fderiv_dir hopen_st hΦ_cd_strip (0, 1)
    exact contDiffOn_univ.mp ((hdir.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun s _ => ⟨trivial, by norm_num, by norm_num⟩).congr fun s _ => (hV_r_eq s).symm)
  -- Compact uniform bounds over `[0, 1] × [-1/4, 1/4]` (hence over ALL `ℝ × [-1/4, 1/4]` by 1-periodicity!):
  let K_box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 4 : ℝ) (1 / 4)
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K_box ⊆ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := fun p hp =>
    ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  -- Second derivative bound `‖∂²_d Φ_r‖ ≤ M₂` and mixed/s derivative bounds:
  let d1_Φ : ℝ × ℝ → ℂ := fun p => fderiv ℝ Φ_r p (1, 0)
  let d2_Φ : ℝ × ℝ → ℂ := fun p => fderiv ℝ Φ_r p (0, 1)
  have hd1_cd : ContDiffOn ℝ ∞ d1_Φ (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    l4BodyPush_contDiffOn_fderiv_dir hopen_st hΦ_cd_strip (1, 0)
  have hd2_cd : ContDiffOn ℝ ∞ d2_Φ (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    l4BodyPush_contDiffOn_fderiv_dir hopen_st hΦ_cd_strip (0, 1)
  have hd1_dd_cd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ d1_Φ p (0, 1)) (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    l4BodyPush_contDiffOn_fderiv_dir hopen_st hd1_cd (0, 1)
  have hd2_dd_cd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ d2_Φ p (0, 1)) (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    l4BodyPush_contDiffOn_fderiv_dir hopen_st hd2_cd (0, 1)
  have hper_shift : ∀ (f : ℝ × ℝ → ℂ), (∀ s d, f (s + 1, d) = f (s, d)) →
      ∀ s d, ∃ s' ∈ Icc (0 : ℝ) 1, f (s, d) = f (s', d) := fun f hf s d => by
    refine ⟨s - ⌊s⌋, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    conv_lhs => rw [show s = (s - ⌊s⌋) + (⌊s⌋ : ℤ) by ring]
    exact l4BodyPush_per_int (fun t => f (t, d)) (fun t => hf t d) ⌊s⌋ (s - ⌊s⌋)
  have hΦ_r_per : ∀ s d, Φ_r (s + 1, d) = Φ_r (s, d) := fun s d => by
    dsimp only [Φ_r]; rw [circleParam_add, circleParam_one, mul_one]
  have hd2_per : ∀ s d, d2_Φ (s + 1, d) = d2_Φ (s, d) := fun s d =>
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L (0, 1)) (l4BodyPush_fderiv_per_fst Φ_r hΦ_r_per s d)
  have hd1_per : ∀ s d, d1_Φ (s + 1, d) = d1_Φ (s, d) := fun s d =>
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L (1, 0)) (l4BodyPush_fderiv_per_fst Φ_r hΦ_r_per s d)
  -- Extract finite positive bounds `B_st, c2_min, c1_min, v_min, M_all`:
  obtain ⟨B_β, hB_β⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.continuous.continuousOn
  have hβ_deriv_bd : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ max 1 B_β := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (show |deriv Real.smoothTransition x| ≤ B_β by simpa [Real.norm_eq_abs] using hB_β x hx).trans (le_max_right _ _)
    · rcases not_and_or.mp hx with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
  set L_β : ℝ := max 1 B_β
  have hL_β_pos : 0 < L_β := by positivity
  -- Lower bounds on `c₁_r`, `c₂_r`, `‖γ'_r‖`, `‖γ_r‖`, `deriv α`:
  obtain ⟨sc2, _, hsc2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hc₂_cd.continuous.continuousOn
  set m₂ : ℝ := c₂_r sc2
  have hm₂_pos : 0 < m₂ := hΦ_in sc2
  have hc₂_ge : ∀ s : ℝ, m₂ ≤ c₂_r s := fun s => by
    have hfl : s - ⌊s⌋ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have heq : c₂_r s = c₂_r (s - ⌊s⌋) := by
      conv_lhs => rw [show s = (s - ⌊s⌋) + (⌊s⌋ : ℤ) by ring]
      exact l4BodyPush_per_int c₂_r hc₂_per ⌊s⌋ (s - ⌊s⌋)
    rw [heq]; exact hsc2 hfl
  have hγ'_per : ∀ s, γ'_r (s + 1) = γ'_r s := fun s => by
    have hper : ∀ u, circleParam (u + 1) = circleParam u := fun u => by
      rw [circleParam_add, circleParam_one, mul_one]
    apply Complex.ext <;> dsimp only [γ'_r, γ_r] <;> simp only [toComplex_re, toComplex_im]
    · simpa [Function.comp_def, hper] using (deriv_comp_add_const (fun u => (γ (circleParam u)).re) 1 s).symm
    · simpa [Function.comp_def, hper] using (deriv_comp_add_const (fun u => (γ (circleParam u)).im) 1 s).symm
  have hγ'_ne : ∀ s, γ'_r s ≠ 0 := fun s h0 => by
    have hre : deriv (fun u => (γ (circleParam u)).re) s = 0 := by simpa [γ'_r, γ_r] using congrArg Complex.re h0
    have him : deriv (fun u => (γ (circleParam u)).im) s = 0 := by simpa [γ'_r, γ_r] using congrArg Complex.im h0
    have hv := hvel s; unfold l4BodyPush_starVel at hv; rw [hre, him] at hv; linarith
  obtain ⟨sg', _, hsg'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hγ'_r_cd.continuous.norm.continuousOn
  set m_tan : ℝ := ‖γ'_r sg'‖
  have hm_tan_pos : 0 < m_tan := norm_pos_iff.mpr (hγ'_ne sg')
  have hγ'_ge : ∀ s, m_tan ≤ ‖γ'_r s‖ := fun s => by
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => γ'_r p.1) (fun u _ => hγ'_per u) s 0
    rw [he]; exact hsg' hs'
  obtain ⟨M_n, hM_n⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hγ'_r_cd.continuous.continuousOn
  set C_n : ℝ := max 1 M_n
  have hC_n_pos : 0 < C_n := by positivity
  have hγ'_le : ∀ s, ‖γ'_r s‖ ≤ C_n := fun s => by
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => γ'_r p.1) (fun u _ => hγ'_per u) s 0
    rw [he]; exact (hM_n s' hs').trans (le_max_right _ _)
  have hn_norm : ∀ s, ‖l4cNormal γ s‖ = ‖γ'_r s‖ := fun s => by
    have hsq : ‖l4cNormal γ s‖ ^ 2 = ‖γ'_r s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [l4cNormal, γ'_r, γ_r, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg (l4cNormal γ s), norm_nonneg (γ'_r s)]
  -- Bound `‖fderiv d2_Φ (s, d) (0, 1)‖ ≤ M_dd` and `‖fderiv d1_Φ (s, d) (0, 1)‖ ≤ M_sd`:
  obtain ⟨B_dd, hB_dd⟩ := hK_cpt.exists_bound_of_continuousOn (hd2_dd_cd.continuousOn.mono hK_sub)
  obtain ⟨B_sd, hB_sd⟩ := hK_cpt.exists_bound_of_continuousOn (hd1_dd_cd.continuousOn.mono hK_sub)
  set M_dd : ℝ := max 1 B_dd
  set M_sd : ℝ := max 1 B_sd
  have hd2_dd_le : ∀ s d, |d| ≤ 1 / 4 → ‖fderiv ℝ d2_Φ (s, d) (0, 1)‖ ≤ M_dd := fun s d hd => by
    have hper_dd : ∀ u v, fderiv ℝ d2_Φ (u + 1, v) (0, 1) = fderiv ℝ d2_Φ (u, v) (0, 1) := fun u v =>
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L (0, 1)) (l4BodyPush_fderiv_per_fst d2_Φ hd2_per u v)
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => fderiv ℝ d2_Φ p (0, 1)) hper_dd s d
    rw [he]
    exact (hB_dd (s', d) ⟨hs', by linarith [(abs_le.mp hd).1], (abs_le.mp hd).2⟩).trans (le_max_right _ _)
  have hd1_dd_le : ∀ s d, |d| ≤ 1 / 4 → ‖fderiv ℝ d1_Φ (s, d) (0, 1)‖ ≤ M_sd := fun s d hd => by
    have hper_sd : ∀ u v, fderiv ℝ d1_Φ (u + 1, v) (0, 1) = fderiv ℝ d1_Φ (u, v) (0, 1) := fun u v =>
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L (0, 1)) (l4BodyPush_fderiv_per_fst d1_Φ hd1_per u v)
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => fderiv ℝ d1_Φ p (0, 1)) hper_sd s d
    rw [he]
    exact (hB_sd (s', d) ⟨hs', by linarith [(abs_le.mp hd).1], (abs_le.mp hd).2⟩).trans (le_max_right _ _)
  -- Also uniform bounds on `‖V_r s‖`, `‖κ_r s • γ_r s‖`, `‖deriv (κ_r • γ_r) s‖`, `‖deriv γ'_r s‖`, `‖deriv c₂_r s‖`:
  let W_r : ℝ → ℂ := fun s => -(κ_r s • γ_r s)
  have hW_r_cd : ContDiff ℝ ∞ W_r := (hκ_r_cd.smul hγ_r_cd).neg
  have hW_r_per : ∀ s, W_r (s + 1) = W_r s := fun s => by
    dsimp only [W_r, γ_r]; rw [hκ_r_per, circleParam_add, circleParam_one, mul_one]
  have hV_r_per : ∀ s, V_r (s + 1) = V_r s := fun s => by
    rw [← hV_r_eq (s + 1), ← hV_r_eq s]; exact hd2_per s 0
  obtain ⟨B_V, hB_V⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hV_r_cd.continuous.continuousOn
  obtain ⟨B_W, hB_W⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hW_r_cd.continuous.continuousOn
  obtain ⟨B_dW, hB_dW⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hW_r_cd.continuous_deriv (by simp)).continuousOn
  obtain ⟨B_g2, hB_g2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hγ'_r_cd.continuous_deriv (by simp)).continuousOn
  obtain ⟨B_dc2, hB_dc2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc₂_cd.continuous_deriv (by simp)).continuousOn
  obtain ⟨B_c2, hB_c2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc₂_cd.continuous.continuousOn
  set M_VW : ℝ := max 1 (max B_V B_W)
  set M_dW : ℝ := max 1 B_dW
  set M_g2 : ℝ := max 1 B_g2
  set M_dc2 : ℝ := max 1 B_dc2
  set M_c2 : ℝ := max 1 B_c2
  have hV_le : ∀ s, ‖V_r s‖ ≤ M_VW := fun s => by
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => V_r p.1) (fun u _ => hV_r_per u) s 0
    rw [he]; exact (hB_V s' hs').trans ((le_max_left _ _).trans (le_max_right _ _))
  have hW_le : ∀ s, ‖W_r s‖ ≤ M_VW := fun s => by
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => W_r p.1) (fun u _ => hW_r_per u) s 0
    rw [he]; exact (hB_W s' hs').trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdW_le : ∀ s, ‖deriv W_r s‖ ≤ M_dW := fun s => by
    have hpd : ∀ u, deriv W_r (u + 1) = deriv W_r u := fun u => by
      simpa [Function.comp_def, hW_r_per] using (deriv_comp_add_const W_r 1 u).symm
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => deriv W_r p.1) (fun u _ => hpd u) s 0
    rw [he]; exact (hB_dW s' hs').trans (le_max_right _ _)
  have hg2_le : ∀ s, ‖deriv γ'_r s‖ ≤ M_g2 := fun s => by
    have hpd : ∀ u, deriv γ'_r (u + 1) = deriv γ'_r u := fun u => by
      simpa [Function.comp_def, hγ'_per] using (deriv_comp_add_const γ'_r 1 u).symm
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => deriv γ'_r p.1) (fun u _ => hpd u) s 0
    rw [he]; exact (hB_g2 s' hs').trans (le_max_right _ _)
  have hdc2_le : ∀ s, |deriv c₂_r s| ≤ M_dc2 := fun s => by
    have hpd : ∀ u, deriv c₂_r (u + 1) = deriv c₂_r u := fun u => by
      simpa [Function.comp_def, hc₂_per] using (deriv_comp_add_const c₂_r 1 u).symm
    have hfl : s - ⌊s⌋ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have he : deriv c₂_r s = deriv c₂_r (s - ⌊s⌋) := by
      conv_lhs => rw [show s = (s - ⌊s⌋) + (⌊s⌋ : ℤ) by ring]
      exact l4BodyPush_per_int (deriv c₂_r) hpd ⌊s⌋ (s - ⌊s⌋)
    rw [he]
    exact (show |deriv c₂_r (s - ⌊s⌋)| ≤ B_dc2 by simpa [Real.norm_eq_abs] using hB_dc2 (s - ⌊s⌋) hfl).trans (le_max_right _ _)
  -- Exact Taylor estimates for `R_rem(s, d) := Φ_r(s, d) - γ_r(s) - d • V_r(s)` on `|d| ≤ 1/4`:
  let R_rem : ℝ → ℝ → ℂ := fun s d => Φ_r (s, d) - γ_r s - d • V_r s
  have hR_rem_d : ∀ s d, |d| < 1 / 2 → HasDerivAt (R_rem s) (d2_Φ (s, d) - V_r s) d := fun s d hd =>
    ((hΦ_r_hasDeriv_d s d hd).sub_const _).sub ((hasDerivAt_id d).smul_const (V_r s) |>.congr_deriv (by simp))
  have hd2_diff_le : ∀ s d, |d| ≤ 1 / 4 → ‖d2_Φ (s, d) - V_r s‖ ≤ M_dd * |d| := fun s d hd => by
    rw [← hV_r_eq s]
    have hbd : ∀ x ∈ uIcc (0 : ℝ) d, ‖deriv (fun t => d2_Φ (s, t)) x‖ ≤ M_dd := fun x hx => by
      have hxabs : |x| ≤ 1 / 4 := (l4BodyPush_abs_le_of_mem_uIcc_zero hx).trans hd
      have hmem : (s, x) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨trivial, by linarith [(abs_le.mp hxabs).1], by linarith [(abs_le.mp hxabs).2]⟩
      have hfd := ((hd2_cd.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))
      rw [show deriv (fun t => d2_Φ (s, t)) x = fderiv ℝ d2_Φ (s, x) (0, 1) from hcomp.deriv]
      exact hd2_dd_le s x hxabs
    have hdiff : ∀ x ∈ uIcc (0 : ℝ) d, DifferentiableAt ℝ (fun t => d2_Φ (s, t)) x := fun x hx => by
      have hxabs : |x| ≤ 1 / 4 := (l4BodyPush_abs_le_of_mem_uIcc_zero hx).trans hd
      have hmem : (s, x) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨trivial, by linarith [(abs_le.mp hxabs).1], by linarith [(abs_le.mp hxabs).2]⟩
      have hfd := ((hd2_cd.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      exact (hfd.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).differentiableAt
    simpa [sub_zero, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => d2_Φ (s, t))
        (s := uIcc 0 d) hdiff hbd (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  have hR_rem_le : ∀ s d, |d| ≤ 1 / 4 → ‖R_rem s d‖ ≤ M_dd * d ^ 2 := fun s d hd => by
    have h0 : R_rem s 0 = 0 := by simp [R_rem, Φ_r, γ_r, hΦ_0]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := R_rem s) (s := uIcc 0 d)
      (fun x hx => (hR_rem_d s x (lt_of_le_of_lt ((l4BodyPush_abs_le_of_mem_uIcc_zero hx).trans hd) (by norm_num))).differentiableAt)
      (fun x hx => by
        have hxle : |x| ≤ |d| := l4BodyPush_abs_le_of_mem_uIcc_zero hx
        rw [(hR_rem_d s x (lt_of_le_of_lt (hxle.trans hd) (by norm_num))).deriv]
        exact (hd2_diff_le s x (hxle.trans hd)).trans
          (mul_le_mul_of_nonneg_left hxle (by positivity)))
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
    calc ‖R_rem s d‖ ≤ M_dd * |d| * |d| := hmv
      _ = M_dd * d ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hd1_diff_le : ∀ s d, |d| ≤ 1 / 4 → ‖d1_Φ (s, d) - γ'_r s‖ ≤ M_sd * |d| := fun s d hd => by
    have h0 : d1_Φ (s, 0) = γ'_r s := by
      have hfd := ((hΦ_cd_strip.contDiffAt (hopen_st.mem_nhds
        (show (s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) from ⟨trivial, by norm_num, by norm_num⟩))).differentiableAt (by simp)).hasFDerivAt
      have hcomp : HasDerivAt γ_r (fderiv ℝ Φ_r (s, 0) (1, 0)) s :=
        (hfd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))).congr_of_eventuallyEq
          (Eventually.of_forall fun u => by dsimp only [Function.comp_def, Φ_r, γ_r]; exact (hΦ_0 _).symm)
      exact hcomp.unique (hγ'_r_hasDeriv s)
    rw [← h0]
    have hbd : ∀ x ∈ uIcc (0 : ℝ) d, ‖deriv (fun t => d1_Φ (s, t)) x‖ ≤ M_sd := fun x hx => by
      have hxabs : |x| ≤ 1 / 4 := (l4BodyPush_abs_le_of_mem_uIcc_zero hx).trans hd
      have hmem : (s, x) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨trivial, by linarith [(abs_le.mp hxabs).1], by linarith [(abs_le.mp hxabs).2]⟩
      have hfd := ((hd1_cd.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))
      rw [show deriv (fun t => d1_Φ (s, t)) x = fderiv ℝ d1_Φ (s, x) (0, 1) from hcomp.deriv]
      exact hd1_dd_le s x hxabs
    have hdiff : ∀ x ∈ uIcc (0 : ℝ) d, DifferentiableAt ℝ (fun t => d1_Φ (s, t)) x := fun x hx => by
      have hxabs : |x| ≤ 1 / 4 := (l4BodyPush_abs_le_of_mem_uIcc_zero hx).trans hd
      have hmem : (s, x) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨trivial, by linarith [(abs_le.mp hxabs).1], by linarith [(abs_le.mp hxabs).2]⟩
      have hfd := ((hd1_cd.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      exact (hfd.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).differentiableAt
    simpa [sub_zero, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => d1_Φ (s, t)) (s := uIcc 0 d)
        hdiff hbd (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  -- Also uniform chord lower bound for `γ_r` (`γ` is injective via `hbij`!):
  have hγ_inj : Function.Injective γ := fun v₁ v₂ hv => hbij.1 (congrArg radialDirection hv)
  -- Uniform lower bound `m_chord > 0` such that `‖γ_r s₁ - γ_r s₂‖ ≥ m_chord * min |s₁ - s₂|` on `|s₁ - s₂| ≤ 1/2`:
  have hchord : ∃ c_ch > 0, ∀ s₁ s₂ : ℝ, |s₁ - s₂| ≤ 1 / 2 → c_ch * |s₁ - s₂| ≤ ‖γ_r s₁ - γ_r s₂‖ := by
    let δ_loc : ℝ := min (1 / 4) (m_tan / (2 * M_g2))
    have hδ_pos : 0 < δ_loc := lt_min (by norm_num) (by positivity)
    have hloc : ∀ s₁ s₂ : ℝ, |s₁ - s₂| ≤ δ_loc → (m_tan / 2) * |s₁ - s₂| ≤ ‖γ_r s₁ - γ_r s₂‖ := by
      intro s₁ s₂ hds
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun t => γ_r t - t • γ'_r s₂) (s := uIcc s₂ s₁) (C := m_tan / 2)
        (fun x _ => ((hγ'_r_hasDeriv x).sub ((hasDerivAt_id x).smul_const _)).differentiableAt)
        (fun x hx => by
          have hd : deriv (fun t => γ_r t - t • γ'_r s₂) x = γ'_r x - γ'_r s₂ :=
            ((hγ'_r_hasDeriv x).sub (((hasDerivAt_id x).smul_const (γ'_r s₂)).congr_deriv (one_smul ℝ _))).deriv
          rw [hd]
          have hxm := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ'_r) (s := uIcc s₂ x)
            (fun y _ => (hγ'_r_cd.differentiable (by simp) y).hasDerivAt.differentiableAt)
            (fun y _ => hg2_le y) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
          have hxle : |x - s₂| ≤ δ_loc := by
            rcases le_or_gt s₂ s₁ with h | h
            · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg (by linarith [hx.1])]
              exact (by linarith [hx.2, (abs_le.mp hds).2] : x - s₂ ≤ δ_loc)
            · rw [uIcc_of_ge h.le] at hx; rw [abs_of_nonpos (by linarith [hx.2])]
              linarith [hx.1, (abs_le.mp hds).1]
          have hδ_mul : M_g2 * δ_loc ≤ m_tan / 2 := by
            have h := (min_le_right (1 / 4 : ℝ) (m_tan / (2 * M_g2)))
            have := (le_div_iff₀ (show (0 : ℝ) < 2 * M_g2 by positivity)).mp h
            linarith
          rw [Real.norm_eq_abs] at hxm
          exact hxm.trans ((mul_le_mul_of_nonneg_left hxle (by positivity)).trans hδ_mul))
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      have heq : (γ_r s₁ - s₁ • γ'_r s₂) - (γ_r s₂ - s₂ • γ'_r s₂) =
          (γ_r s₁ - γ_r s₂) - (s₁ - s₂) • γ'_r s₂ := by rw [sub_smul]; abel
      rw [heq, Real.norm_eq_abs] at hmv
      have htri := norm_sub_norm_le ((s₁ - s₂) • γ'_r s₂) (γ_r s₁ - γ_r s₂)
      rw [norm_sub_rev ((s₁ - s₂) • γ'_r s₂) _, norm_smul, Real.norm_eq_abs] at htri
      have hm_le : m_tan * |s₁ - s₂| ≤ |s₁ - s₂| * ‖γ'_r s₂‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hγ'_ge s₂) (abs_nonneg _)
      linarith only [hmv, htri, hm_le]
    let K_far : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (-1 / 2 : ℝ) (3 / 2) ∧
      δ_loc ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ 1 / 2}
    have hKfar_cpt : IsCompact K_far := by
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ (fun p hp => ⟨hp.1, hp.2.1⟩)
      have hcl : IsClosed ((Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Icc (-1 / 2 : ℝ) (3 / 2)) ∩
          ({p : ℝ × ℝ | δ_loc ≤ |p.1 - p.2|} ∩ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1 / 2})) :=
        ((isClosed_Icc.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)).inter
          ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs).inter
            (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const))
      convert hcl using 1; ext p; simp [K_far, and_assoc]
    by_cases hne_far : K_far.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := hKfar_cpt.exists_isMinOn hne_far
        ((hγ_r_cd.continuous.comp continuous_fst).sub (hγ_r_cd.continuous.comp continuous_snd)).norm.continuousOn
      have hmin_pos : 0 < ‖γ_r p₀.1 - γ_r p₀.2‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro he
        have hc := hγ_inj he
        have heq := (circleParam_eq_of_close (lt_of_le_of_lt hp₀.2.2.2 (by norm_num))).mp hc
        have hge : δ_loc ≤ |p₀.1 - p₀.2| := hp₀.2.2.1
        rw [heq, sub_self, abs_zero] at hge
        linarith
      refine ⟨min (m_tan / 2) (2 * ‖γ_r p₀.1 - γ_r p₀.2‖), lt_min (by linarith) (by linarith), fun s₁ s₂ hds => ?_⟩
      by_cases hsm' : |s₁ - s₂| ≤ δ_loc
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hloc s₁ s₂ hsm')
      · push Not at hsm'
        set k : ℤ := ⌊s₁⌋
        have hfr0 : 0 ≤ s₁ - k := Int.fract_nonneg s₁
        have hfr1 : s₁ - k ≤ 1 := (Int.fract_lt_one s₁).le
        have hp_mem : (s₁ - k, s₂ - k) ∈ K_far := by
          refine ⟨⟨hfr0, hfr1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
          · linarith [(abs_le.mp hds).2]
          · linarith [(abs_le.mp hds).1]
          · simpa [sub_sub_sub_cancel_right] using hsm'.le
          · simpa [sub_sub_sub_cancel_right] using hds
        have hper_g : ∀ t : ℝ, γ_r (t - k) = γ_r t := fun t => by
          dsimp only [γ_r]; rw [sub_eq_add_neg, circleParam_add, ← Int.cast_neg, circleParam_int, mul_one]
        have hlb : ‖γ_r p₀.1 - γ_r p₀.2‖ ≤ ‖γ_r s₁ - γ_r s₂‖ := by
          rw [← hper_g s₁, ← hper_g s₂]; exact hp₀_min hp_mem
        have hmin_le : min (m_tan / 2) (2 * ‖γ_r p₀.1 - γ_r p₀.2‖) ≤ 2 * ‖γ_r p₀.1 - γ_r p₀.2‖ := min_le_right _ _
        nlinarith [abs_nonneg (s₁ - s₂)]
    · rw [not_nonempty_iff_eq_empty] at hne_far
      refine ⟨m_tan / 2, by linarith, fun s₁ s₂ hds => hloc s₁ s₂ ?_⟩
      by_contra hgt; push Not at hgt
      set k : ℤ := ⌊s₁⌋
      have hfr0 : 0 ≤ s₁ - k := Int.fract_nonneg s₁
      have hfr1 : s₁ - k ≤ 1 := (Int.fract_lt_one s₁).le
      have : (s₁ - k, s₂ - k) ∈ K_far :=
        ⟨⟨hfr0, hfr1⟩,
         ⟨by linarith [(abs_le.mp hds).2],
          by linarith [(abs_le.mp hds).1]⟩,
         by simpa [sub_sub_sub_cancel_right] using hgt.le,
         by simpa [sub_sub_sub_cancel_right] using hds⟩
      rw [hne_far] at this; exact this
  obtain ⟨c_ch, hc_ch_pos, hγ_chord⟩ := hchord
  -- Uniform lower bound on `‖γ v‖` and `deriv α`:
  obtain ⟨sα, _, hsα⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) (hα_cd.continuous_deriv (by simp)).continuousOn
  set m_α : ℝ := deriv α sα
  have hm_α_pos : 0 < m_α := hα_dpos sα
  have hα'_ge : ∀ s, m_α ≤ deriv α s := fun s => by
    have hpd : ∀ u, deriv α (u + 1) = deriv α u := fun u => by
      have h1 := (deriv_comp_add_const α 1 u).symm
      rw [show (fun x => α (x + 1)) = fun x => α x + 1 from funext hα_per, deriv_add_const] at h1
      exact h1
    have hfl : s - ⌊s⌋ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have he : deriv α s = deriv α (s - ⌊s⌋) := by
      conv_lhs => rw [show s = (s - ⌊s⌋) + (⌊s⌋ : ℤ) by ring]
      exact l4BodyPush_per_int (deriv α) hpd ⌊s⌋ (s - ⌊s⌋)
    rw [he]; exact hsα hfl
  obtain ⟨sg0, _, hsg0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hγ_r_cd.continuous.norm.continuousOn
  set m_γ : ℝ := ‖γ_r sg0‖
  have hm_γ_pos : 0 < m_γ := norm_pos_iff.mpr (hne _)
  have hγ_norm_ge : ∀ s, m_γ ≤ ‖γ_r s‖ := fun s => by
    have hpg : ∀ u, γ_r (u + 1) = γ_r u := fun u => by dsimp only [γ_r]; rw [circleParam_add, circleParam_one, mul_one]
    obtain ⟨s', hs', he⟩ := hper_shift (fun p => γ_r p.1) (fun u _ => hpg u) s 0
    rw [he]; exact hsg0 hs'
  -- Helper: given any `s₁, s₂`, pick integer shift `s₂'` with `|s₁ - s₂'| ≤ 1/2` and `circleParam s₂' = circleParam s₂`:
  have hex_close_rep : ∀ s₁ s₂ : ℝ, ∃ s₂' : ℝ, circleParam s₂' = circleParam s₂ ∧ |s₁ - s₂'| ≤ 1 / 2 := fun s₁ s₂ => by
    let k : ℤ := round (s₁ - s₂)
    refine ⟨s₂ + k, by rw [circleParam_add, circleParam_int, mul_one], ?_⟩
    rw [show s₁ - (s₂ + (k : ℝ)) = (s₁ - s₂) - round (s₁ - s₂) by ring]
    exact abs_sub_round (s₁ - s₂)
  -- Choose `ε_c > 0` explicitly smaller than all quantitative denominators!
  set K_disp : ℝ := M_VW + M_dd
  set K_n_d : ℝ := C_n * M_dd * (4 * L_β + 1)
  set K_tan_d : ℝ := M_dW + M_sd
  set K_r : ℝ := (2 * M_VW + M_dd) * (4 * L_β + 1)
  set K_ang : ℝ := K_disp / (m_γ * m_α)
  set K_sep_s : ℝ := 2 * K_disp / c_ch
  set D_big : ℝ := max 1 (max (8 / ε₀) (max (16 * K_n_d / m₂)
    (max (8 * K_tan_d * K_r / m₂)
    (max (8 * K_tan_d / m_tan)
    (max (8 * C_n * M_g2 * K_sep_s / (m_tan ^ 2))
    (max (32 * K_r * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) / (m₂ * m_tan))
    (max (8 * K_disp / m_γ)
    (max (16 * (M_dc2 * K_ang + C_n * M_g2 * K_ang ^ 2 + M_g2 * K_ang * K_disp + C_n * M_dd) / m₂)
      (8 * M_g2 * K_sep_s / m_tan)))))))))
  have hD_pos : 0 < D_big := by positivity
  let ε_c : ℝ := 1 / (4 * D_big)
  have hεc_pos : 0 < ε_c := by positivity
  have hεc_le_ε0 : ε_c ≤ ε₀ / 2 := by
    have h1 : 8 / ε₀ ≤ D_big := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 8 ≤ D_big * ε₀ := (div_le_iff₀ hε₀_pos).mp h1
    dsimp only [ε_c]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεc_le_q : ε_c ≤ 1 / 16 := by linarith
  -- Cutoff `β(r) = 0` on `r ≤ 1 - (3/4) ε_c`, `β(r) = 1` on `r ≥ 1 - (1/2) ε_c`:
  let β : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - 3 / 4 * ε_c)) / (ε_c / 4))
  have hβ_cd : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hβ_0 : ∀ {r}, r ≤ 1 - 3 / 4 * ε_c → β r = 0 := fun hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hβ_1 : ∀ {r}, 1 - 1 / 2 * ε_c ≤ r → β r = 1 := fun hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith : 0 < ε_c / 4)).mpr (by linarith))
  have hβ_bounds : ∀ r, 0 ≤ β r ∧ β r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβ'_le : ∀ r, |deriv β r| ≤ 4 * L_β / ε_c := fun r => by
    have hd : HasDerivAt β (deriv Real.smoothTransition ((r - (1 - 3 / 4 * ε_c)) / (ε_c / 4)) * (1 / (ε_c / 4))) r := by
      have hlin : HasDerivAt (fun x : ℝ => (x - (1 - 3 / 4 * ε_c)) / (ε_c / 4)) (1 / (ε_c / 4)) r :=
        ((hasDerivAt_id r).sub_const _).div_const (ε_c / 4)
      have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((r - (1 - 3 / 4 * ε_c)) / (ε_c / 4)))
          ((r - (1 - 3 / 4 * ε_c)) / (ε_c / 4)) :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def] using hst.comp r hlin
    rw [hd.deriv, abs_mul, abs_of_pos (show 0 < 1 / (ε_c / 4) by positivity)]
    calc |deriv Real.smoothTransition _| * (1 / (ε_c / 4))
        ≤ L_β * (1 / (ε_c / 4)) := mul_le_mul_of_nonneg_right (hβ_deriv_bd _) (by positivity)
      _ = 4 * L_β / ε_c := by field_simp [hεc_pos.ne']
  -- Blended disk `d_fin`:
  let d_fin : ℂ → ℂ := fun z =>
    if ‖z‖ ≤ 1 - ε_c then d_star z
    else (1 - β ‖z‖) • d_star z + β ‖z‖ • Φ_col (radialDirection z, 1 - ‖z‖)
  -- Polar formula `Ψ(r, s)` on `1 - ε_c ≤ r ≤ 1 + ε_c / 2`:
  let Ψ : ℝ × ℝ → ℂ := fun p =>
    γ_r p.2 + (1 - p.1) • ((1 - β p.1) • W_r p.2 + β p.1 • V_r p.2) + β p.1 • R_rem p.2 (1 - p.1)
  have hΨ_eq : ∀ {r s : ℝ}, 1 - ε_c ≤ r → r ≤ 1 + ε_c / 2 →
      d_fin (r • (circleParam s).val) = Ψ (r, s) := fun {r s} hr1 hr2 => by
    have hr_pos : 0 < r := by linarith
    have hnm : ‖r • (circleParam s).val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, unitSphere.unit, mul_one]
    have hrd : radialDirection (r • (circleParam s).val) = circleParam s :=
      radialDirection_fromPolar (q := (circleParam s, r)) hr_pos
    have hds : d_star (r • (circleParam s).val) = γ_r s + (1 - r) • W_r s := by
      rw [hd_star_outer _ (by rw [hnm]; linarith) (by rw [hnm]; linarith), hnm, hrd, hκ_eq s]
      dsimp only [W_r, γ_r]
      rw [sub_smul, one_smul, smul_neg, smul_smul, mul_comm (κ_r s) (1 - r)]; abel
    dsimp only [d_fin]
    split_ifs with hle
    · have hβ0 : β r = 0 := hβ_0 (by linarith)
      rw [hds]; dsimp only [Ψ]; rw [hβ0]; simp
    · rw [hds, hnm, hrd]
      dsimp only [Ψ, R_rem, Φ_r, γ_r]
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  -- Key normal-component identity: `n_in(s) · (Ψ(r, s) - γ_r s) = (1 - r) * c₂_r s + β r * (n_in(s) · R_rem s (1 - r))`!
  have hW_dot : ∀ s, l4cDot (l4cNormal γ s) (W_r s) = c₂_r s := fun s => by
    dsimp only [W_r, γ_r]
    rw [show -(κ_r s • γ (circleParam s)) = κ_r s • (-(γ (circleParam s))) by simp,
      l4cDot_smul_right, l4cNormal_dot_neg_curve]
    dsimp only [κ_r, c₁_r]
    exact div_mul_cancel₀ _ (hvel s).ne'
  have hV_dot : ∀ s, l4cDot (l4cNormal γ s) (V_r s) = c₂_r s := fun s => by
    simp [l4cDot, l4cNormal, V_r, c₂_r]
  have hΨ_norm_id : ∀ r s,
      l4cDot (l4cNormal γ s) (Ψ (r, s) - γ_r s) =
        (1 - r) * c₂_r s + β r * l4cDot (l4cNormal γ s) (R_rem s (1 - r)) := fun r s => by
    have hsub : Ψ (r, s) - γ_r s =
        (1 - r) • ((1 - β r) • W_r s + β r • V_r s) + β r • R_rem s (1 - r) := by
      dsimp only [Ψ]; abel
    rw [hsub, l4cDot_add_right, l4cDot_smul_right, l4cDot_add_right, l4cDot_smul_right,
      l4cDot_smul_right, l4cDot_smul_right, hW_dot, hV_dot]; ring
  -- Radial derivative of `Ψ(r, s)` and its normal & norm bounds on `1 - ε_c ≤ r ≤ 1`:
  have hΨ_deriv_r : ∀ r s, 1 - ε_c ≤ r → r ≤ 1 + ε_c / 2 →
      HasDerivAt (fun x => Ψ (x, s))
        (-((1 - β r) • W_r s + β r • V_r s) +
          ((1 - r) * deriv β r) • (V_r s - W_r s) +
          deriv β r • R_rem s (1 - r) -
          β r • (d2_Φ (s, 1 - r) - V_r s)) r := fun r s hr1 hr2 => by
    have hβd : HasDerivAt β (deriv β r) r := (hβ_cd.differentiable (by simp) r).hasDerivAt
    have h1 : HasDerivAt (fun x => (1 - β x) • W_r s + β x • V_r s)
        (deriv β r • (V_r s - W_r s)) r := by
      have ha := ((hasDerivAt_const r (1 : ℝ)).sub hβd).smul_const (W_r s)
      have hb := hβd.smul_const (V_r s)
      exact (ha.add hb).congr_deriv (by apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
    have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) r :=
      ((hasDerivAt_id r).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by dsimp only [id_eq]; change 1 - x = 1 + -x; ring)
    have h2 : HasDerivAt (fun x => (1 - x) • ((1 - β x) • W_r s + β x • V_r s))
        ((1 - r) • (deriv β r • (V_r s - W_r s)) + (-1 : ℝ) • ((1 - β r) • W_r s + β r • V_r s)) r :=
      h1m.smul h1
    have hRd : HasDerivAt (fun x => R_rem s (1 - x)) (-(d2_Φ (s, 1 - r) - V_r s)) r := by
      have hab : |1 - r| < 1 / 2 := abs_lt.mpr ⟨by linarith only [hr2, hεc_le_q], by linarith only [hr1, hεc_le_q]⟩
      have hc : HasDerivAt (fun x => R_rem s (1 - x)) ((-1 : ℝ) • (d2_Φ (s, 1 - r) - V_r s)) r :=
        (hR_rem_d s (1 - r) hab).scomp r h1m
      exact hc.congr_deriv (neg_one_smul ℝ _)
    have h3 : HasDerivAt (fun x => β x • R_rem s (1 - x))
        (β r • (-(d2_Φ (s, 1 - r) - V_r s)) + deriv β r • R_rem s (1 - r)) r := hβd.smul hRd
    exact ((h2.const_add (γ_r s)).add h3).congr_deriv (by
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
  have hΨ_norm_deriv_r : ∀ r s, 1 - ε_c ≤ r → r ≤ 1 →
      l4cDot (l4cNormal γ s) (deriv (fun x => Ψ (x, s)) r) ≤ -(m₂ / 2) := fun r s hr1 hr2 => by
    rw [(hΨ_deriv_r r s hr1 (by linarith)).deriv]
    have hdot_eq : l4cDot (l4cNormal γ s)
        (-((1 - β r) • W_r s + β r • V_r s) +
          ((1 - r) * deriv β r) • (V_r s - W_r s) +
          deriv β r • R_rem s (1 - r) -
          β r • (d2_Φ (s, 1 - r) - V_r s)) =
        -c₂_r s + deriv β r * l4cDot (l4cNormal γ s) (R_rem s (1 - r)) -
          β r * l4cDot (l4cNormal γ s) (d2_Φ (s, 1 - r) - V_r s) := by
      simp only [l4cDot_sub_right, l4cDot_add_right, l4cDot_smul_right,
        show ∀ u v, l4cDot u (-v) = -l4cDot u v from fun u v => by simp [l4cDot]; ring,
        hW_dot, hV_dot]; ring
    rw [hdot_eq]
    have hd_abs : |1 - r| ≤ 1 / 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have he1 : |deriv β r * l4cDot (l4cNormal γ s) (R_rem s (1 - r))| ≤
        (4 * L_β) * C_n * M_dd * ε_c := by
      rw [abs_mul]
      have h1 := hβ'_le r
      have h2 := (l4cDot_abs_le (l4cNormal γ s) (R_rem s (1 - r))).trans
        (mul_le_mul (by rw [hn_norm]; exact hγ'_le s) (hR_rem_le s (1 - r) hd_abs) (norm_nonneg _) hC_n_pos.le)
      have hsq : (1 - r) ^ 2 ≤ ε_c ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hr2]) (by linarith only [hr1]) 2
      calc |deriv β r| * |l4cDot _ _|
          ≤ (4 * L_β / ε_c) * (C_n * (M_dd * ε_c ^ 2)) :=
            mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hC_n_pos.le))
              (abs_nonneg _) (by positivity)
        _ = (4 * L_β) * C_n * M_dd * ε_c := by field_simp [hεc_pos.ne']
    have he2 : |β r * l4cDot (l4cNormal γ s) (d2_Φ (s, 1 - r) - V_r s)| ≤ C_n * M_dd * ε_c := by
      rw [abs_mul, abs_of_nonneg (hβ_bounds r).1]
      have h2 := (l4cDot_abs_le (l4cNormal γ s) (d2_Φ (s, 1 - r) - V_r s)).trans
        (mul_le_mul (by rw [hn_norm]; exact hγ'_le s) (hd2_diff_le s (1 - r) hd_abs) (norm_nonneg _) hC_n_pos.le)
      rw [abs_of_nonneg (by linarith only [hr2] : 0 ≤ 1 - r)] at h2
      calc β r * |l4cDot _ _| ≤ 1 * (C_n * (M_dd * (1 - r))) :=
            mul_le_mul (hβ_bounds r).2 h2 (abs_nonneg _) zero_le_one
        _ = C_n * M_dd * (1 - r) := by ring
        _ ≤ C_n * M_dd * ε_c := mul_le_mul_of_nonneg_left (by linarith only [hr1]) (by positivity)
    have hsm_err : K_n_d * ε_c ≤ m₂ / 2 := by
      have h1 : 16 * K_n_d / m₂ ≤ D_big :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have h2 : 16 * K_n_d ≤ D_big * m₂ := (div_le_iff₀ hm₂_pos).mp h1
      have h3 : K_n_d * (1 / (4 * D_big)) = K_n_d / (4 * D_big) := mul_one_div _ _
      dsimp only [ε_c]; rw [h3, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h2, show 0 ≤ K_n_d by positivity]
    have hsum : (4 * L_β) * C_n * M_dd * ε_c + C_n * M_dd * ε_c = K_n_d * ε_c := by
      dsimp only [K_n_d]; ring
    linarith only [hc₂_ge s, (abs_le.mp he1).2, (abs_le.mp he2).1, hsm_err, hsum]
  have hΨ_deriv_r_norm : ∀ r s, 1 - ε_c ≤ r → r ≤ 1 →
      ‖deriv (fun x => Ψ (x, s)) r‖ ≤ K_r := fun r s hr1 hr2 => by
    rw [(hΨ_deriv_r r s hr1 (by linarith)).deriv]
    have hβ0 := (hβ_bounds r).1; have hβ1 := (hβ_bounds r).2
    have hd_abs : |1 - r| ≤ 1 / 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have ht1 : ‖-((1 - β r) • W_r s + β r • V_r s)‖ ≤ M_VW := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hβ1]), Real.norm_of_nonneg hβ0]
      nlinarith only [hβ0, hβ1, hW_le s, hV_le s]
    have ht2 : ‖((1 - r) * deriv β r) • (V_r s - W_r s)‖ ≤ (4 * L_β) * (2 * M_VW) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith only [hr2])]
      have hvw : ‖V_r s - W_r s‖ ≤ 2 * M_VW := (norm_sub_le _ _).trans (by linarith only [hV_le s, hW_le s])
      have h1 : (1 - r) * |deriv β r| ≤ 4 * L_β := by
        calc (1 - r) * |deriv β r| ≤ ε_c * (4 * L_β / ε_c) :=
              mul_le_mul (by linarith only [hr1]) (hβ'_le r) (abs_nonneg _) hεc_pos.le
          _ = 4 * L_β := mul_div_cancel₀ _ hεc_pos.ne'
      exact mul_le_mul h1 hvw (norm_nonneg _) (by positivity)
    have ht3 : ‖deriv β r • R_rem s (1 - r)‖ ≤ 4 * L_β * M_dd := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsq1 : (1 - r) ^ 2 ≤ ε_c := by nlinarith only [hr1, hr2, hεc_pos, hεc_le_q]
      have hr_bd := (hR_rem_le s (1 - r) hd_abs).trans
        (mul_le_mul_of_nonneg_left hsq1 (by positivity))
      calc |deriv β r| * ‖R_rem s (1 - r)‖ ≤ (4 * L_β / ε_c) * (M_dd * ε_c) :=
            mul_le_mul (hβ'_le r) hr_bd (norm_nonneg _) (by positivity)
        _ = 4 * L_β * M_dd := by field_simp [hεc_pos.ne']
    have ht4 : ‖β r • (d2_Φ (s, 1 - r) - V_r s)‖ ≤ M_dd := by
      rw [norm_smul, Real.norm_of_nonneg hβ0]
      have h1 := (hd2_diff_le s (1 - r) hd_abs).trans
        (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith only [hr2])]; linarith only [hr1, hεc_le_q] : |1 - r| ≤ 1) (by positivity))
      calc β r * ‖d2_Φ (s, 1 - r) - V_r s‖ ≤ 1 * (M_dd * 1) :=
            mul_le_mul hβ1 h1 (norm_nonneg _) zero_le_one
        _ = M_dd := by ring
    have hkr : M_VW + 4 * L_β * (2 * M_VW) + 4 * L_β * M_dd + M_dd ≤ K_r := by
      dsimp only [K_r]; nlinarith only [show (0 : ℝ) < M_VW by positivity]
    calc ‖-((1 - β r) • W_r s + β r • V_r s) + ((1 - r) * deriv β r) • (V_r s - W_r s) +
            deriv β r • R_rem s (1 - r) - β r • (d2_Φ (s, 1 - r) - V_r s)‖
        ≤ ‖-((1 - β r) • W_r s + β r • V_r s) + ((1 - r) * deriv β r) • (V_r s - W_r s) +
            deriv β r • R_rem s (1 - r)‖ + ‖β r • (d2_Φ (s, 1 - r) - V_r s)‖ := norm_sub_le _ _
      _ ≤ (‖-((1 - β r) • W_r s + β r • V_r s) + ((1 - r) * deriv β r) • (V_r s - W_r s)‖ +
            ‖deriv β r • R_rem s (1 - r)‖) + ‖β r • (d2_Φ (s, 1 - r) - V_r s)‖ :=
            add_le_add_left (norm_add_le _ _) _
      _ ≤ ((‖-((1 - β r) • W_r s + β r • V_r s)‖ + ‖((1 - r) * deriv β r) • (V_r s - W_r s)‖) +
            ‖deriv β r • R_rem s (1 - r)‖) + ‖β r • (d2_Φ (s, 1 - r) - V_r s)‖ :=
            add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
      _ ≤ K_r := by linarith only [ht1, ht2, ht3, ht4, hkr]
  -- Tangential (`s`) derivative of `Ψ(r, s)`:
  have hΨ_deriv_s : ∀ r s, 1 - ε_c ≤ r → r ≤ 1 + ε_c / 2 →
      HasDerivAt (fun t => Ψ (r, t))
        ((1 - β r) • (γ'_r s + (1 - r) • deriv W_r s) + β r • d1_Φ (s, 1 - r)) s := fun r s hr1 hr2 => by
    have hrew : (fun t => Ψ (r, t)) = fun t =>
        (1 - β r) • (γ_r t + (1 - r) • W_r t) + β r • Φ_r (t, 1 - r) := funext fun t => by
      dsimp only [Ψ, R_rem]; apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [hrew]
    have h1 := ((hγ'_r_hasDeriv s).add (((hW_r_cd.differentiable (by simp) s).hasDerivAt).const_smul (1 - r))).const_smul (1 - β r)
    have hmem : (s, 1 - r) ∈ univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨trivial, by linarith, by linarith⟩
    have hfd := ((hΦ_cd_strip.contDiffAt (hopen_st.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t => β r • Φ_r (t, 1 - r)) (β r • d1_Φ (s, 1 - r)) s :=
      (hfd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (1 - r)))).const_smul (β r)
    exact h1.add h2
  have hΨ_deriv_s_diff : ∀ r s, 1 - ε_c ≤ r → r ≤ 1 →
      ‖deriv (fun t => Ψ (r, t)) s - γ'_r s‖ ≤ K_tan_d * (1 - r) := fun r s hr1 hr2 => by
    rw [(hΨ_deriv_s r s hr1 (by linarith)).deriv]
    have heq : (1 - β r) • (γ'_r s + (1 - r) • deriv W_r s) + β r • d1_Φ (s, 1 - r) - γ'_r s =
        ((1 - β r) * (1 - r)) • deriv W_r s + β r • (d1_Φ (s, 1 - r) - γ'_r s) := by
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [heq]
    have hβ0 := (hβ_bounds r).1; have hβ1 := (hβ_bounds r).2
    have h1 : ‖((1 - β r) * (1 - r)) • deriv W_r s‖ ≤ M_dW * (1 - r) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hβ1]) (by linarith only [hr2]))]
      have hfac : (1 - β r) * (1 - r) ≤ 1 - r := by nlinarith only [hβ0, hr2]
      calc (1 - β r) * (1 - r) * ‖deriv W_r s‖ ≤ (1 - r) * M_dW :=
            mul_le_mul hfac (hdW_le s) (norm_nonneg _) (by linarith only [hr2])
        _ = M_dW * (1 - r) := mul_comm _ _
    have h2 : ‖β r • (d1_Φ (s, 1 - r) - γ'_r s)‖ ≤ M_sd * (1 - r) := by
      rw [norm_smul, Real.norm_of_nonneg hβ0]
      have hd := hd1_diff_le s (1 - r) (by rw [abs_of_nonneg (by linarith only [hr2])]; linarith only [hr1, hεc_le_q])
      rw [abs_of_nonneg (by linarith only [hr2])] at hd
      nlinarith only [hβ0, hβ1, hr2, hd, norm_nonneg (d1_Φ (s, 1 - r) - γ'_r s), show (0 : ℝ) < M_sd by positivity]
    exact (norm_add_le _ _).trans (by dsimp only [K_tan_d]; linarith only [h1, h2])
  have hΨ_disp_le : ∀ r s, 1 - ε_c ≤ r → r ≤ 1 → ‖Ψ (r, s) - γ_r s‖ ≤ K_disp * (1 - r) := fun r s hr1 hr2 => by
    have heq : Ψ (r, s) - γ_r s =
        (1 - r) • ((1 - β r) • W_r s + β r • V_r s) + β r • R_rem s (1 - r) := by dsimp only [Ψ]; abel
    rw [heq]
    have hβ0 := (hβ_bounds r).1; have hβ1 := (hβ_bounds r).2
    have h1 : ‖(1 - r) • ((1 - β r) • W_r s + β r • V_r s)‖ ≤ M_VW * (1 - r) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [hr2])]
      have hvw : ‖(1 - β r) • W_r s + β r • V_r s‖ ≤ M_VW :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hβ1]), Real.norm_of_nonneg hβ0]
          nlinarith only [hβ0, hβ1, hW_le s, hV_le s])
      nlinarith only [hr2, hvw]
    have h2 : ‖β r • R_rem s (1 - r)‖ ≤ M_dd * (1 - r) := by
      rw [norm_smul, Real.norm_of_nonneg hβ0]
      have hr_bd := hR_rem_le s (1 - r) (by rw [abs_of_nonneg (by linarith only [hr2])]; linarith only [hr1, hεc_le_q])
      have hsq : (1 - r) ^ 2 ≤ 1 - r := by nlinarith only [hr1, hr2, hεc_le_q]
      calc β r * ‖R_rem s (1 - r)‖ ≤ 1 * (M_dd * (1 - r) ^ 2) :=
            mul_le_mul hβ1 hr_bd (norm_nonneg _) zero_le_one
        _ = M_dd * (1 - r) ^ 2 := one_mul _
        _ ≤ M_dd * (1 - r) := mul_le_mul_of_nonneg_left hsq (by positivity)
    exact (norm_add_le _ _).trans (by dsimp only [K_disp]; linarith only [h1, h2])
  -- `ContDiffOn` for `Ψ`:
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (Ioo (1 - 2 * ε_c) (1 + ε_c / 2) ×ˢ univ) := by
    have hrew : Ψ = fun p : ℝ × ℝ =>
        (1 - β p.1) • (γ_r p.2 + (1 - p.1) • W_r p.2) + β p.1 • Φ_r (p.2, 1 - p.1) := funext fun p => by
      dsimp only [Ψ, R_rem]; apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [hrew]
    refine (((contDiff_const.sub (hβ_cd.comp contDiff_fst)).smul
      ((hγ_r_cd.comp contDiff_snd).add ((contDiff_const.sub contDiff_fst).smul (hW_r_cd.comp contDiff_snd)))).contDiffOn).add ?_
    exact (hβ_cd.comp contDiff_fst).contDiffOn.smul
      (hΦ_cd_strip.comp (contDiff_snd.prodMk (contDiff_const.sub contDiff_fst)).contDiffOn
        fun p hp => ⟨trivial, by linarith [hp.1.2], by linarith [hp.1.1]⟩)
  -- 1. `LocalDiffeoAt d_fin z` on `closedUnitDisk`:
  have hfin_ld : ∀ z ∈ closedUnitDisk, LocalDiffeoAt d_fin z := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    by_cases hlow : ‖z‖ < 1 - 3 / 4 * ε_c
    · have hev : d_fin =ᶠ[𝓝 z] d_star :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlow) fun w hw => by
          dsimp only [d_fin]
          split_ifs with h1
          · rfl
          · rw [hβ_0 hw.le]; simp
      exact (hd_star_diffeo.localDiffeoAt z (mem_closedBall_zero_iff.mpr (by linarith only [hzn, hε₀_pos]))).congrNear hev
    · push Not at hlow
      set r := ‖z‖
      have hr_pos : 0 < r := by linarith
      obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) (radialDirection z)
      have hz_eq : r • (circleParam s).val = z := by rw [hs]; exact scale_radialDirection z
      let P : ℝ × ℝ → ℂ := fun q => q.1 • (circleParam q.2).val
      have hP_ld := l4BodyPush_localDiffeoAt_polar r s hr_pos
      have hev : (d_fin ∘ P) =ᶠ[𝓝 (r, s)] Ψ :=
        Filter.eventually_of_mem
          (((isOpen_Ioo (a := 1 - ε_c) (b := 1 + ε_c / 2)).preimage continuous_fst).mem_nhds
            ⟨by linarith, by linarith⟩)
          fun q hq => hΨ_eq hq.1.le hq.2.le
      have hopen_Ψ : IsOpen (Ioo (1 - 2 * ε_c) (1 + ε_c / 2) ×ˢ (univ : Set ℝ)) :=
        isOpen_Ioo.prod isOpen_univ
      have hΨ_at : ContDiffAt ℝ ∞ Ψ (r, s) :=
        hΨ_cd.contDiffAt (hopen_Ψ.mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩)
      set vr := deriv (fun x => Ψ (x, s)) r
      set vs := deriv (fun t => Ψ (r, t)) s
      have hdet_pos : 0 < vr.re * vs.im - vr.im * vs.re := by
        have hmain : vr.re * (γ'_r s).im - vr.im * (γ'_r s).re = -l4cDot (l4cNormal γ s) vr := by
          simp [l4cDot, l4cNormal, γ'_r, γ_r]; ring
        have h1 : m₂ / 2 ≤ -l4cDot (l4cNormal γ s) vr := by
          linarith [hΨ_norm_deriv_r r s (by linarith) hzn]
        have herr : |vr.re * (vs - γ'_r s).im - vr.im * (vs - γ'_r s).re| ≤ K_r * (K_tan_d * ε_c) := by
          have hd := l4cDot_abs_le (toComplex vr.re (-vr.im)) (toComplex (vs - γ'_r s).im (vs - γ'_r s).re)
          have hnorm1 : ‖toComplex vr.re (-vr.im)‖ = ‖vr‖ := by
            have hsq : ‖toComplex vr.re (-vr.im)‖ ^ 2 = ‖vr‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp [Complex.normSq_apply]
            nlinarith only [hsq, norm_nonneg (toComplex vr.re (-vr.im)), norm_nonneg vr]
          have hnorm2 : ‖toComplex (vs - γ'_r s).im (vs - γ'_r s).re‖ = ‖vs - γ'_r s‖ := by
            have hsq : ‖toComplex (vs - γ'_r s).im (vs - γ'_r s).re‖ ^ 2 = ‖vs - γ'_r s‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp [Complex.normSq_apply]; ring
            nlinarith only [hsq, norm_nonneg (toComplex (vs - γ'_r s).im (vs - γ'_r s).re), norm_nonneg (vs - γ'_r s)]
          simp only [l4cDot, toComplex_re, toComplex_im, neg_mul] at hd
          rw [hnorm1, hnorm2, ← sub_eq_add_neg] at hd
          refine hd.trans (mul_le_mul (hΨ_deriv_r_norm r s (by linarith) hzn)
            ((hΨ_deriv_s_diff r s (by linarith) hzn).trans
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (norm_nonneg _) (by positivity))
        have hsplit : vr.re * vs.im - vr.im * vs.re =
            (vr.re * (γ'_r s).im - vr.im * (γ'_r s).re) +
              (vr.re * (vs - γ'_r s).im - vr.im * (vs - γ'_r s).re) := by simp; ring
        have hsmall : K_r * (K_tan_d * ε_c) < m₂ / 2 := by
          have hbound : 8 * K_tan_d * K_r / m₂ ≤ D_big :=
            (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          have hm1 : 8 * K_tan_d * K_r ≤ D_big * m₂ := (div_le_iff₀ hm₂_pos).mp hbound
          dsimp only [ε_c]
          rw [show K_r * (K_tan_d * (1 / (4 * D_big))) = K_tan_d * K_r / (4 * D_big) by ring,
            div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hm1, show (0 : ℝ) < D_big * m₂ by positivity, show (0 : ℝ) ≤ K_tan_d * K_r by positivity]
        linarith only [hsplit, hmain, h1, hsmall, (abs_le.mp herr).1]
      have hΨ_ld : LocalDiffeoAt Ψ (r, s) := by
        let Ψ_p : ℝ × ℝ → ℝ × ℝ := fun q => ((Ψ q).re, (Ψ q).im)
        have hΨp_cd : ContDiffAt ℝ ∞ Ψ_p (r, s) :=
          (Complex.reCLM.contDiff.contDiffAt.comp _ hΨ_at).prodMk
            (Complex.imCLM.contDiff.contDiffAt.comp _ hΨ_at)
        have hfd := (hΨ_at.differentiableAt (by simp)).hasFDerivAt
        have hvr_eq : fderiv ℝ Ψ (r, s) (1, 0) = vr := by
          have hc : HasDerivAt (fun x => Ψ (x, s)) (fderiv ℝ Ψ (r, s) (1, 0)) r :=
            hfd.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r s))
          exact hc.deriv.symm
        have hvs_eq : fderiv ℝ Ψ (r, s) (0, 1) = vs := by
          have hc : HasDerivAt (fun t => Ψ (r, t)) (fderiv ℝ Ψ (r, s) (0, 1)) s :=
            hfd.comp_hasDerivAt s ((hasDerivAt_const s r).prodMk (hasDerivAt_id s))
          exact hc.deriv.symm
        have h1 : HasFDerivAt (fun q => (Ψ_p q).1)
            (vr.re • ContinuousLinearMap.fst ℝ ℝ ℝ + vs.re • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) := by
          refine (Complex.reCLM.hasFDerivAt.comp (r, s) hfd).congr_fderiv (ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_)
          have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          change (fderiv ℝ Ψ (r, s) (x, y)).re = _
          conv_lhs => rw [hxy, map_add, map_smul, map_smul, hvr_eq, hvs_eq]
          simp [Complex.real_smul]; ring
        have h2 : HasFDerivAt (fun q => (Ψ_p q).2)
            (vr.im • ContinuousLinearMap.fst ℝ ℝ ℝ + vs.im • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) := by
          refine (Complex.imCLM.hasFDerivAt.comp (r, s) hfd).congr_fderiv (ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_)
          have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          change (fderiv ℝ Ψ (r, s) (x, y)).im = _
          conv_lhs => rw [hxy, map_add, map_smul, map_smul, hvr_eq, hvs_eq]
          simp [Complex.real_smul]; ring
        have hΨp_sm : OAI.GeometricTopology.SmoothEmbedding.SmoothNear Ψ_p (r, s) :=
          Filter.eventually_of_mem (hopen_Ψ.mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩) fun q hq =>
            (Complex.reCLM.contDiff.contDiffAt.comp q (hΨ_cd.contDiffAt (hopen_Ψ.mem_nhds hq))).prodMk
              (Complex.imCLM.contDiff.contDiffAt.comp q (hΨ_cd.contDiffAt (hopen_Ψ.mem_nhds hq)))
        have hdet_ne : vr.re * vs.im - vs.re * vr.im ≠ 0 := by
          rw [mul_comm vs.re vr.im]; exact hdet_pos.ne'
        have hld_p := l4BodyPush_localDiffeoAt_real2_of_det_pos hΨp_sm h1 h2 hdet_ne
        have heq_ld := l4BodyPush_localDiffeoAt_of_cle Complex.equivRealProdCLM.symm (Ψ_p (r, s))
        exact (hld_p.join heq_ld).congrNear (Eventually.of_forall fun q => by
          apply Complex.ext <;> simp [Ψ_p])
      rw [← hz_eq]
      exact (show LocalDiffeoAt d_fin (P (r, s)) from
        LocalDiffeoAt.of_comp_localDiffeoAt (f := P) (g := d_fin) (hΨ_ld.congrNear hev) hP_ld)
  -- Quantitative radial coordinate comparison for `w = Ψ (r, s)` with `1 - ε_c ≤ r ≤ 1`:
  have hΨ_ray : ∀ (r s : ℝ), 1 - ε_c ≤ r → r ≤ 1 →
      ∃ (c : ℝ) (s' : ℝ),
        0 < c ∧
        Ψ (r, s) = c • γ_r s' ∧
        |(1 - c) * c₁_r s' - (1 - r) * c₂_r s'| ≤ (m₂ / 8) * (1 - r) := by
    intro r s hr1 hr2
    have hd_nn : 0 ≤ 1 - r := by linarith
    have hdisp := hΨ_disp_le r s hr1 hr2
    have hdisp_half : K_disp * ε_c ≤ m_γ / 4 := by
      have hb : 8 * K_disp / m_γ ≤ D_big :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))))))
      have hm := (div_le_iff₀ hm_γ_pos).mp hb
      dsimp only [ε_c]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hm, show (0 : ℝ) ≤ K_disp by positivity]
    have hw_norm : m_γ / 2 ≤ ‖Ψ (r, s)‖ := by
      have htri := norm_sub_norm_le (γ_r s) (Ψ (r, s))
      rw [norm_sub_rev (γ_r s) (Ψ (r, s))] at htri
      have hkd : K_disp * (1 - r) ≤ K_disp * ε_c :=
        mul_le_mul_of_nonneg_left (by linarith only [hr1]) (by positivity)
      linarith only [htri, hdisp, hdisp_half, hγ_norm_ge s, hkd, hm_γ_pos]
    have hw_ne : Ψ (r, s) ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨v', hv'⟩ := hbij.2 (radialDirection (Ψ (r, s)))
    obtain ⟨s₀', _, hs₀'⟩ := circleParam_Ico (0 : ℝ) v'
    let k_sh : ℤ := round (α s - α s₀')
    let s' : ℝ := s₀' + (k_sh : ℝ)
    have hα_per_int : ∀ (k : ℤ) (t : ℝ), α (t + k) = α t + k :=
      fun k t => l4BodyPush_shift_int α hα_per k t
    have hcs' : circleParam s' = v' := by
      dsimp only [s']; rw [circleParam_add, circleParam_int, mul_one, hs₀']
    have hα_diff_half : |α s - α s'| ≤ 1 / 2 := by
      dsimp only [s', k_sh]; rw [hα_per_int]
      rw [show α s - (α s₀' + (round (α s - α s₀') : ℝ)) = (α s - α s₀') - round (α s - α s₀') by ring]
      exact abs_sub_round _
    have hrad_diff : ‖(radialDirection (Ψ (r, s))).val - (radialDirection (γ_r s)).val‖ ≤
        2 * K_disp * (1 - r) / m_γ := by
      have hgne : γ_r s ≠ 0 := hne _
      rw [l4BodyPush_radialDirection_val_ne hw_ne, l4BodyPush_radialDirection_val_ne hgne]
      have hid : ‖Ψ (r, s)‖⁻¹ • Ψ (r, s) - ‖γ_r s‖⁻¹ • γ_r s =
          ‖γ_r s‖⁻¹ • (Ψ (r, s) - γ_r s) + (‖Ψ (r, s)‖⁻¹ - ‖γ_r s‖⁻¹) • Ψ (r, s) := by
        rw [smul_sub, sub_smul]; abel
      rw [hid]
      have h1 : ‖‖γ_r s‖⁻¹ • (Ψ (r, s) - γ_r s)‖ ≤ ‖Ψ (r, s) - γ_r s‖ / m_γ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hm_γ_pos (hγ_norm_ge s)
      have h2 : ‖(‖Ψ (r, s)‖⁻¹ - ‖γ_r s‖⁻¹) • Ψ (r, s)‖ ≤ ‖Ψ (r, s) - γ_r s‖ / m_γ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hinv : ‖Ψ (r, s)‖⁻¹ - ‖γ_r s‖⁻¹ = (‖γ_r s‖ - ‖Ψ (r, s)‖) / (‖Ψ (r, s)‖ * ‖γ_r s‖) := by
          field_simp [(norm_pos_iff.mpr hw_ne).ne', (norm_pos_iff.mpr hgne).ne']
        rw [hinv, abs_div, abs_of_pos (mul_pos (norm_pos_iff.mpr hw_ne) (norm_pos_iff.mpr hgne))]
        have hsimp : |‖γ_r s‖ - ‖Ψ (r, s)‖| / (‖Ψ (r, s)‖ * ‖γ_r s‖) * ‖Ψ (r, s)‖ =
            |‖γ_r s‖ - ‖Ψ (r, s)‖| / ‖γ_r s‖ := by
          field_simp [(norm_pos_iff.mpr hw_ne).ne', (norm_pos_iff.mpr hgne).ne']
        rw [hsimp]
        calc |‖γ_r s‖ - ‖Ψ (r, s)‖| / ‖γ_r s‖
            ≤ ‖γ_r s - Ψ (r, s)‖ / ‖γ_r s‖ :=
              div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _)
          _ = ‖Ψ (r, s) - γ_r s‖ / ‖γ_r s‖ := by rw [norm_sub_rev]
          _ ≤ ‖Ψ (r, s) - γ_r s‖ / m_γ :=
              div_le_div_of_nonneg_left (norm_nonneg _) hm_γ_pos (hγ_norm_ge s)
      calc _ ≤ ‖Ψ (r, s) - γ_r s‖ / m_γ + ‖Ψ (r, s) - γ_r s‖ / m_γ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 * ‖Ψ (r, s) - γ_r s‖ / m_γ := by ring
        _ ≤ 2 * (K_disp * (1 - r)) / m_γ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdisp (by norm_num)) hm_γ_pos.le
        _ = 2 * K_disp * (1 - r) / m_γ := by ring
    have hchord_circle : 4 * |α s - α s'| ≤ ‖(circleParam (α s)).val - (circleParam (α s')).val‖ := by
      set θ := α s - α s'
      have heq_n : ‖(circleParam (α s)).val - (circleParam (α s')).val‖ =
          ‖(circleParam θ).val - 1‖ := by
        have hmul : (circleParam (α s)).val - (circleParam (α s')).val =
            (circleParam (α s')).val * ((circleParam θ).val - 1) := by
          rw [mul_sub, mul_one]
          have : (circleParam (α s')).val * (circleParam θ).val = (circleParam (α s' + θ)).val := by
            change (circleParam (α s') * circleParam θ).val = _
            rw [← circleParam_add]
          rw [this, show α s' + θ = α s by dsimp only [θ]; ring]
        rw [hmul, norm_mul, unitSphere.unit, one_mul]
      rw [heq_n, circleParam_val]
      have hsq : ‖Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) - 1‖ ^ 2 =
          (2 * Real.sin (Real.pi * θ)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.sin_ofReal_re,
          Complex.cos_ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im,
          Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero]
        have hpy : Real.cos (Real.pi * θ) ^ 2 + Real.sin (Real.pi * θ) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
          rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul]
          linarith only [hpy]
        have hsin2 : Real.sin (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
          rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.sin_two_mul]
        rw [hcos2, hsin2]
        nlinarith only [hpy, sq_nonneg (Real.sin (Real.pi * θ))]
      have hnorm_eq : ‖Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) - 1‖ =
          2 * |Real.sin (Real.pi * θ)| := by
        have hnn : 0 ≤ 2 * |Real.sin (Real.pi * θ)| := by positivity
        nlinarith only [hsq, hnn, sq_abs (Real.sin (Real.pi * θ)), norm_nonneg (Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) - 1)]
      rw [hnorm_eq]
      have hsin_lb : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
        have hpt0 : 0 ≤ Real.pi * |θ| := by positivity
        have hpt1 : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hα_diff_half]
        have hml := Real.mul_le_sin hpt0 hpt1
        have hsimp : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by field_simp [Real.pi_pos.ne']
        rw [hsimp] at hml
        rcases le_or_gt 0 θ with h0 | h0
        · rw [abs_of_nonneg h0] at hml ⊢
          exact hml.trans (le_abs_self _)
        · rw [abs_of_neg h0] at hml ⊢
          rw [show Real.pi * -θ = -(Real.pi * θ) by ring, Real.sin_neg] at hml
          exact hml.trans (neg_le_abs _)
      linarith
    have hs_diff : |s - s'| ≤ K_ang * (1 - r) := by
      have hα_lb : m_α * |s - s'| ≤ |α s - α s'| := by
        rcases le_or_gt s' s with hle | hlt
        · have hmono : MonotoneOn (fun t => α t - m_α * t) (Icc s' s) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              (hα_cd.continuous.sub (continuous_const.mul continuous_id)).continuousOn
              (fun t _ => ((hα_cd.differentiable (by simp) t).sub (differentiableAt_id.const_mul m_α)).differentiableWithinAt)
              (fun t _ => by
                have hd : HasDerivAt (fun x => α x - m_α * x) (deriv α t - m_α) t :=
                  ((hα_cd.differentiable (by simp) t).hasDerivAt).sub
                    (((hasDerivAt_id t).const_mul m_α).congr_deriv (by ring))
                rw [hd.deriv]; linarith [hα'_ge t])
          have h := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
          rw [abs_of_nonneg (by linarith only [hle]), abs_of_nonneg (by linarith only [hα_mono.monotone hle])]; linarith only [h]
        · have hmono : MonotoneOn (fun t => α t - m_α * t) (Icc s s') :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              (hα_cd.continuous.sub (continuous_const.mul continuous_id)).continuousOn
              (fun t _ => ((hα_cd.differentiable (by simp) t).sub (differentiableAt_id.const_mul m_α)).differentiableWithinAt)
              (fun t _ => by
                have hd : HasDerivAt (fun x => α x - m_α * x) (deriv α t - m_α) t :=
                  ((hα_cd.differentiable (by simp) t).hasDerivAt).sub
                    (((hasDerivAt_id t).const_mul m_α).congr_deriv (by ring))
                rw [hd.deriv]; linarith [hα'_ge t])
          have h := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hα_mono hlt])]; linarith
      have hv'_eq : radialDirection (γ v') = radialDirection (Ψ (r, s)) := hv'
      have hrw : ‖(circleParam (α s)).val - (circleParam (α s')).val‖ =
          ‖(radialDirection (Ψ (r, s))).val - (radialDirection (γ_r s)).val‖ := by
        rw [← hrad_eq s, ← hrad_eq s', hcs', hv'_eq, norm_sub_rev]
      rw [hrw] at hchord_circle
      have hα_ub : |α s - α s'| ≤ K_disp * (1 - r) / m_γ := by
        have hle := hchord_circle.trans hrad_diff
        have hdiv : 2 * K_disp * (1 - r) / m_γ = 2 * (K_disp * (1 - r) / m_γ) := by ring
        have hnn : 0 ≤ K_disp * (1 - r) / m_γ := by positivity
        linarith only [hle, hdiv, hnn]
      dsimp only [K_ang]
      rw [show K_disp / (m_γ * m_α) * (1 - r) = (K_disp * (1 - r) / m_γ) / m_α by field_simp [hm_γ_pos.ne', hm_α_pos.ne']]
      exact (le_div_iff₀ hm_α_pos).mpr (by linarith)
    let c : ℝ := ‖Ψ (r, s)‖ / ‖γ_r s'‖
    have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hw_ne) (norm_pos_iff.mpr (hne _))
    have hw_eq : Ψ (r, s) = c • γ_r s' := by
      dsimp only [c, γ_r]
      calc Ψ (r, s) = ‖Ψ (r, s)‖ • (radialDirection (Ψ (r, s))).val := (scale_radialDirection _).symm
        _ = ‖Ψ (r, s)‖ • (radialDirection (γ (circleParam s'))).val := by rw [← hv', ← hcs']
        _ = (‖Ψ (r, s)‖ / ‖γ (circleParam s')‖) • γ (circleParam s') := by
            rw [l4BodyPush_radialDirection_val_ne (hne _), smul_smul, div_eq_mul_inv]
    refine ⟨c, s', hc_pos, hw_eq, ?_⟩
    -- Compute `(1 - c) * c₁_r s' = n_in(s') · (Ψ(r, s) - γ_r s')`:
    have hlhs : (1 - c) * c₁_r s' = l4cDot (l4cNormal γ s') (Ψ (r, s) - γ_r s') := by
      rw [hw_eq, show c • γ_r s' - γ_r s' = (1 - c) • (-(γ_r s')) by rw [sub_smul, one_smul, smul_neg]; abel,
        l4cDot_smul_right, l4cNormal_dot_neg_curve]
    have hsplit : l4cDot (l4cNormal γ s') (Ψ (r, s) - γ_r s') - (1 - r) * c₂_r s' =
        (1 - r) * (c₂_r s - c₂_r s') +
        β r * l4cDot (l4cNormal γ s) (R_rem s (1 - r)) +
        l4cDot (l4cNormal γ s' - l4cNormal γ s) (Ψ (r, s) - γ_r s) +
        l4cDot (l4cNormal γ s') (γ_r s - γ_r s') := by
      have h1 := hΨ_norm_id r s
      have hsub : Ψ (r, s) - γ_r s' = (Ψ (r, s) - γ_r s) + (γ_r s - γ_r s') := by abel
      have hd_sub : ∀ a b v, l4cDot (a - b) v = l4cDot a v - l4cDot b v := fun a b v => by simp [l4cDot]; ring
      rw [hsub, l4cDot_add_right, hd_sub]; linarith
    rw [hlhs, hsplit]
    have he1 : |(1 - r) * (c₂_r s - c₂_r s')| ≤ M_dc2 * K_ang * (1 - r) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hd_nn]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := c₂_r) (s := uIcc s' s)
        (fun x _ => (hc₂_cd.differentiable (by simp) x).hasDerivAt.differentiableAt)
        (fun x _ => by simpa [Real.norm_eq_abs] using hdc2_le x) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have h1 := hmv.trans (mul_le_mul_of_nonneg_left hs_diff (by positivity))
      nlinarith only [hd_nn, h1]
    have he2 : |β r * l4cDot (l4cNormal γ s) (R_rem s (1 - r))| ≤ C_n * M_dd * (1 - r) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (hβ_bounds r).1]
      have h1 := (l4cDot_abs_le (l4cNormal γ s) (R_rem s (1 - r))).trans
        (mul_le_mul (by rw [hn_norm]; exact hγ'_le s)
          (hR_rem_le s (1 - r) (by rw [abs_of_nonneg hd_nn]; linarith only [hr1, hεc_le_q])) (norm_nonneg _) hC_n_pos.le)
      calc β r * |l4cDot _ _| ≤ 1 * (C_n * (M_dd * (1 - r) ^ 2)) :=
            mul_le_mul (hβ_bounds r).2 h1 (abs_nonneg _) zero_le_one
        _ = C_n * M_dd * (1 - r) ^ 2 := by ring
    have he3 : |l4cDot (l4cNormal γ s' - l4cNormal γ s) (Ψ (r, s) - γ_r s)| ≤
        M_g2 * K_ang * K_disp * (1 - r) ^ 2 := by
      have hnd : ‖l4cNormal γ s' - l4cNormal γ s‖ = ‖γ'_r s' - γ'_r s‖ := by
        have hsq : ‖l4cNormal γ s' - l4cNormal γ s‖ ^ 2 = ‖γ'_r s' - γ'_r s‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp [l4cNormal, γ'_r, γ_r, Complex.normSq_apply]; ring
        nlinarith only [hsq, norm_nonneg (l4cNormal γ s' - l4cNormal γ s), norm_nonneg (γ'_r s' - γ'_r s)]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ'_r) (s := uIcc s s')
        (fun x _ => (hγ'_r_cd.differentiable (by simp) x).hasDerivAt.differentiableAt)
        (fun x _ => hg2_le x) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, abs_sub_comm] at hmv
      have hnle : ‖l4cNormal γ s' - l4cNormal γ s‖ ≤ M_g2 * (K_ang * (1 - r)) := by
        rw [hnd]; exact hmv.trans (mul_le_mul_of_nonneg_left hs_diff (by positivity))
      exact (l4cDot_abs_le _ _).trans ((mul_le_mul hnle hdisp (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have he4 : |l4cDot (l4cNormal γ s') (γ_r s - γ_r s')| ≤ C_n * M_g2 * K_ang ^ 2 * (1 - r) ^ 2 := by
      have htan0 : l4cDot (l4cNormal γ s') ((s - s') • γ'_r s') = 0 := by
        rw [l4cDot_smul_right, l4cNormal_dot_tangent, mul_zero]
      rw [← sub_zero (l4cDot (l4cNormal γ s') (γ_r s - γ_r s')), ← htan0, ← l4cDot_sub_right]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun t => γ_r t - t • γ'_r s') (s := uIcc s' s) (C := M_g2 * |s - s'|)
        (fun x _ => ((hγ'_r_hasDeriv x).sub ((hasDerivAt_id x).smul_const _)).differentiableAt)
        (fun x hx => by
          have hd : deriv (fun t => γ_r t - t • γ'_r s') x = γ'_r x - γ'_r s' :=
            ((hγ'_r_hasDeriv x).sub (((hasDerivAt_id x).smul_const (γ'_r s')).congr_deriv (one_smul ℝ _))).deriv
          rw [hd]
          have hm2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ'_r) (s := uIcc s' x)
            (fun y _ => (hγ'_r_cd.differentiable (by simp) y).hasDerivAt.differentiableAt)
            (fun y _ => hg2_le y) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
          have hxle : |x - s'| ≤ |s - s'| := by
            rcases le_or_gt s' s with h | h
            · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
            · rw [uIcc_of_ge h.le] at hx; rw [abs_of_nonpos (by linarith [hx.2]), abs_of_neg (by linarith)]; linarith [hx.1]
          rw [Real.norm_eq_abs] at hm2
          exact hm2.trans (mul_le_mul_of_nonneg_left hxle (by positivity)))
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      have heq_sub : (γ_r s - s • γ'_r s') - (γ_r s' - s' • γ'_r s') =
          (γ_r s - γ_r s') - (s - s') • γ'_r s' := by rw [sub_smul]; abel
      rw [heq_sub, Real.norm_eq_abs] at hmv
      have hrem : ‖(γ_r s - γ_r s') - (s - s') • γ'_r s'‖ ≤ M_g2 * (K_ang * (1 - r)) ^ 2 := by
        calc _ ≤ M_g2 * |s - s'| * |s - s'| := hmv
          _ = M_g2 * |s - s'| ^ 2 := by ring
          _ ≤ M_g2 * (K_ang * (1 - r)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs_diff 2) (by positivity)
      exact (l4cDot_abs_le _ _).trans ((mul_le_mul (by rw [hn_norm]; exact hγ'_le s') hrem
        (norm_nonneg _) hC_n_pos.le).trans_eq (by ring))
    have hcoeff : (M_dc2 * K_ang + C_n * M_g2 * K_ang ^ 2 + M_g2 * K_ang * K_disp + C_n * M_dd) * ε_c ≤ m₂ / 8 := by
      have hb : 16 * (M_dc2 * K_ang + C_n * M_g2 * K_ang ^ 2 + M_g2 * K_ang * K_disp + C_n * M_dd) / m₂ ≤ D_big :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))
      have hm := (div_le_iff₀ hm₂_pos).mp hb
      dsimp only [ε_c]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hm, show (0 : ℝ) ≤ M_dc2 * K_ang + C_n * M_g2 * K_ang ^ 2 + M_g2 * K_ang * K_disp + C_n * M_dd by positivity]
    have hsq_le : (1 - r) ^ 2 ≤ ε_c * (1 - r) := by nlinarith only [hr1, hr2]
    have htot_nn : 0 ≤ M_dc2 * K_ang + C_n * M_g2 * K_ang ^ 2 + M_g2 * K_ang * K_disp + C_n * M_dd := by positivity
    have habs4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
      calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le (a + b + c) d
        _ ≤ (|a + b| + |c|) + |d| := add_le_add_left (abs_add_le (a + b) c) |d|
        _ ≤ ((|a| + |b|) + |c|) + |d| := add_le_add_left (add_le_add_left (abs_add_le a b) |c|) |d|
    have htri := habs4 ((1 - r) * (c₂_r s - c₂_r s'))
      (β r * l4cDot (l4cNormal γ s) (R_rem s (1 - r)))
      (l4cDot (l4cNormal γ s' - l4cNormal γ s) (Ψ (r, s) - γ_r s))
      (l4cDot (l4cNormal γ s') (γ_r s - γ_r s'))
    nlinarith only [htri, he1, he2, he3, he4, hcoeff, hsq_le, htot_nn, hd_nn]
  -- 2. Strict star-shaped interior on `ball 0 1`:
  have hfin_int : ∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_fin z = c • γ v := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases hlow : ‖z‖ ≤ 1 - ε_c
    · dsimp only [d_fin]; rw [ite_eq_left hlow]; exact hd_star_int z hz
    · push Not at hlow
      obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) (radialDirection z)
      have hzeq : ‖z‖ • (circleParam s).val = z := by rw [hs]; exact scale_radialDirection z
      rw [← hzeq, hΨ_eq hlow.le (by linarith)]
      obtain ⟨c, s', hc_pos, hweq, herr⟩ := hΨ_ray ‖z‖ s hlow.le hzn.le
      refine ⟨c, circleParam s', hc_pos.le, ?_, hweq⟩
      have hc1_pos : 0 < c₁_r s' := hvel s'
      have hpos : 0 < (1 - c) * c₁_r s' := by
        have h1 := (abs_le.mp herr).1
        have h2 := hc₂_ge s'
        nlinarith only [h1, h2, hzn, hm₂_pos]
      nlinarith only [hpos, hc1_pos]
  -- 3. Global injectivity on `closedUnitDisk`:
  have hfin_inj : InjOn d_fin closedUnitDisk := by
    -- First, `InjOn` on the outer collar annulus `1 - ε_c ≤ ‖z‖ ≤ 1` via two-dot-product MVT:
    have houter_inj : ∀ r₁ r₂ s₁ s₂ : ℝ, 1 - ε_c ≤ r₁ → r₁ ≤ 1 → 1 - ε_c ≤ r₂ → r₂ ≤ 1 →
        |s₁ - s₂| ≤ 1 / 2 → Ψ (r₁, s₁) = Ψ (r₂, s₂) → r₁ = r₂ ∧ s₁ = s₂ := by
      intro r₁ r₂ s₁ s₂ hr1a hr1b hr2a hr2b hds heq
      have hgd : ‖γ_r s₁ - γ_r s₂‖ ≤ 2 * K_disp * ε_c := by
        have hsub : γ_r s₁ - γ_r s₂ = (γ_r s₁ - Ψ (r₁, s₁)) + (Ψ (r₂, s₂) - γ_r s₂) := by rw [heq]; abel
        rw [hsub]
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev]
        have h1 := hΨ_disp_le r₁ s₁ hr1a hr1b
        have h2 := hΨ_disp_le r₂ s₂ hr2a hr2b
        nlinarith only [h1, h2, hr1a, hr2a, show (0 : ℝ) < K_disp by positivity]
      have hs_small : |s₁ - s₂| ≤ K_sep_s * ε_c := by
        have h := (hγ_chord s₁ s₂ hds).trans hgd
        dsimp only [K_sep_s]
        rw [show 2 * K_disp / c_ch * ε_c = (2 * K_disp * ε_c) / c_ch by ring]
        exact (le_div_iff₀ hc_ch_pos).mpr (by linarith)
      have hdiff0 : (Ψ (r₂, s₂) - Ψ (r₂, s₁)) + (Ψ (r₂, s₁) - Ψ (r₁, s₁)) = 0 := by rw [heq]; abel
      -- Normal dot product with `n_in(s₁)`:
      have hr_lb : (m₂ / 2) * |r₂ - r₁| ≤ |l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₁) - Ψ (r₁, s₁))| := by
        let g : ℝ → ℝ := fun x => l4cDot (l4cNormal γ s₁) (Ψ (x, s₁))
        have hg_deriv : ∀ x ∈ Icc (1 - ε_c) 1, HasDerivAt g (l4cDot (l4cNormal γ s₁) (deriv (fun t => Ψ (t, s₁)) x)) x := fun x hx => by
          have hd := hΨ_deriv_r x s₁ hx.1 (by linarith [hx.2])
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
          have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
          rw [hd.deriv]
          exact ((hre.const_mul (l4cNormal γ s₁).re).add (him.const_mul (l4cNormal γ s₁).im)).congr_deriv (by
            simp [l4cDot])
        have hanti : AntitoneOn (fun x => g x + (m₂ / 2) * x) (Icc (1 - ε_c) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun x hx => ((hg_deriv x hx).add ((hasDerivAt_id x).const_mul _)).continuousAt.continuousWithinAt)
            (fun x hx => ((hg_deriv x (interior_subset hx)).add ((hasDerivAt_id x).const_mul _)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              have hd : HasDerivAt (fun t => g t + (m₂ / 2) * t)
                  (l4cDot (l4cNormal γ s₁) (deriv (fun t => Ψ (t, s₁)) x) + m₂ / 2) x :=
                (hg_deriv x hx').add (((hasDerivAt_id x).const_mul (m₂ / 2)).congr_deriv (mul_one _))
              rw [hd.deriv]; linarith only [hΨ_norm_deriv_r x s₁ hx'.1 hx'.2])
        rw [show l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₁) - Ψ (r₁, s₁)) = g r₂ - g r₁ by exact l4cDot_sub_right _ _ _]
        rcases le_or_gt r₁ r₂ with hle | hlt
        · have h := hanti ⟨hr1a, hr1b⟩ ⟨hr2a, hr2b⟩ hle
          rw [abs_of_nonneg (by linarith only [hle]), abs_of_nonpos (by nlinarith only [h, hle, hm₂_pos])]; linarith only [h]
        · have h := hanti ⟨hr2a, hr2b⟩ ⟨hr1a, hr1b⟩ hlt.le
          rw [abs_of_neg (by linarith only [hlt]), abs_of_nonneg (by nlinarith only [h, hlt, hm₂_pos])]; linarith only [h]
      have hs_norm_ub : |l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₂) - Ψ (r₂, s₁))| ≤
          (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c * |s₂ - s₁| := by
        let q : ℝ → ℂ := fun t => Ψ (r₂, t) - t • γ'_r s₁
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := q) (s := uIcc s₁ s₂)
          (C := (K_tan_d + M_g2 * K_sep_s) * ε_c)
          (fun x _ => ((hΨ_deriv_s r₂ x hr2a (by linarith only [hr2b, hεc_pos])).sub ((hasDerivAt_id x).smul_const _)).differentiableAt)
          (fun x hx => by
            have hdsx := hΨ_deriv_s r₂ x hr2a (by linarith only [hr2b, hεc_pos])
            have hqd : deriv q x = deriv (fun t => Ψ (r₂, t)) x - γ'_r s₁ := by
              have hsub_d : HasDerivAt q (((1 - β r₂) • (γ'_r x + (1 - r₂) • deriv W_r x) + β r₂ • d1_Φ (x, 1 - r₂)) - γ'_r s₁) x :=
                hdsx.sub (((hasDerivAt_id x).smul_const (γ'_r s₁)).congr_deriv (one_smul ℝ _))
              rw [hsub_d.deriv, hdsx.deriv]
            rw [hqd]
            have h1 := hΨ_deriv_s_diff r₂ x hr2a hr2b
            have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ'_r) (s := uIcc s₁ x)
              (fun y _ => (hγ'_r_cd.differentiable (by simp) y).hasDerivAt.differentiableAt)
              (fun y _ => hg2_le y) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
            have hxle : |x - s₁| ≤ |s₁ - s₂| := by
              rcases le_or_gt s₁ s₂ with h | h
              · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg (by linarith only [hx.1]), abs_of_nonpos (by linarith only [h])]; linarith only [hx.2]
              · rw [uIcc_of_ge h.le] at hx; rw [abs_of_nonpos (by linarith only [hx.2]), abs_of_nonneg (by linarith only [h])]; linarith only [hx.1]
            rw [Real.norm_eq_abs] at h2
            have hsplit : deriv (fun t => Ψ (r₂, t)) x - γ'_r s₁ =
                (deriv (fun t => Ψ (r₂, t)) x - γ'_r x) + (γ'_r x - γ'_r s₁) := by abel
            rw [hsplit]
            refine (norm_add_le _ _).trans ?_
            have ha : K_tan_d * (1 - r₂) ≤ K_tan_d * ε_c := mul_le_mul_of_nonneg_left (by linarith only [hr2a]) (by positivity)
            have hb : M_g2 * |x - s₁| ≤ M_g2 * (K_sep_s * ε_c) :=
              mul_le_mul_of_nonneg_left (hxle.trans hs_small) (by positivity)
            linarith only [h1, h2, ha, hb])
          (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
        have hqsub : q s₂ - q s₁ = (Ψ (r₂, s₂) - Ψ (r₂, s₁)) - (s₂ - s₁) • γ'_r s₁ := by
          dsimp only [q]; rw [sub_smul]; abel
        rw [hqsub, Real.norm_eq_abs] at hmv
        have ht0 : l4cDot (l4cNormal γ s₁) ((s₂ - s₁) • γ'_r s₁) = 0 := by
          rw [l4cDot_smul_right, l4cNormal_dot_tangent, mul_zero]
        rw [← sub_zero (l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₂) - Ψ (r₂, s₁))), ← ht0, ← l4cDot_sub_right]
        exact (l4cDot_abs_le _ _).trans ((mul_le_mul (by rw [hn_norm]; exact hγ'_le s₁) hmv
          (norm_nonneg _) hC_n_pos.le).trans_eq (by ring))
      have heq_dot_n : |l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₁) - Ψ (r₁, s₁))| =
          |l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₂) - Ψ (r₂, s₁))| := by
        have h0 : l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₂) - Ψ (r₂, s₁)) +
            l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₁) - Ψ (r₁, s₁)) = 0 := by
          rw [← l4cDot_add_right, hdiff0]; simp [l4cDot]
        rw [show l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₁) - Ψ (r₁, s₁)) =
          -l4cDot (l4cNormal γ s₁) (Ψ (r₂, s₂) - Ψ (r₂, s₁)) by linarith, abs_neg]
      have hr_le_s : |r₂ - r₁| ≤ (2 * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c / m₂) * |s₂ - s₁| := by
        have h := hr_lb.trans (heq_dot_n.symm ▸ hs_norm_ub)
        rw [show 2 * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c / m₂ * |s₂ - s₁| =
          ((C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c * |s₂ - s₁|) / (m₂ / 2) by field_simp [hm₂_pos.ne']]
        exact (le_div_iff₀ (by linarith)).mpr (by linarith)
      -- Tangential norm estimate:
      have hs_tan_lb : (m_tan / 2) * |s₂ - s₁| ≤ ‖Ψ (r₂, s₂) - Ψ (r₂, s₁)‖ := by
        let q : ℝ → ℂ := fun t => Ψ (r₂, t) - t • γ'_r s₁
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := q) (s := uIcc s₁ s₂)
          (C := m_tan / 2)
          (fun x _ => ((hΨ_deriv_s r₂ x hr2a (by linarith only [hr2b, hεc_pos])).sub ((hasDerivAt_id x).smul_const _)).differentiableAt)
          (fun x hx => by
            have hdsx := hΨ_deriv_s r₂ x hr2a (by linarith only [hr2b, hεc_pos])
            have hqd : deriv q x = deriv (fun t => Ψ (r₂, t)) x - γ'_r s₁ := by
              have hsub_d : HasDerivAt q (((1 - β r₂) • (γ'_r x + (1 - r₂) • deriv W_r x) + β r₂ • d1_Φ (x, 1 - r₂)) - γ'_r s₁) x :=
                hdsx.sub (((hasDerivAt_id x).smul_const (γ'_r s₁)).congr_deriv (one_smul ℝ _))
              rw [hsub_d.deriv, hdsx.deriv]
            rw [hqd]
            have h1 := hΨ_deriv_s_diff r₂ x hr2a hr2b
            have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ'_r) (s := uIcc s₁ x)
              (fun y _ => (hγ'_r_cd.differentiable (by simp) y).hasDerivAt.differentiableAt)
              (fun y _ => hg2_le y) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
            have hxle : |x - s₁| ≤ |s₁ - s₂| := by
              rcases le_or_gt s₁ s₂ with h | h
              · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg (by linarith only [hx.1]), abs_of_nonpos (by linarith only [h])]; linarith only [hx.2]
              · rw [uIcc_of_ge h.le] at hx; rw [abs_of_nonpos (by linarith only [hx.2]), abs_of_nonneg (by linarith only [h])]; linarith only [hx.1]
            rw [Real.norm_eq_abs] at h2
            have hsplit : deriv (fun t => Ψ (r₂, t)) x - γ'_r s₁ =
                (deriv (fun t => Ψ (r₂, t)) x - γ'_r x) + (γ'_r x - γ'_r s₁) := by abel
            rw [hsplit]
            have hsm1 : K_tan_d * ε_c ≤ m_tan / 4 := by
              have hb : 8 * K_tan_d / m_tan ≤ D_big :=
                (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans (le_max_right _ _))))
              have hm := (div_le_iff₀ hm_tan_pos).mp hb
              dsimp only [ε_c]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith only [hm, show (0 : ℝ) ≤ K_tan_d by positivity]
            have hsm2 : M_g2 * K_sep_s * ε_c ≤ m_tan / 4 := by
              have hb : 8 * M_g2 * K_sep_s / m_tan ≤ D_big :=
                (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
                    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))
              have hm := (div_le_iff₀ hm_tan_pos).mp hb
              dsimp only [ε_c]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith only [hm, show (0 : ℝ) ≤ M_g2 * K_sep_s by positivity]
            have ha := mul_le_mul_of_nonneg_left (show 1 - r₂ ≤ ε_c by linarith only [hr2a]) (show (0 : ℝ) ≤ K_tan_d by positivity)
            have hb := mul_le_mul_of_nonneg_left (hxle.trans hs_small) (show (0 : ℝ) ≤ M_g2 by positivity)
            refine (norm_add_le _ _).trans ?_
            linarith only [h1, h2, ha, hb, hsm1, hsm2])
          (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
        have hqsub : q s₂ - q s₁ = (Ψ (r₂, s₂) - Ψ (r₂, s₁)) - (s₂ - s₁) • γ'_r s₁ := by
          dsimp only [q]; rw [sub_smul]; abel
        rw [hqsub, Real.norm_eq_abs] at hmv
        have htri := norm_sub_norm_le ((s₂ - s₁) • γ'_r s₁) (Ψ (r₂, s₂) - Ψ (r₂, s₁))
        rw [norm_sub_rev ((s₂ - s₁) • γ'_r s₁) _, norm_smul, Real.norm_eq_abs] at htri
        have hm_le : m_tan * |s₂ - s₁| ≤ |s₂ - s₁| * ‖γ'_r s₁‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hγ'_ge s₁) (abs_nonneg _)
        linarith only [hmv, htri, hm_le]
      have hr_norm_ub : ‖Ψ (r₂, s₁) - Ψ (r₁, s₁)‖ ≤ K_r * |r₂ - r₁| := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x => Ψ (x, s₁)) (s := uIcc r₁ r₂)
          (fun x hx => by
            have hxI : x ∈ Icc (1 - ε_c) 1 := by
              rcases le_or_gt r₁ r₂ with h | h
              · rw [uIcc_of_le h] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
              · rw [uIcc_of_ge h.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            exact (hΨ_deriv_r x s₁ hxI.1 (by linarith [hxI.2])).differentiableAt)
          (fun x hx => by
            have hxI : x ∈ Icc (1 - ε_c) 1 := by
              rcases le_or_gt r₁ r₂ with h | h
              · rw [uIcc_of_le h] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
              · rw [uIcc_of_ge h.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            exact hΨ_deriv_r_norm x s₁ hxI.1 hxI.2)
          (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
        simpa [Real.norm_eq_abs] using hmv
      have hneq_n : ‖Ψ (r₂, s₂) - Ψ (r₂, s₁)‖ = ‖Ψ (r₂, s₁) - Ψ (r₁, s₁)‖ := by
        rw [show Ψ (r₂, s₂) - Ψ (r₂, s₁) = -(Ψ (r₂, s₁) - Ψ (r₁, s₁)) by exact eq_neg_of_add_eq_zero_left hdiff0, norm_neg]
      have hcontr : K_r * (2 * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c / m₂) < m_tan / 2 := by
        have hb : 32 * K_r * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) / (m₂ * m_tan) ≤ D_big :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
        have hm := (div_le_iff₀ (mul_pos hm₂_pos hm_tan_pos)).mp hb
        have hsimp : K_r * (2 * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c / m₂) =
            K_r * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) / (2 * D_big * m₂) := by
          dsimp only [ε_c]; field_simp [hD_pos.ne', hm₂_pos.ne']; ring
        rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hm, show (0 : ℝ) < D_big * (m₂ * m_tan) by positivity, show (0 : ℝ) ≤ K_r * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) by positivity]
      have hs_eq0 : |s₂ - s₁| = 0 := by
        by_contra hne0
        have hpos : 0 < |s₂ - s₁| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
        have hchain : (m_tan / 2) * |s₂ - s₁| ≤
            (K_r * (2 * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c / m₂)) * |s₂ - s₁| := by
          calc (m_tan / 2) * |s₂ - s₁| ≤ ‖Ψ (r₂, s₂) - Ψ (r₂, s₁)‖ := hs_tan_lb
            _ = ‖Ψ (r₂, s₁) - Ψ (r₁, s₁)‖ := hneq_n
            _ ≤ K_r * |r₂ - r₁| := hr_norm_ub
            _ ≤ K_r * ((2 * (C_n * M_g2 * K_sep_s + C_n * K_tan_d) * ε_c / m₂) * |s₂ - s₁|) :=
                mul_le_mul_of_nonneg_left hr_le_s (by positivity)
            _ = _ := by ring
        nlinarith only [hcontr, hchain, hpos]
      have hs_eq : s₁ = s₂ := by linarith [abs_eq_zero.mp hs_eq0]
      have hr_eq0 : |r₂ - r₁| = 0 := le_antisymm (by rw [hs_eq0, mul_zero] at hr_le_s; exact hr_le_s) (abs_nonneg _)
      exact ⟨by linarith [abs_eq_zero.mp hr_eq0], hs_eq⟩
    -- Cross-region separation: `‖z₁‖ ≤ 1 - ε_c` cannot hit `‖z₂‖ ≥ 1 - (3/4) ε_c`!
    have hcross_sep : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ 1 - ε_c → 1 - 3 / 4 * ε_c ≤ ‖z₂‖ → ‖z₂‖ ≤ 1 →
        d_fin z₁ ≠ d_fin z₂ := by
      intro z₁ z₂ hz1 hz2a hz2b heq
      have hd1 : d_fin z₁ = d_star z₁ := by dsimp only [d_fin]; rw [ite_eq_left hz1]
      obtain ⟨s₂, _, hs₂⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₂)
      have hz2_eq : ‖z₂‖ • (circleParam s₂).val = z₂ := by rw [hs₂]; exact scale_radialDirection z₂
      have hd2 : d_fin z₂ = Ψ (‖z₂‖, s₂) := by
        conv_lhs => rw [← hz2_eq]
        exact hΨ_eq (by linarith only [hz2a, hεc_pos]) (by linarith only [hz2b, hεc_pos])
      obtain ⟨c₂, s', hc₂_pos, hw₂, herr₂⟩ := hΨ_ray ‖z₂‖ s₂ (by linarith) hz2b
      -- Compare with `d_star z₁ = c₁ • γ_r s'` via `hd_star_int` / `hd_star_outer`!
      rw [hd1, hd2, hw₂] at heq
      -- `1 - c₂`:
      have h1mc2 : (1 - c₂) * c₁_r s' ≤ (7 / 8) * ε_c * c₂_r s' := by
        have h1 := (abs_le.mp herr₂).2
        have h2 : 1 - ‖z₂‖ ≤ (3 / 4) * ε_c := by linarith only [hz2a]
        nlinarith only [h1, h2, hz2b, hc₂_ge s', hm₂_pos]
      -- Compare `z₁` with `w_ref := (1 - ε_c) • (circleParam s').val`:
      let w_ref : ℂ := (1 - ε_c) • (circleParam s').val
      have hw_ref_norm : ‖w_ref‖ = 1 - ε_c := by
        dsimp only [w_ref]; rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one]
      have hw_ref_eq : d_star w_ref = (1 - κ_r s' * ε_c) • γ_r s' := by
        rw [hd_star_outer w_ref (by rw [hw_ref_norm]; linarith) (by rw [hw_ref_norm]; linarith),
          hw_ref_norm, show radialDirection w_ref = circleParam s' from
            radialDirection_fromPolar (q := (circleParam s', 1 - ε_c)) (by linarith),
          hκ_eq s']
        dsimp only [γ_r]; congr 1; ring
      have hc2_gt : 1 - κ_r s' * ε_c < c₂ := by
        have h1 : (1 - (1 - κ_r s' * ε_c)) * c₁_r s' = ε_c * c₂_r s' := by
          dsimp only [κ_r, c₁_r]; field_simp [(hvel s').ne']; ring
        have hc1_pos : 0 < c₁_r s' := hvel s'
        have hc2_pos' : 0 < c₂_r s' := hΦ_in s'
        nlinarith only [h1, h1mc2, hc1_pos, hc2_pos', hεc_pos]
      -- So `c₂ = 1 - κ_r s' * (1 - r_ref)` for a unique `r_ref ∈ (1 - ε_c, 1 + ε₀ / 2]`!
      let r_ref : ℝ := 1 - (1 - c₂) / κ_r s'
      have hκ_pos' : 0 < κ_r s' := div_pos (hΦ_in s') (hvel s')
      have hr_ref_gt : 1 - ε_c < r_ref := by
        dsimp only [r_ref]; have : (1 - c₂) / κ_r s' < ε_c := (div_lt_iff₀ hκ_pos').mpr (by linarith only [hc2_gt])
        linarith only [this]
      have hr_ref_le : r_ref ≤ 1 := by
        dsimp only [r_ref]
        have hnn : 0 ≤ (1 - c₂) * c₁_r s' := by
          have h1 := (abs_le.mp herr₂).1; nlinarith only [h1, hz2b, hc₂_ge s', hm₂_pos]
        have h1mc2_nn : 0 ≤ 1 - c₂ := by nlinarith only [hnn, hvel s']
        have : 0 ≤ (1 - c₂) / κ_r s' := div_nonneg h1mc2_nn hκ_pos'.le
        linarith
      let z_ref : ℂ := r_ref • (circleParam s').val
      have hz_ref_norm : ‖z_ref‖ = r_ref := by
        dsimp only [z_ref]; rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one]
      have hz_ref_eq : d_star z_ref = c₂ • γ_r s' := by
        rw [hd_star_outer z_ref (by rw [hz_ref_norm]; linarith) (by rw [hz_ref_norm]; linarith),
          hz_ref_norm, show radialDirection z_ref = circleParam s' from
            radialDirection_fromPolar (q := (circleParam s', r_ref)) (by linarith),
          hκ_eq s']
        dsimp only [r_ref, γ_r]; congr 1; field_simp [hκ_pos'.ne']; ring
      have hz_eq := hd_star_diffeo.injOn (mem_closedBall_zero_iff.mpr (by linarith))
        (mem_closedBall_zero_iff.mpr (by rw [hz_ref_norm]; linarith)) (heq.trans hz_ref_eq.symm)
      have := congrArg norm hz_eq
      rw [hz_ref_norm] at this; linarith
    intro z₁ hz₁ z₂ hz₂ heq
    have hn₁ : ‖z₁‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz₁
    have hn₂ : ‖z₂‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz₂
    by_cases h1 : ‖z₁‖ ≤ 1 - 3 / 4 * ε_c
    · by_cases h2 : ‖z₂‖ ≤ 1 - 3 / 4 * ε_c
      · have hd1 : d_fin z₁ = d_star z₁ := by
          dsimp only [d_fin]
          split_ifs with hl
          · rfl
          · rw [hβ_0 h1]; simp
        have hd2 : d_fin z₂ = d_star z₂ := by
          dsimp only [d_fin]
          split_ifs with hl
          · rfl
          · rw [hβ_0 h2]; simp
        exact hd_star_diffeo.injOn (mem_closedBall_zero_iff.mpr (by linarith))
          (mem_closedBall_zero_iff.mpr (by linarith)) (hd1.symm.trans (heq.trans hd2))
      · push Not at h2
        by_cases h1' : ‖z₁‖ ≤ 1 - ε_c
        · exact (hcross_sep z₁ z₂ h1' h2.le hn₂ heq).elim
        · push Not at h1'
          obtain ⟨s₁, _, hs₁⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₁)
          obtain ⟨s₂', _, hs₂'⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₂)
          obtain ⟨s₂, hcs₂, hds⟩ := hex_close_rep s₁ s₂'
          have hz1_eq : ‖z₁‖ • (circleParam s₁).val = z₁ := by rw [hs₁]; exact scale_radialDirection z₁
          have hz2_eq : ‖z₂‖ • (circleParam s₂).val = z₂ := by rw [hcs₂, hs₂']; exact scale_radialDirection z₂
          have hd1_eq : d_fin (‖z₁‖ • (circleParam s₁).val) = Ψ (‖z₁‖, s₁) :=
            hΨ_eq h1'.le (by linarith only [hn₁, hεc_pos])
          have hd2_eq : d_fin (‖z₂‖ • (circleParam s₂).val) = Ψ (‖z₂‖, s₂) :=
            hΨ_eq (by linarith only [h2, hεc_pos]) (by linarith only [hn₂, hεc_pos])
          have hΨ : Ψ (‖z₁‖, s₁) = Ψ (‖z₂‖, s₂) := by
            rw [← hd1_eq, ← hd2_eq, hz1_eq, hz2_eq]; exact heq
          obtain ⟨hreq, hseq⟩ := houter_inj ‖z₁‖ ‖z₂‖ s₁ s₂ h1'.le hn₁ (by linarith) hn₂ hds hΨ
          rw [← hz1_eq, ← hz2_eq, hreq, hseq]
    · push Not at h1
      by_cases h2' : ‖z₂‖ ≤ 1 - ε_c
      · exact (hcross_sep z₂ z₁ h2' h1.le hn₁ heq.symm).elim
      · push Not at h2'
        obtain ⟨s₁, _, hs₁⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₁)
        obtain ⟨s₂', _, hs₂'⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₂)
        obtain ⟨s₂, hcs₂, hds⟩ := hex_close_rep s₁ s₂'
        have hz1_eq : ‖z₁‖ • (circleParam s₁).val = z₁ := by rw [hs₁]; exact scale_radialDirection z₁
        have hz2_eq : ‖z₂‖ • (circleParam s₂).val = z₂ := by rw [hcs₂, hs₂']; exact scale_radialDirection z₂
        have hd1_eq : d_fin (‖z₁‖ • (circleParam s₁).val) = Ψ (‖z₁‖, s₁) :=
          hΨ_eq (by linarith only [h1, hεc_pos]) (by linarith only [hn₁, hεc_pos])
        have hd2_eq : d_fin (‖z₂‖ • (circleParam s₂).val) = Ψ (‖z₂‖, s₂) :=
          hΨ_eq h2'.le (by linarith only [hn₂, hεc_pos])
        have hΨ : Ψ (‖z₁‖, s₁) = Ψ (‖z₂‖, s₂) := by
          rw [← hd1_eq, ← hd2_eq, hz1_eq, hz2_eq]; exact heq
        obtain ⟨hreq, hseq⟩ := houter_inj ‖z₁‖ ‖z₂‖ s₁ s₂ (by linarith) hn₁ h2'.le hn₂ hds hΨ
        rw [← hz1_eq, ← hz2_eq, hreq, hseq]
  -- 4. Exact two-sided collar germ near `unitCircleSet`:
  have hfin_germ : ∀ᶠ z in 𝓝ˢ unitCircleSet, d_fin z = Φ_col (radialDirection z, 1 - ‖z‖) := by
    let U : Set ℂ := {z : ℂ | 1 - 1 / 2 * ε_c < ‖z‖}
    have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hsub : unitCircleSet ⊆ U := fun z hz => by
      rw [mem_unitCircleSet] at hz; change 1 - 1 / 2 * ε_c < ‖z‖; linarith
    refine Filter.eventually_of_mem (hUo.mem_nhdsSet.mpr hsub) fun z hz => ?_
    change 1 - 1 / 2 * ε_c < ‖z‖ at hz
    dsimp only [d_fin]
    rw [ite_eq_right (by linarith), hβ_1 hz.le]; simp
  exact ⟨d_fin, ⟨hfin_ld, hfin_inj⟩, hfin_germ, hfin_int⟩

end StarShapedDisk

/-! ## Section 4 — Exact Star-Shapedness of `fsKinkTeardropInt` around `(3/4, 0)` -/

section TeardropStarShaped

/-- Elementary strictly decreasing quotient `(1 - x)(2x - 1)² / (x c²)` along rays from `(3/4, 0)`:
if `1/2 < x ≤ 1` and `y² ≤ (1 - x)(2x - 1)² / x`, then for every `0 ≤ c < 1`,
`(x_c, y_c) = (3/4 + c(x - 3/4), c y)` satisfies `1/2 < x_c < 1` and `y_c² < (1 - x_c)(2 x_c - 1)² / x_c`! -/
theorem l4BodyPush_teardropInt_starShaped {x y c : ℝ}
    (hx1 : 1 / 2 < x) (hx2 : x ≤ 1)
    (hy : y ^ 2 ≤ (1 - x) * (2 * x - 1) ^ 2 / x)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let xc := 3 / 4 + c * (x - 3 / 4)
    let yc := c * y
    1 / 2 < xc ∧ xc < 1 ∧ yc ^ 2 < (1 - xc) * (2 * xc - 1) ^ 2 / xc := by
  intro xc yc
  have hxc1 : 1 / 2 < xc := by dsimp only [xc]; nlinarith
  have hxc2 : xc < 1 := by dsimp only [xc]; nlinarith
  refine ⟨hxc1, hxc2, ?_⟩
  rcases hc0.eq_or_lt with rfl | hc_pos
  · dsimp only [xc, yc]; norm_num
  · let h : ℝ → ℝ := fun t => (1 - t) * (2 * t - 1) ^ 2 / t
    let q : ℝ → ℝ := fun s => h (3 / 4 + s * (x - 3 / 4)) / s ^ 2
    have hq_deriv : ∀ s ∈ Icc c 1,
        HasDerivAt q
          (-((2 * (3 / 4 + s * (x - 3 / 4)) - 1) *
            ((2 * (3 / 4 + s * (x - 3 / 4)) - 3 / 2) ^ 2 + 3 / 4)) /
            (4 * (3 / 4 + s * (x - 3 / 4)) ^ 2 * s ^ 3)) s := fun s hs => by
      set xs := 3 / 4 + s * (x - 3 / 4)
      have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hs.1
      have hxs_pos : 0 < xs := by dsimp only [xs]; nlinarith [hs.1, hs.2]
      have hxs_d : HasDerivAt (fun u => 3 / 4 + u * (x - 3 / 4)) (x - 3 / 4) s := by
        simpa using ((hasDerivAt_id s).mul_const (x - 3 / 4)).const_add (3 / 4 : ℝ)
      have hh_d : HasDerivAt h ((-8 * xs ^ 3 + 8 * xs ^ 2 - 1) / xs ^ 2) xs := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 xs := by
          simpa using ((hasDerivAt_id xs).const_mul (2 : ℝ)).sub_const (1 : ℝ)
        have hsq : HasDerivAt (fun t : ℝ => (2 * t - 1) ^ 2) (4 * (2 * xs - 1)) xs :=
          (hlin.pow 2).congr_deriv (by ring)
        have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) xs :=
          ((hasDerivAt_const xs (1 : ℝ)).sub (hasDerivAt_id xs)).congr_deriv (by ring)
        have hnum : HasDerivAt (fun t : ℝ => (1 - t) * (2 * t - 1) ^ 2)
            ((-1) * (2 * xs - 1) ^ 2 + (1 - xs) * (4 * (2 * xs - 1))) xs := h1m.mul hsq
        refine (hnum.div (hasDerivAt_id xs) hxs_pos.ne').congr_deriv ?_
        change ((-1) * (2 * xs - 1) ^ 2 + (1 - xs) * (4 * (2 * xs - 1))) * xs -
            (1 - xs) * (2 * xs - 1) ^ 2 * 1 |> fun num => num / xs ^ 2 = (-8 * xs ^ 3 + 8 * xs ^ 2 - 1) / xs ^ 2
        field_simp [hxs_pos.ne']; ring
      have hcomp := hh_d.comp s hxs_d
      have hs2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by ring)
      refine (hcomp.div hs2 (pow_ne_zero 2 hs_pos.ne')).congr_deriv ?_
      have hxs_sub : s * (x - 3 / 4) = xs - 3 / 4 := by dsimp only [xs]; ring
      change ((-8 * xs ^ 3 + 8 * xs ^ 2 - 1) / xs ^ 2 * (x - 3 / 4) * s ^ 2 -
          ((1 - xs) * (2 * xs - 1) ^ 2 / xs) * (2 * s)) / (s ^ 2) ^ 2 =
        -((2 * xs - 1) * ((2 * xs - 3 / 2) ^ 2 + 3 / 4)) / (4 * xs ^ 2 * s ^ 3)
      rw [show (-8 * xs ^ 3 + 8 * xs ^ 2 - 1) / xs ^ 2 * (x - 3 / 4) * s ^ 2 =
            (-8 * xs ^ 3 + 8 * xs ^ 2 - 1) / xs ^ 2 * (s * (x - 3 / 4)) * s by ring, hxs_sub]
      field_simp [hxs_pos.ne', hs_pos.ne']
      ring
    have hq_anti : StrictAntiOn q (Icc c 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(hq_deriv s hs').deriv]
          have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hs'.1
          have hxs1 : 1 / 2 < 3 / 4 + s * (x - 3 / 4) := by nlinarith [hs'.1, hs'.2]
          refine div_neg_of_neg_of_pos ?_ (by positivity)
          nlinarith [sq_nonneg (2 * (3 / 4 + s * (x - 3 / 4)) - 3 / 2)])
    have hlt := hq_anti (left_mem_Icc.mpr hc1.le) (right_mem_Icc.mpr hc1.le) hc1
    have hq1 : q 1 = h x := by dsimp only [q]; ring_nf
    rw [hq1] at hlt
    have hqc : y ^ 2 < h xc / c ^ 2 := lt_of_le_of_lt hy hlt
    have hmul := (lt_div_iff₀ (sq_pos_of_pos hc_pos)).mp hqc
    dsimp only [yc, h] at hmul ⊢
    nlinarith

end TeardropStarShaped

/-! ## Section 5 — Convex Resolution Cylinder (`l4BodyPush_resCyl`, `l4BodyPush_thickRes`, `l4BodyPush_capParam`) -/

section ConvexResolution

/-- Convex-profile resolution cylinder replacing OAI's opaque `smoothedAbs t` with `l4BodyPush_convexAbs t`. -/
def l4BodyPush_resCyl (t : ℝ) (x : openCylinder) : complexTwoSpace :=
  (l4BodyPush_convexAbs t x.2 • x.1.val, x.2 • x.1.val)

/-- Convex-profile thickened resolution cylinder matching `l4BodyPush_capParam t` at `x.2 = 0`. -/
def l4BodyPush_thickRes (t : ℝ) (y : openCylinder × ℂ) : complexTwoSpace :=
  ((l4BodyPush_convexAbs t y.1.2 * (1 - y.2.re)) • y.1.1.val,
    toComplex y.1.2 y.2.im * y.1.1.val)

/-- Convex-profile `.first` thimble cap with exact radius `l4BodyPush_c0 * t = l4BodyPush_convexAbs t 0`. -/
def l4BodyPush_capParam (t : ℝ) (z : ℂ) : complexTwoSpace :=
  ((l4BodyPush_c0 * t) • z, 0)

/-- Inverse resolution coordinates for `l4BodyPush_thickRes t` on `{z | z.1 ≠ 0}`. -/
def l4BodyPush_resCoords (t : ℝ) (z : complexTwoSpace) : openCylinder × ℂ :=
  ((radialDirection z.1, (rotatingCoordinate z).re),
    toComplex (1 - ‖z.1‖ * (l4BodyPush_convexAbs t (rotatingCoordinate z).re)⁻¹) (rotatingCoordinate z).im)

lemma l4BodyPush_convexAbs_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < l4BodyPush_convexAbs t s :=
  lt_of_lt_of_le (mul_pos l4BodyPush_c0_bounds.1 ht) (l4BodyPush_convexAbs_ge_abs ht s).2

@[simp] lemma l4BodyPush_thickRes_zero (t : ℝ) (y : openCylinder) :
    l4BodyPush_thickRes t (y, 0) = l4BodyPush_resCyl t y := by
  simp [l4BodyPush_thickRes, l4BodyPush_resCyl]

@[simp] lemma l4BodyPush_thickRes_eq_capParam (t : ℝ) (z : ℂ) :
    l4BodyPush_thickRes t ((radialDirection z, 0), (1 - (‖z‖ : ℂ))) = l4BodyPush_capParam t z := by
  simp only [l4BodyPush_thickRes, l4BodyPush_capParam]
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_sub_cancel,
    l4BodyPush_convexAbs_zero, mul_smul, scale_radialDirection]
  simp

lemma l4BodyPush_resCyl_of_cone {t : ℝ} (ht : 0 < t) {x : openCylinder} (hx : t ≤ |x.2|) :
    l4BodyPush_resCyl t x = resolutionCylinder 0 x := by
  simp [l4BodyPush_resCyl, resolutionCylinder, smoothedAbs_zero,
    l4BodyPush_convexAbs_agreesOutside ht hx]

lemma l4BodyPush_resCoords_left {t : ℝ} (ht : 0 < t) {y : openCylinder × ℂ} (hy : y.2.re < 1) :
    l4BodyPush_resCoords t (l4BodyPush_thickRes t y) = y := by
  rcases y with ⟨⟨x, d⟩, z⟩
  have hpos_ρ := l4BodyPush_convexAbs_pos ht d
  let m := l4BodyPush_convexAbs t d * (1 - z.re)
  have hm : 0 < m := mul_pos hpos_ρ (sub_pos.mpr hy)
  have he : radialDirection (l4BodyPush_thickRes t ((x, d), z)).1 = x :=
    radialDirection_fromPolar (q := (x, m)) hm
  have hr : ‖(l4BodyPush_thickRes t ((x, d), z)).1‖ = m :=
    norm_fromPolar (q := (x, m)) hm.le
  have hj : rotatingCoordinate (l4BodyPush_thickRes t ((x, d), z)) = toComplex d z.im := by
    simp only [rotatingCoordinate, l4BodyPush_thickRes]
    rw [show radialDirection ((l4BodyPush_convexAbs t d * (1 - z.re)) • x.val) = x from he]
    exact mul_inv_cancel_right₀ (unitSphere.ne x) _
  unfold l4BodyPush_resCoords
  rw [he, hr, hj, toComplex_re, toComplex_im, show m = l4BodyPush_convexAbs t d * (1 - z.re) from rfl,
    mul_comm (l4BodyPush_convexAbs t d) (1 - z.re), mul_inv_cancel_right₀ hpos_ρ.ne',
    sub_sub_cancel, toComplex_pair]

lemma l4BodyPush_thickRes_thickening {t : ℝ} (ht : 0 < t) (x : openCylinder) :
    ThickeningAt (l4BodyPush_thickRes t) (l4BodyPush_resCyl t) x := by
  have hρ_sm : ∀ s : ℝ, SmoothAt (l4BodyPush_convexAbs t) s := fun s =>
    SmoothAt.of_contDiff (l4BodyPush_contDiff_convexAbs ht)
  have hcoord_sm : ∀ {z : complexTwoSpace}, z.1 ≠ 0 → SmoothAt (l4BodyPush_resCoords t) z := by
    intro z hz
    have hrot : SmoothAt rotatingCoordinate z := by
      have he := unitSphere.ne (radialDirection z.1)
      unfold rotatingCoordinate; fun_prop (disch := assumption)
    suffices ∀ f : complexTwoSpace → ℂ, SmoothAt f z →
        SmoothAt (fun u => ((radialDirection u.1, (f u).re),
          toComplex (1 - ‖u.1‖ * (l4BodyPush_convexAbs t (f u).re)⁻¹) (f u).im)) z from
      this _ hrot
    intro f hf
    have hne : l4BodyPush_convexAbs t (f z).re ≠ 0 := (l4BodyPush_convexAbs_pos ht _).ne'
    fun_prop (disch := assumption)
  have hv : LeftInverseGerm (l4BodyPush_thickRes t) (l4BodyPush_resCoords t) (x, 0) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hρ_sm; unfold l4BodyPush_thickRes; fun_prop
    · rw [l4BodyPush_thickRes_zero]
      exact hcoord_sm (smul_ne_zero (l4BodyPush_convexAbs_pos ht _).ne' (unitSphere.ne _))
    · exact ((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (by simp))).mono fun y hy => l4BodyPush_resCoords_left ht hy
  exact ⟨hv.immersionAt.localDiffeoAt_of_dim_eq
    (by simp [localDim_split, size_unitCircle, localDim_eq_finrank, Complex.finrank_real_complex]),
    Eventually.of_forall fun _ => l4BodyPush_thickRes_zero t _⟩

lemma l4BodyPush_resCyl_embeddingOn {t : ℝ} (ht : 0 < t) :
    EmbeddingOn (l4BodyPush_resCyl t) univ := by
  have hl : LeftInverse (fun z => (l4BodyPush_resCoords t z).1) (l4BodyPush_resCyl t) := fun x => by
    conv_lhs => dsimp only; rw [← l4BodyPush_thickRes_zero t x, l4BodyPush_resCoords_left ht (by simp)]
  exact ⟨fun x _ => (l4BodyPush_thickRes_thickening ht x).immersionAt, hl.injective.injOn⟩

lemma l4BodyPush_capParam_embeddingOn {t : ℝ} (ht : 0 < t) :
    EmbeddingOn (l4BodyPush_capParam t) univ := by
  have hct : 0 < l4BodyPush_c0 * t := mul_pos l4BodyPush_c0_bounds.1 ht
  have hu : ∀ x, LeftInverseGerm (l4BodyPush_capParam t) (fun z => (l4BodyPush_c0 * t)⁻¹ • z.1) x := fun x =>
    ⟨by unfold l4BodyPush_capParam; fun_prop, by fun_prop,
     Eventually.of_forall fun _ => inv_smul_smul₀ hct.ne' _⟩
  exact ⟨fun x _ => (hu x).immersionAt,
    (show LeftInverse (fun z : complexTwoSpace => (l4BodyPush_c0 * t)⁻¹ • z.1) (l4BodyPush_capParam t)
      from fun x => (hu x).leftInverse_apply).injective.injOn⟩

lemma l4BodyPush_resCyl_eq_capParam_iff {t : ℝ} (ht : 0 < t) {x : openCylinder} {z : ℂ} :
    l4BodyPush_resCyl t x = l4BodyPush_capParam t z ↔ x.2 = 0 ∧ z = x.1.val := by
  constructor
  · intro he
    rcases x with ⟨u, d⟩
    have hct : 0 < l4BodyPush_c0 * t := mul_pos l4BodyPush_c0_bounds.1 ht
    have h2 : d • u.val = 0 := by simpa [l4BodyPush_resCyl, l4BodyPush_capParam] using congrArg Prod.snd he
    have hd : d = 0 := (smul_eq_zero.mp h2).resolve_right (unitSphere.ne u)
    subst hd
    refine ⟨rfl, ?_⟩
    have h1 := congrArg Prod.fst he
    simp only [l4BodyPush_resCyl, l4BodyPush_capParam, l4BodyPush_convexAbs_zero] at h1
    exact (smul_right_injective ℂ hct.ne' h1).symm
  · rintro ⟨hd, rfl⟩
    rcases x with ⟨u, d⟩; dsimp only at hd; subst hd
    simp [l4BodyPush_resCyl, l4BodyPush_capParam, l4BodyPush_convexAbs_zero]

lemma l4BodyPush_norm_resCyl_le {t : ℝ} (ht : 0 < t) (x : openCylinder) :
    ‖l4BodyPush_resCyl t x‖ ≤ |x.2| + t := by
  simp only [l4BodyPush_resCyl, Prod.norm_def, norm_smul, Real.norm_eq_abs, unitSphere.unit, mul_one]
  rw [abs_of_pos (l4BodyPush_convexAbs_pos ht _)]
  have hup := l4BodyPush_convexAbs_upperBound ht x.2
  have hc0 := l4BodyPush_c0_bounds.2
  exact max_le (by nlinarith) (by linarith)

lemma l4BodyPush_norm_capParam_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖l4BodyPush_capParam t z‖ ≤ t := by
  have hct_pos : 0 < l4BodyPush_c0 * t := mul_pos l4BodyPush_c0_bounds.1 ht
  have hct_le : l4BodyPush_c0 * t ≤ t := by nlinarith [l4BodyPush_c0_bounds.2]
  simp only [l4BodyPush_capParam, Prod.norm_def, norm_smul, Real.norm_eq_abs, norm_zero]
  rw [abs_of_pos hct_pos]
  exact max_le (by nlinarith [mem_closedUnitDisk_iff.mp hz]) ht.le

end ConvexResolution

#print axioms l4BodyPush_exists_starAngleLift
#print axioms l4BodyPush_starShapedDisk_slope
#print axioms l4BodyPush_starShapedDisk_with_collar
#print axioms l4BodyPush_teardropInt_starShaped
#print axioms l4BodyPush_thickRes_thickening
#print axioms l4BodyPush_resCyl_embeddingOn
#print axioms l4BodyPush_capParam_embeddingOn
#print axioms l4BodyPush_resCyl_eq_capParam_iff

end Poincare4DModern.Core
