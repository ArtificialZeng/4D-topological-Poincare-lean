import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Structural Obstruction in `P1APreparedStage3Output` (Task W2-A4)

Proves unconditionally that every `Q : P1APreparedStage3Output η_fill P` forces all distinct
disc cores `(Q.S.F' i).core` and `(Q.S.F' j).core` (`i ≠ j`) to be disjoint.

## Geometric Root Cause
`P1APreparedStage3Output` simultaneously demands:
1. a regular `C^∞` extension `Q.collarExt` of `(Q.S.outerCollar k).collarMap`;
2. `Q.C.collarTubes`, `Q.C.center`, `Q.C.ray` making `stage3WhitneyObstacle P Q.S.F'` contain
   the smooth circle `{‖u‖ = 3/4, v = 0}` and be star-shaped in the 3-disc fibers `{θ} × Q3Open`;
3. `Q.C.charts : Q.S.OuterCollarMatchesTwistedModel`, placing non-moving sheet points inside
   `thickModelSheetB = {y | |y 2 - 1| < 1/4}` on `twistedWhitneyCollarDomain`;
4. `(Q.S.b_W k).disjoint_obstacle`, keeping the inner seam `{‖u‖ = 1/2}` off `stage3WhitneyObstacle`.

At any transverse double point inside `outerCollarTwistedChart k`, (1) + (2) force the point to
have normal coordinate `w = 0` (otherwise `(0, w)` is tangent to both intersecting sheets,
contradicting transversality). At `w = 0`, transversality forces one sheet to contain the smooth
circle `{‖u‖ = 3/4, v = 0}` on both sides while the crossing sheet meets the circle only at an
isolated point and coincides in `{q3Gauge < 1}` with a flat 2-plane slice `{θ_*} × (Π ∩ Q3Open 1)`.
Then either the circle sheet is stationary (so `(0, 1)` gives `y 2 = 15/8 ∉ (3/4, 5/4)`), or the
crossing sheet is stationary and `Π` hits either the forbidden inner seam `{w 0 = -1}` or a point
`w = (y₀, 1/2, 0)` mapping under `twistedWhitneyModel` to `y 2 < -1/8 ∉ (3/4, 5/4)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff RealInnerProductSpace

section A4PreparedObstruction

private def a4ZeroQ3 : Outer.Q3Open (1 + 1 / 64) :=
  ⟨0, by change Outer.q3Gauge (0 : Euc 3) < 1 + 1 / 64; rw [Outer.q3Gauge_zero]; norm_num⟩

/-! ## Section 1: Pure `ℝ⁴` Polar Tube Parametrization & Twisted-Model Evaluations -/

/-- Rotate a unit vector `θ ∈ S¹` counterclockwise by angle `s`. -/
private def a4Rot (θ : BoundaryS1) (s : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos s * θ.1 0 - Real.sin s * θ.1 1,
    Real.sin s * θ.1 0 + Real.cos s * θ.1 1]

private lemma a4Rot_norm_sq (θ : BoundaryS1) (s : ℝ) : ‖a4Rot θ s‖ ^ 2 = 1 := by
  have hθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [a4Rot, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc := Real.sin_sq_add_cos_sq s
  nlinarith

private lemma a4Rot_norm (θ : BoundaryS1) (s : ℝ) : ‖a4Rot θ s‖ = 1 := by
  have h := a4Rot_norm_sq θ s
  nlinarith [norm_nonneg (a4Rot θ s)]

private def a4RotS1 (θ : BoundaryS1) (s : ℝ) : BoundaryS1 :=
  ⟨a4Rot θ s, mem_sphere_zero_iff_norm.mpr (a4Rot_norm θ s)⟩

private lemma a4RotS1_zero (θ : BoundaryS1) : a4RotS1 θ 0 = θ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [a4RotS1, a4Rot]

private lemma a4RotS1_continuous (θ : BoundaryS1) : Continuous (a4RotS1 θ) := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous (fun s : ℝ => fun i : Fin 2 =>
      ![Real.cos s * θ.1 0 - Real.sin s * θ.1 1,
        Real.sin s * θ.1 0 + Real.cos s * θ.1 1] i) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
    · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private lemma a4RotS1_injOn (θ : BoundaryS1) :
    Set.InjOn (a4RotS1 θ) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro s₁ hs₁ s₂ hs₂ hEq
  have h0 := congrArg (fun p : BoundaryS1 => p.1 0) hEq
  have h1 := congrArg (fun p : BoundaryS1 => p.1 1) hEq
  simp only [a4RotS1, a4Rot, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have h := norm_eq_one_of_boundaryS1 θ
    have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hsin_sub : Real.sin s₁ - Real.sin s₂ = 0 := by
    calc Real.sin s₁ - Real.sin s₂
        = (Real.sin s₁ - Real.sin s₂) * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by rw [hθ, mul_one]
      _ = ((Real.sin s₁ * θ.1 0 + Real.cos s₁ * θ.1 1) -
            (Real.sin s₂ * θ.1 0 + Real.cos s₂ * θ.1 1)) * θ.1 0 -
          ((Real.cos s₁ * θ.1 0 - Real.sin s₁ * θ.1 1) -
            (Real.cos s₂ * θ.1 0 - Real.sin s₂ * θ.1 1)) * θ.1 1 := by ring
      _ = 0 := by rw [h0, h1]; ring
  have hsin : Real.sin s₁ = Real.sin s₂ := sub_eq_zero.mp hsin_sub
  exact Real.strictMonoOn_sin.injOn
    (Set.Ioo_subset_Icc_self hs₁) (Set.Ioo_subset_Icc_self hs₂) hsin

private lemma a4RotS1_image_nhds (θ : BoundaryS1) {δ : ℝ} (hδ : 0 < δ) :
    a4RotS1 θ '' Metric.ball (0 : ℝ) δ ∈ 𝓝 θ := by
  let δ' : ℝ := min δ (Real.pi / 2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hsin_pos : 0 < Real.sin δ' := Real.sin_pos_of_pos_of_lt_pi hδ'
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  -- Any `θ' : BoundaryS1` with `c = ⟪θ', θ⟫ > cos δ'` (equivalently `‖θ' - θ‖` small) lies in `a4RotS1 θ '' (-δ', δ')`.
  let U : Set BoundaryS1 :=
    {θ' : BoundaryS1 | Real.cos δ' < θ'.1 0 * θ.1 0 + θ'.1 1 * θ.1 1}
  have hU_open : IsOpen U := by
    refine isOpen_lt continuous_const ?_
    have hc (k : Fin 2) : Continuous (fun θ' : BoundaryS1 => θ'.1 k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
    exact ((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)
  have hθ_U : θ ∈ U := by
    change Real.cos δ' < θ.1 0 * θ.1 0 + θ.1 1 * θ.1 1
    have hθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hcos_lt : Real.cos δ' < 1 := by
      have h1 := Real.sin_sq_add_cos_sq δ'
      have h2 : 0 < Real.sin δ' ^ 2 := sq_pos_of_pos hsin_pos
      nlinarith
    nlinarith
  refine Filter.mem_of_superset (hU_open.mem_nhds hθ_U) ?_
  intro θ' hθ'
  let c : ℝ := θ'.1 0 * θ.1 0 + θ'.1 1 * θ.1 1
  let s_val : ℝ := θ'.1 1 * θ.1 0 - θ'.1 0 * θ.1 1
  have hθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hθ'_sq : θ'.1 0 ^ 2 + θ'.1 1 ^ 2 = 1 := by
    have hsq : ‖θ'.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ', one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hcs_sq : c ^ 2 + s_val ^ 2 = 1 := by dsimp [c, s_val]; nlinarith
  have hc_pos : 0 < c := by
    have hcos_nn : 0 ≤ Real.cos δ' :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], min_le_right _ _⟩
    linarith [show Real.cos δ' < c from hθ']
  let s : ℝ := Real.arcsin s_val
  have hs_sin : Real.sin s = s_val := Real.sin_arcsin (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg c])
  have hs_cos : Real.cos s = c := by
    have h1 := Real.cos_arcsin s_val
    have h2 : 1 - s_val ^ 2 = c ^ 2 := by linarith
    rw [h1, h2, Real.sqrt_sq hc_pos.le]
  have hs_abs_lt : |s| < δ' := by
    have hs_sin_lt : |s_val| < Real.sin δ' := by
      have hcos_nn : 0 ≤ Real.cos δ' :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], min_le_right _ _⟩
      have hsq : s_val ^ 2 < Real.sin δ' ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq δ'
        have hlt : Real.cos δ' < c := hθ'
        nlinarith
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg s_val]
    have hlt1 : s < δ' := by
      rw [show δ' = Real.arcsin (Real.sin δ') from
        (Real.arcsin_sin (by linarith [Real.pi_pos]) (min_le_right _ _)).symm]
      exact Real.arcsin_lt_arcsin (by nlinarith [sq_nonneg c]) (abs_lt.mp hs_sin_lt).2
        (Real.sin_le_one _)
    have hlt2 : -δ' < s := by
      rw [show -δ' = Real.arcsin (-Real.sin δ') from by
        rw [← Real.sin_neg]
        exact (Real.arcsin_sin (by linarith [min_le_right δ (Real.pi / 2)]) (by linarith [Real.pi_pos, hδ'])).symm]
      exact Real.arcsin_lt_arcsin (by linarith [Real.sin_le_one δ']) (abs_lt.mp hs_sin_lt).1
        (by nlinarith [sq_nonneg c])
    exact abs_lt.mpr ⟨hlt2, hlt1⟩
  refine ⟨s, by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact lt_of_lt_of_le hs_abs_lt (min_le_left _ _), ?_⟩
  apply Subtype.ext
  ext k
  fin_cases k
  · change Real.cos s * θ.1 0 - Real.sin s * θ.1 1 = θ'.1 0
    rw [hs_cos, hs_sin]; dsimp [c, s_val]
    calc (θ'.1 0 * θ.1 0 + θ'.1 1 * θ.1 1) * θ.1 0 - (θ'.1 1 * θ.1 0 - θ'.1 0 * θ.1 1) * θ.1 1
        = θ'.1 0 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by ring
      _ = θ'.1 0 := by rw [hθ, mul_one]
  · change Real.sin s * θ.1 0 + Real.cos s * θ.1 1 = θ'.1 1
    rw [hs_cos, hs_sin]; dsimp [c, s_val]
    calc (θ'.1 1 * θ.1 0 - θ'.1 0 * θ.1 1) * θ.1 0 + (θ'.1 0 * θ.1 0 + θ'.1 1 * θ.1 1) * θ.1 1
        = θ'.1 1 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by ring
      _ = θ'.1 1 := by rw [hθ, mul_one]

private lemma a4_preconnectedSpace_boundaryS1 : PreconnectedSpace BoundaryS1 := by
  let f : ℝ → BoundaryS1 := fun t =>
    ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one])⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hf_surj : Function.Surjective f := fun θ => by
    let z : ℂ := ⟨θ.1 0, θ.1 1⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
        have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hn : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change θ.1 0 * θ.1 0 + θ.1 1 * θ.1 1 = 1
        nlinarith
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    refine ⟨Complex.arg z, Subtype.ext (by
      ext k; fin_cases k
      · change Real.cos (Complex.arg z) = θ.1 0
        rw [Complex.cos_arg hz_ne, hz_norm, div_one]
      · change Real.sin (Complex.arg z) = θ.1 1
        rw [Complex.sin_arg, hz_norm, div_one])⟩
  refine ⟨?_⟩
  rw [← Set.range_eq_univ.mpr hf_surj, ← Set.image_univ]
  exact isPreconnected_univ.image f hf_cont.continuousOn

/-- Local `C^∞` parametrization `(s, w₀, w₁, w₂) ↦ ((3/4 + w₀/4) • rot(θ, s), (w₁, w₂))`
matching `ClosedHalfTube` on `(-π/2, π/2) × Q3Open 1`. -/
private def a4TubeParam (θ : BoundaryS1) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((3 / 4 + z 1 / 4) • a4Rot θ (z 0), WithLp.toLp 2 ![z 2, z 3])

private lemma contDiff_a4TubeParam (θ : BoundaryS1) : ContDiff ℝ ∞ (a4TubeParam θ) := by
  have hc (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hr : ContDiff ℝ ∞ (fun z : Euc4 => (3 / 4 : ℝ) + z 1 / 4) :=
    contDiff_const.add ((hc 1).div_const 4)
  have hcos : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (z 0)) := Real.contDiff_cos.comp (hc 0)
  have hsin : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (z 0)) := Real.contDiff_sin.comp (hc 0)
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      ![(3 / 4 + z 1 / 4) * (Real.cos (z 0) * θ.1 0 - Real.sin (z 0) * θ.1 1),
        (3 / 4 + z 1 / 4) * (Real.sin (z 0) * θ.1 0 + Real.cos (z 0) * θ.1 1),
        z 2, z 3] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact hr.mul ((hcos.mul contDiff_const).sub (hsin.mul contDiff_const))
    · exact hr.mul ((hsin.mul contDiff_const).add (hcos.mul contDiff_const))
    · exact hc 2
    · exact hc 3
  have heq : a4TubeParam θ = fun z => WithLp.toLp 2
      ![(3 / 4 + z 1 / 4) * (Real.cos (z 0) * θ.1 0 - Real.sin (z 0) * θ.1 1),
        (3 / 4 + z 1 / 4) * (Real.sin (z 0) * θ.1 0 + Real.cos (z 0) * θ.1 1),
        z 2, z 3] := by
    funext z; ext i; fin_cases i <;> simp [a4TubeParam, euc2ProdToEuc4, a4Rot]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma fderiv_a4TubeParam_bijective (θ : BoundaryS1) {z : Euc4} (hz : |z 1| < 1) :
    Function.Bijective (fderiv ℝ (a4TubeParam θ) z) := by
  let r : ℝ := 3 / 4 + z 1 / 4
  have hr_pos : 0 < r := by
    have := (abs_lt.mp hz).1
    dsimp [r]; linarith
  let u0 : ℝ := Real.cos (z 0) * θ.1 0 - Real.sin (z 0) * θ.1 1
  let u1 : ℝ := Real.sin (z 0) * θ.1 0 + Real.cos (z 0) * θ.1 1
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    have h := a4Rot_norm_sq θ (z 0)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [a4Rot, Real.norm_eq_abs, sq_abs, u0, u1] using h
  let p (k : Fin 4) : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  let L : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![(-r * u1) • p 0 + ((1 / 4 : ℝ) * u0) • p 1,
          (r * u0) • p 0 + ((1 / 4 : ℝ) * u1) • p 1,
          p 2, p 3])
  have hfd : HasFDerivAt (a4TubeParam θ) L z := by
    have heq : a4TubeParam θ = fun w => WithLp.toLp 2 (fun i : Fin 4 =>
        ![(3 / 4 + w 1 / 4) * (Real.cos (w 0) * θ.1 0 - Real.sin (w 0) * θ.1 1),
          (3 / 4 + w 1 / 4) * (Real.sin (w 0) * θ.1 0 + Real.cos (w 0) * θ.1 1),
          w 2, w 3] i) := by
      funext w; ext i; fin_cases i <;> simp [a4TubeParam, euc2ProdToEuc4, a4Rot]
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hasFDerivAt_pi.mpr fun i => ?_)
    have hp0 : HasFDerivAt (fun w : Euc4 => w 0) (p 0) z := (p 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun w : Euc4 => w 1) (p 1) z := (p 1).hasFDerivAt
    have hr_fd : HasFDerivAt (fun w : Euc4 => (3 / 4 : ℝ) + w 1 / 4) ((1 / 4 : ℝ) • p 1) z := by
      have hdiv : (fun w : Euc4 => (3 / 4 : ℝ) + w 1 / 4) =
          (fun _ : Euc4 => (3 / 4 : ℝ)) + (fun w : Euc4 => (1 / 4 : ℝ) * w 1) := by
        funext w; change (3 / 4 : ℝ) + w 1 / 4 = (3 / 4 : ℝ) + (1 / 4 : ℝ) * w 1; ring
      rw [hdiv]
      have h1 := (hasFDerivAt_const (3 / 4 : ℝ) z).add (hp1.const_mul (1 / 4 : ℝ))
      rwa [zero_add] at h1
    have hcos_fd : HasFDerivAt (fun w : Euc4 => Real.cos (w 0)) ((-Real.sin (z 0)) • p 0) z := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z hp0
    have hsin_fd : HasFDerivAt (fun w : Euc4 => Real.sin (w 0)) ((Real.cos (z 0)) • p 0) z := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt z hp0
    fin_cases i
    · have hA_fd := (hcos_fd.mul_const (θ.1 0)).sub (hsin_fd.mul_const (θ.1 1))
      have hM := hr_fd.mul hA_fd
      have hLeq : ((-r * u1) • p 0 + ((1 / 4 : ℝ) * u0) • p 1) =
          (3 / 4 + z 1 / 4) • (θ.1 0 • (-Real.sin (z 0)) • p 0 - θ.1 1 • Real.cos (z 0) • p 0) +
          (Real.cos (z 0) * θ.1 0 - Real.sin (z 0) * θ.1 1) • (1 / 4 : ℝ) • p 1 := by
        apply ContinuousLinearMap.ext; intro v
        change (-r * u1) * v 0 + ((1 / 4 : ℝ) * u0) * v 1 =
          (3 / 4 + z 1 / 4) * (θ.1 0 * (-Real.sin (z 0) * v 0) - θ.1 1 * (Real.cos (z 0) * v 0)) +
          (Real.cos (z 0) * θ.1 0 - Real.sin (z 0) * θ.1 1) * ((1 / 4 : ℝ) * v 1)
        dsimp [r, u0, u1]; ring
      change HasFDerivAt (fun w : Euc4 =>
          (3 / 4 + w 1 / 4) * (Real.cos (w 0) * θ.1 0 - Real.sin (w 0) * θ.1 1))
        ((-r * u1) • p 0 + ((1 / 4 : ℝ) * u0) • p 1) z
      rw [hLeq]; exact hM
    · have hB_fd := (hsin_fd.mul_const (θ.1 0)).add (hcos_fd.mul_const (θ.1 1))
      have hM := hr_fd.mul hB_fd
      have hLeq : ((r * u0) • p 0 + ((1 / 4 : ℝ) * u1) • p 1) =
          (3 / 4 + z 1 / 4) • (θ.1 0 • Real.cos (z 0) • p 0 + θ.1 1 • (-Real.sin (z 0)) • p 0) +
          (Real.sin (z 0) * θ.1 0 + Real.cos (z 0) * θ.1 1) • (1 / 4 : ℝ) • p 1 := by
        apply ContinuousLinearMap.ext; intro v
        change (r * u0) * v 0 + ((1 / 4 : ℝ) * u1) * v 1 =
          (3 / 4 + z 1 / 4) * (θ.1 0 * (Real.cos (z 0) * v 0) + θ.1 1 * (-Real.sin (z 0) * v 0)) +
          (Real.sin (z 0) * θ.1 0 + Real.cos (z 0) * θ.1 1) * ((1 / 4 : ℝ) * v 1)
        dsimp [r, u0, u1]; ring
      change HasFDerivAt (fun w : Euc4 =>
          (3 / 4 + w 1 / 4) * (Real.sin (w 0) * θ.1 0 + Real.cos (w 0) * θ.1 1))
        ((r * u0) • p 0 + ((1 / 4 : ℝ) * u1) • p 1) z
      rw [hLeq]; exact hM
    · exact (p 2).hasFDerivAt
    · exact (p 3).hasFDerivAt
  rw [hfd.fderiv]
  have hinj : Function.Injective L := by
    intro v₁ v₂ hEq
    have h0 : (-r * u1) * v₁ 0 + ((1 / 4 : ℝ) * u0) * v₁ 1 =
        (-r * u1) * v₂ 0 + ((1 / 4 : ℝ) * u0) * v₂ 1 := congrArg (fun w : Euc4 => w 0) hEq
    have h1 : (r * u0) * v₁ 0 + ((1 / 4 : ℝ) * u1) * v₁ 1 =
        (r * u0) * v₂ 0 + ((1 / 4 : ℝ) * u1) * v₂ 1 := congrArg (fun w : Euc4 => w 1) hEq
    have h2 : v₁ 2 = v₂ 2 := by
      have h := congrArg (fun w : Euc4 => w 2) hEq
      exact h
    have h3 : v₁ 3 = v₂ 3 := by
      have h := congrArg (fun w : Euc4 => w 3) hEq
      exact h
    have h_v0 : r * (v₁ 0 - v₂ 0) = 0 := by
      calc r * (v₁ 0 - v₂ 0)
          = r * (v₁ 0 - v₂ 0) * (u0 ^ 2 + u1 ^ 2) := by rw [hu_sq, mul_one]
        _ = u0 * (((r * u0) * v₁ 0 + ((1 / 4 : ℝ) * u1) * v₁ 1) -
              ((r * u0) * v₂ 0 + ((1 / 4 : ℝ) * u1) * v₂ 1)) -
            u1 * (((-r * u1) * v₁ 0 + ((1 / 4 : ℝ) * u0) * v₁ 1) -
              ((-r * u1) * v₂ 0 + ((1 / 4 : ℝ) * u0) * v₂ 1)) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have h_v1 : (1 / 4 : ℝ) * (v₁ 1 - v₂ 1) = 0 := by
      calc (1 / 4 : ℝ) * (v₁ 1 - v₂ 1)
          = (1 / 4 : ℝ) * (v₁ 1 - v₂ 1) * (u0 ^ 2 + u1 ^ 2) := by rw [hu_sq, mul_one]
        _ = u0 * (((-r * u1) * v₁ 0 + ((1 / 4 : ℝ) * u0) * v₁ 1) -
              ((-r * u1) * v₂ 0 + ((1 / 4 : ℝ) * u0) * v₂ 1)) +
            u1 * (((r * u0) * v₁ 0 + ((1 / 4 : ℝ) * u1) * v₁ 1) -
              ((r * u0) * v₂ 0 + ((1 / 4 : ℝ) * u1) * v₂ 1)) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hv0 : v₁ 0 = v₂ 0 := by
      rcases mul_eq_zero.mp h_v0 with h | h
      · exact absurd h hr_pos.ne'
      · linarith
    have hv1 : v₁ 1 = v₂ 1 := by linarith
    ext i
    fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Extract the `Euc 3` normal vector `(z 1, z 2, z 3)` from `z = (s, w₀, w₁, w₂) ∈ Euc4`. -/
private def a4WOfZ (z : Euc4) : Euc 3 := WithLp.toLp 2 ![z 1, z 2, z 3]

/-- Assemble `(s, w) ∈ ℝ × Euc 3` into `Euc4`. -/
private def a4ZOfSW (s : ℝ) (w : Euc 3) : Euc4 := mkEuc4 s (w 0) (w 1) (w 2)

private lemma a4WOfZ_a4ZOfSW (s : ℝ) (w : Euc 3) : a4WOfZ (a4ZOfSW s w) = w := by
  ext i; fin_cases i <;> rfl

private lemma a4ZOfSW_a4WOfZ (z : Euc4) : a4ZOfSW (z 0) (a4WOfZ z) = z := by
  ext i; fin_cases i <;> rfl

/-- Open coordinate box `(-π/2, π/2) × Q3Open 1` in `Euc4`. -/
private def a4TubeBox : Set Euc4 :=
  {z : Euc4 | |z 0| < Real.pi / 2 ∧ Outer.q3Gauge (a4WOfZ z) < 1}

private lemma isOpen_a4TubeBox : IsOpen a4TubeBox := by
  have h0 : Continuous (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hw : Continuous a4WOfZ := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous
  exact (isOpen_lt h0.abs continuous_const).inter
    (isOpen_lt (Outer.continuous_q3Gauge.comp hw) continuous_const)

private lemma q3Gauge_lt_one_bounds {w : Euc 3} (hw : Outer.q3Gauge w < 1) :
    |w 0| < 1 ∧ ‖(WithLp.toLp 2 ![w 1, w 2] : Euc 2)‖ < 1 := by
  have h1 : |w 0| < 1 := lt_of_le_of_lt (le_max_left _ _) hw
  have h2 : Real.sqrt (w 1 ^ 2 + w 2 ^ 2) < 1 := lt_of_le_of_lt (le_max_right _ _) hw
  have hnorm : ‖(WithLp.toLp 2 ![w 1, w 2] : Euc 2)‖ = Real.sqrt (w 1 ^ 2 + w 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  exact ⟨h1, hnorm ▸ h2⟩

private lemma q3Gauge_le_one_bounds {w : Euc 3} (hw : Outer.q3Gauge w ≤ 1) :
    |w 0| ≤ 1 ∧ ‖(WithLp.toLp 2 ![w 1, w 2] : Euc 2)‖ ≤ 1 := by
  have h1 : |w 0| ≤ 1 := (le_max_left _ _).trans hw
  have h2 : Real.sqrt (w 1 ^ 2 + w 2 ^ 2) ≤ 1 := (le_max_right _ _).trans hw
  have hnorm : ‖(WithLp.toLp 2 ![w 1, w 2] : Euc 2)‖ = Real.sqrt (w 1 ^ 2 + w 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  exact ⟨h1, hnorm ▸ h2⟩

private lemma q3Gauge_smul_nonneg {t : ℝ} (ht : 0 ≤ t) (w : Euc 3) :
    Outer.q3Gauge (t • w) = t * Outer.q3Gauge w := by
  unfold Outer.q3Gauge
  have h0 : |(t • w) 0| = t * |w 0| := by
    change |t * w 0| = t * |w 0|
    rw [abs_mul, abs_of_nonneg ht]
  have h12 : Real.sqrt ((t • w) 1 ^ 2 + (t • w) 2 ^ 2) = t * Real.sqrt (w 1 ^ 2 + w 2 ^ 2) := by
    change Real.sqrt ((t * w 1) ^ 2 + (t * w 2) ^ 2) = _
    have hfac : (t * w 1) ^ 2 + (t * w 2) ^ 2 = t ^ 2 * (w 1 ^ 2 + w 2 ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rw [h0, h12, mul_max_of_nonneg _ _ ht]

private lemma a4_convex_Q3Open (R : ℝ) : Convex ℝ (Outer.Q3Open R) := by
  intro x hx y hy a b ha hb hab
  change Outer.q3Gauge x < R at hx
  change Outer.q3Gauge y < R at hy
  change Outer.q3Gauge (a • x + b • y) < R
  unfold Outer.q3Gauge at hx hy ⊢
  have hx0 : |x 0| < R := lt_of_le_of_lt (le_max_left _ _) hx
  have hy0 : |y 0| < R := lt_of_le_of_lt (le_max_left _ _) hy
  have hx12 : ‖(WithLp.toLp 2 ![x 1, x 2] : Euc 2)‖ < R := by
    have h := lt_of_le_of_lt (le_max_right _ _) hx
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hy12 : ‖(WithLp.toLp 2 ![y 1, y 2] : Euc 2)‖ < R := by
    have h := lt_of_le_of_lt (le_max_right _ _) hy
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hcomb : ∀ u v : ℝ, u < R → v < R → a * u + b * v < R := fun u v hu hv => by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * u < a * R := mul_lt_mul_of_pos_left hu ha_pos
      have h2 : b * v ≤ b * R := mul_le_mul_of_nonneg_left hv.le hb
      have h3 : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
      linarith
  refine max_lt ?_ ?_
  · calc |(a • x + b • y) 0|
        = |a * x 0 + b * y 0| := rfl
      _ ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < R := hcomb _ _ hx0 hy0
  · let vx : Euc 2 := WithLp.toLp 2 ![x 1, x 2]
    let vy : Euc 2 := WithLp.toLp 2 ![y 1, y 2]
    have hnorm : Real.sqrt ((a • x + b • y) 1 ^ 2 + (a • x + b • y) 2 ^ 2) =
        ‖a • vx + b • vy‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [vx, vy, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    calc ‖a • vx + b • vy‖
        ≤ ‖a • vx‖ + ‖b • vy‖ := norm_add_le _ _
      _ = a * ‖vx‖ + b * ‖vy‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < R := hcomb _ _ hx12 hy12

private lemma a4_collarAnnulus_of_q3Gauge_le_one (θ : BoundaryS1) {w : Euc 3}
    (hw : Outer.q3Gauge w ≤ 1) :
    ∃ p : outerCollarAnnulus,
      p.1.1.1 = (3 / 4 + w 0 / 4) • θ.1 ∧
      p.1.2.1 = WithLp.toLp 2 ![w 1, w 2] := by
  have ⟨h0, h12⟩ := q3Gauge_le_one_bounds hw
  have h0' := abs_le.mp h0
  have hrlo : (1 / 2 : ℝ) ≤ 3 / 4 + w 0 / 4 := by linarith
  have hrhi : 3 / 4 + w 0 / 4 ≤ 1 := by linarith
  have hnorm : ‖(3 / 4 + w 0 / 4) • θ.1‖ = 3 / 4 + w 0 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  refine ⟨⟨(⟨(3 / 4 + w 0 / 4) • θ.1, mem_closedBall_zero_iff.mpr (hnorm.trans_le hrhi)⟩,
      ⟨WithLp.toLp 2 ![w 1, w 2], mem_closedBall_zero_iff.mpr h12⟩), ?_⟩, rfl, rfl⟩
  change (1 / 4 : ℝ) ≤ ‖(3 / 4 + w 0 / 4) • θ.1‖
  rw [hnorm]; linarith

private lemma a4_collarTube_agrees_collarMap
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    {C : OuterWhitneyCollar4D b b_full} (T : C.ClosedHalfTube)
    (θ : BoundaryS1) {w : Euc 3} (hw : Outer.q3Gauge w ≤ 1)
    (p : outerCollarAnnulus)
    (hp1 : p.1.1.1 = (3 / 4 + w 0 / 4) • θ.1)
    (hp2 : p.1.2.1 = WithLp.toLp 2 ![w 1, w 2]) :
    T.map (θ, ⟨w, lt_of_le_of_lt hw (by norm_num)⟩) = C.collarMap p := by
  have h := T.agrees (θ, ⟨w, lt_of_le_of_lt hw (by norm_num)⟩) hw
  refine h.trans (congrArg C.collarMap (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))))
  · exact hp1.symm
  · exact hp2.symm

private lemma a4_collarExt_eq_collarTube
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ)
    (θ : BoundaryS1) {z : Euc4} (hz : Outer.q3Gauge (a4WOfZ z) ≤ 1) :
    a4TubeParam θ z ∈ Q.collarDomain k ∧
      Q.collarExt k (a4TubeParam θ z) =
        (Q.C.collarTubes k).map (a4RotS1 θ (z 0),
          ⟨a4WOfZ z, lt_of_le_of_lt hz (by norm_num)⟩) := by
  obtain ⟨p, hp1, hp2⟩ := a4_collarAnnulus_of_q3Gauge_le_one (a4RotS1 θ (z 0)) hz
  have htp : a4TubeParam θ z = handleToEuc4 p.1 := by
    unfold a4TubeParam handleToEuc4
    congr 1
    exact Prod.ext hp1.symm hp2.symm
  rw [htp]
  refine ⟨Q.collarDomain_contains k p, ?_⟩
  rw [Q.collarExt_eq k p]
  exact (a4_collarTube_agrees_collarMap (Q.C.collarTubes k) (a4RotS1 θ (z 0)) hz p hp1 hp2).symm

/-- Any point in `Set.range (S.outerCollarTwistedChart k)` has `q3Gauge w < 1` in `ClosedHalfTube`. -/
private lemma a4_twistedRange_to_collarTube
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (k : S.κ) (T : (S.outerCollar k).ClosedHalfTube)
    {p : M} (hp : p ∈ Set.range (S.outerCollarTwistedChart k)) :
    ∃ (θ : BoundaryS1) (w : Euc 3) (hw : Outer.q3Gauge w < 1),
      T.map (θ, ⟨w, lt_of_lt_of_le hw (by norm_num)⟩) = p := by
  obtain ⟨x, rfl⟩ := hp
  let y := twistedWhitneyModel.symm x.1
  let u := (Outer.euc4HomeoEuc2ProdEuc2 y).1
  let v := (Outer.euc4HomeoEuc2ProdEuc2 y).2
  have hu_gt1 : 1 < ‖u‖ := x.2.2
  let u_h : Euc 2 := (1 + ‖u‖)⁻¹ • u
  let v_h : Euc 2 := (1 + ‖v‖)⁻¹ • v
  have hpos_u : 0 < 1 + ‖u‖ := by positivity
  have hpos_v : 0 < 1 + ‖v‖ := by positivity
  have hu_h_norm : ‖u_h‖ = ‖u‖ / (1 + ‖u‖) := by
    dsimp [u_h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_u), div_eq_inv_mul]
  have hv_h_norm : ‖v_h‖ = ‖v‖ / (1 + ‖v‖) := by
    dsimp [v_h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_v), div_eq_inv_mul]
  have hu_h_gt : (1 / 2 : ℝ) < ‖u_h‖ := by
    rw [hu_h_norm, lt_div_iff₀ hpos_u]; linarith
  have hu_h_lt : ‖u_h‖ < 1 := by
    rw [hu_h_norm, div_lt_one hpos_u]; linarith
  have hv_h_lt : ‖v_h‖ < 1 := by
    rw [hv_h_norm, div_lt_one hpos_v]; linarith
  have hu_h_pos : 0 < ‖u_h‖ := by linarith
  let θ : BoundaryS1 := ⟨‖u_h‖⁻¹ • u_h, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_h_pos), inv_mul_cancel₀ hu_h_pos.ne'])⟩
  let w : Euc 3 := WithLp.toLp 2 ![4 * (‖u_h‖ - 3 / 4), v_h 0, v_h 1]
  have hw_lt : Outer.q3Gauge w < 1 := by
    unfold Outer.q3Gauge
    have h0 : |w 0| < 1 := by
      change |4 * (‖u_h‖ - 3 / 4)| < 1
      rw [abs_lt]; constructor <;> linarith
    have h12 : Real.sqrt (w 1 ^ 2 + w 2 ^ 2) = ‖v_h‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [w, Real.norm_eq_abs, sq_abs]
    rw [h12]
    exact max_lt h0 hv_h_lt
  refine ⟨θ, w, hw_lt, ?_⟩
  let q_ann : outerCollarAnnulus :=
    ⟨Outer.euc4ToHandleInterior y, by
      change (1 / 4 : ℝ) ≤ ‖u_h‖; linarith⟩
  have hq1 : q_ann.1.1.1 = (3 / 4 + w 0 / 4) • θ.1 := by
    change u_h = (3 / 4 + 4 * (‖u_h‖ - 3 / 4) / 4) • (‖u_h‖⁻¹ • u_h)
    have hr : (3 / 4 : ℝ) + 4 * (‖u_h‖ - 3 / 4) / 4 = ‖u_h‖ := by ring
    rw [hr, smul_smul, mul_inv_cancel₀ hu_h_pos.ne', one_smul]
  have hq2 : q_ann.1.2.1 = WithLp.toLp 2 ![w 1, w 2] := by
    ext i; fin_cases i <;> rfl
  exact (a4_collarTube_agrees_collarMap T θ hw_lt.le q_ann hq1 hq2).trans
    (congrArg (S.outerCollar k).collarMap (Subtype.ext rfl))

private lemma a4_outerCollarTwistedChart_injective
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (k : S.κ) :
    Function.Injective (S.outerCollarTwistedChart k) := by
  intro x₁ x₂ hEq
  have h1 := (S.outerCollar k).isEmbedding.injective hEq
  have h2 : Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x₁.1) =
      Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x₂.1) := Subtype.mk.inj h1
  have h3 := Outer.isEmbedding_euc4ToHandleInterior.injective h2
  exact Subtype.ext (twistedWhitneyModel.symm.injective h3)

/-- Lemma A: The top center-circle point `θ_top = (0, 1)`, `w = 0` maps under
`outerCollarTwistedChart k` to `y_top = (0, 0, 15/8, 0) ∉ thickModelSheetB`. -/
private def a4ThetaTop : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 1], mem_sphere_zero_iff_norm.mpr (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp)⟩

private lemma a4_top_center_not_stationary
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (hcharts : S.OuterCollarMatchesTwistedModel)
    (k : S.κ) (T : (S.outerCollar k).ClosedHalfTube)
    {i : ι} (hi : S.movingDisc k ≠ i)
    (hmem : T.map (a4ThetaTop, a4ZeroQ3) ∈ Set.range (S.F' i).core) :
    False := by
  obtain ⟨x, hx⟩ := hmem
  let y_top : Euc4 := mkEuc4 0 0 (15 / 8) 0
  have hsymm : twistedWhitneyModel.symm y_top = mkEuc4 0 3 0 0 := by
    apply euc4_ext
    · change 8 * (0 : ℝ) = 0; norm_num
    · change 8 * ((15 / 8 : ℝ) - (3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|(0 : ℝ)| - 1 / 8))))) = 3
      norm_num
    · rfl
    · rfl
  have hy_norm_sq : ‖y_top‖ ^ 2 < 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [y_top]; norm_num
  have hy_ball : y_top ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg y_top]
  have hy_u : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_top)).1‖ := by
    rw [hsymm]
    have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).1‖ ^ 2 = 9 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(0 : ℝ)‖ ^ 2 + ‖(3 : ℝ)‖ ^ 2 = 9; norm_num
    nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).1]
  let y_dom : twistedWhitneyCollarDomain := ⟨y_top, hy_ball, hy_u⟩
  have htw_eq : S.outerCollarTwistedChart k y_dom = T.map (a4ThetaTop, a4ZeroQ3) := by
    have h0 : Outer.q3Gauge (0 : Euc 3) ≤ 1 := by rw [Outer.q3Gauge_zero]; norm_num
    symm
    refine a4_collarTube_agrees_collarMap T a4ThetaTop h0 _ ?_ ?_
    · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_top)).1‖)⁻¹ •
          (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_top)).1 =
        (3 / 4 + (0 : Euc 3) 0 / 4) • a4ThetaTop.1
      rw [hsymm]
      have hn3 : ‖(Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).1‖ = 3 := by
        have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).1‖ ^ 2 = 9 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change ‖(0 : ℝ)‖ ^ 2 + ‖(3 : ℝ)‖ ^ 2 = 9; norm_num
        nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).1]
      rw [hn3]
      ext j; fin_cases j
      · change (1 + 3 : ℝ)⁻¹ * 0 = (3 / 4 + 0 / 4) * 0; norm_num
      · change (1 + 3 : ℝ)⁻¹ * 3 = (3 / 4 + 0 / 4) * 1; norm_num
    · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_top)).2‖)⁻¹ •
          (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_top)).2 =
        WithLp.toLp 2 ![(0 : Euc 3) 1, (0 : Euc 3) 2]
      rw [hsymm]
      ext j; fin_cases j
      · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).2‖)⁻¹ * 0 = 0; ring
      · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (mkEuc4 0 3 0 0)).2‖)⁻¹ * 0 = 0; ring
  let p_h : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfr : (S.F' i).framing p_h = S.outerCollarTwistedChart k y_dom := hx.trans htw_eq.symm
  have hstat := hcharts.stationary_sheet k i p_h ⟨y_dom, hfr.symm⟩ (fun h => hi h.1)
  obtain ⟨z, hzB, hzEq⟩ := hstat
  have hzy : z = y_dom := a4_outerCollarTwistedChart_injective S k (hzEq.trans hfr)
  rw [hzy] at hzB
  change |(15 / 8 : ℝ) - 1| < 1 / 4 at hzB
  norm_num at hzB

/-- Lemma B: For any `θ ∈ S¹` and `|y₀| < 1/2`, the point `w = (y₀, 1/2, 0)` maps under
`outerCollarTwistedChart k` to a point with `y 2 < -1/8`, hence NOT in `thickModelSheetB`. -/
private lemma a4_normal_half_not_stationary
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (hcharts : S.OuterCollarMatchesTwistedModel)
    (k : S.κ) (T : (S.outerCollar k).ClosedHalfTube)
    (θ : BoundaryS1) {y₀ : ℝ} (hy₀ : |y₀| < 1 / 2)
    {i : ι} (hi : S.movingDisc k ≠ i)
    (hmem : T.map (θ, ⟨WithLp.toLp 2 ![y₀, 1 / 2, 0], by
        change Outer.q3Gauge (WithLp.toLp 2 ![y₀, 1 / 2, 0]) < 1 + 1 / 64
        unfold Outer.q3Gauge
        have h1 : |y₀| < 1 + 1 / 64 := by linarith [(abs_lt.mp hy₀).1, (abs_lt.mp hy₀).2]
        have h2 : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) < 1 + 1 / 64 := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        exact max_lt (by simpa using h1) (by simpa using h2)⟩) ∈
      Set.range (S.F' i).core) :
    False := by
  obtain ⟨x, hx⟩ := hmem
  let w : Euc 3 := WithLp.toLp 2 ![y₀, 1 / 2, 0]
  have hw_le : Outer.q3Gauge w ≤ 1 := by
    unfold Outer.q3Gauge
    have h1 : |y₀| ≤ 1 := by linarith [(abs_lt.mp hy₀).1, (abs_lt.mp hy₀).2]
    have h2 : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) ≤ 1 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    exact max_le (by simpa [w] using h1) (by simpa [w] using h2)
  let ρ : ℝ := 3 / 4 + y₀ / 4
  have hρ_lo : (5 / 8 : ℝ) < ρ := by dsimp [ρ]; linarith [(abs_lt.mp hy₀).1]
  have hρ_hi : ρ < 7 / 8 := by dsimp [ρ]; linarith [(abs_lt.mp hy₀).2]
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  let lam : ℝ := ρ / (1 - ρ)
  have hlam_gt1 : 1 < lam := by
    dsimp [lam]; rw [one_lt_div h1mρ_pos]; linarith
  have hlam_lt7 : lam < 7 := by
    dsimp [lam]; rw [div_lt_iff₀ h1mρ_pos]; linarith
  have hlam_pos : 0 < lam := by linarith
  let a0 : ℝ := lam * θ.1 0
  let a1 : ℝ := lam * θ.1 1
  have hθ0_le : |θ.1 0| ≤ 1 := by
    have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    nlinarith [sq_abs (θ.1 0), abs_nonneg (θ.1 0), sq_nonneg (θ.1 1)]
  have hθ1_le : |θ.1 1| ≤ 1 := by
    have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    nlinarith [sq_abs (θ.1 1), abs_nonneg (θ.1 1), sq_nonneg (θ.1 0)]
  have ha0_lt7 : |a0| < 7 := by
    dsimp [a0]; rw [abs_mul, abs_of_pos hlam_pos]
    calc lam * |θ.1 0| ≤ lam * 1 := mul_le_mul_of_nonneg_left hθ0_le hlam_pos.le
      _ < 7 := by linarith
  have ha1_lt7 : |a1| < 7 := by
    dsimp [a1]; rw [abs_mul, abs_of_pos hlam_pos]
    calc lam * |θ.1 1| ≤ lam * 1 := mul_le_mul_of_nonneg_left hθ1_le hlam_pos.le
      _ < 7 := by linarith
  let x_tw : Euc4 := mkEuc4 a0 a1 1 0
  let y_tw : Euc4 := twistedWhitneyModel x_tw
  have hy_tw_eq : y_tw = mkEuc4 1 (a0 / 8) (-1 + a1 / 8) 0 := by
    apply euc4_ext
    · rfl
    · rfl
    · change (3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|(1 : ℝ)| - 1 / 8)))) + a1 / 8 = -1 + a1 / 8
      norm_num
    · rfl
  have hy_ball : y_tw ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff, hy_tw_eq]
    have hsq : ‖mkEuc4 1 (a0 / 8) (-1 + a1 / 8) 0‖ ^ 2 < 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      change ‖(1 : ℝ)‖ ^ 2 + ‖a0 / 8‖ ^ 2 + ‖-1 + a1 / 8‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 < 4 ^ 2
      simp only [Real.norm_eq_abs, sq_abs]
      have ha0s := abs_lt.mp ha0_lt7
      have ha1s := abs_lt.mp ha1_lt7
      nlinarith
    nlinarith [norm_nonneg (mkEuc4 1 (a0 / 8) (-1 + a1 / 8) 0)]
  have hnorm_a : ‖(Outer.euc4HomeoEuc2ProdEuc2 x_tw).1‖ = lam := by
    have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 x_tw).1‖ ^ 2 = lam ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖a0‖ ^ 2 + ‖a1‖ ^ 2 = lam ^ 2
      have hθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
        have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 θ, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      simp only [Real.norm_eq_abs, sq_abs, a0, a1]
      nlinarith
    nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 x_tw).1]
  have hy_u : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_tw)).1‖ := by
    rw [Homeomorph.symm_apply_apply, hnorm_a]; exact hlam_gt1
  let y_dom : twistedWhitneyCollarDomain := ⟨y_tw, hy_ball, hy_u⟩
  have htw_eq : S.outerCollarTwistedChart k y_dom =
      T.map (θ, ⟨w, lt_of_le_of_lt hw_le (by norm_num)⟩) := by
    symm
    refine a4_collarTube_agrees_collarMap T θ hw_le _ ?_ ?_
    · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_tw)).1‖)⁻¹ •
          (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_tw)).1 =
        (3 / 4 + w 0 / 4) • θ.1
      rw [Homeomorph.symm_apply_apply, hnorm_a]
      have hfrac : (1 + lam)⁻¹ * lam = ρ := by
        dsimp [lam]
        field_simp [h1mρ_pos.ne']
        ring
      ext j; fin_cases j
      · change (1 + lam)⁻¹ * (lam * θ.1 0) = (3 / 4 + y₀ / 4) * θ.1 0
        rw [← mul_assoc, hfrac]
      · change (1 + lam)⁻¹ * (lam * θ.1 1) = (3 / 4 + y₀ / 4) * θ.1 1
        rw [← mul_assoc, hfrac]
    · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_tw)).2‖)⁻¹ •
          (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y_tw)).2 =
        WithLp.toLp 2 ![w 1, w 2]
      rw [Homeomorph.symm_apply_apply]
      have hnb : ‖(Outer.euc4HomeoEuc2ProdEuc2 x_tw).2‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = 1; norm_num
      rw [hnb]
      ext j; fin_cases j
      · change (1 + 1 : ℝ)⁻¹ * 1 = 1 / 2; norm_num
      · change (1 + 1 : ℝ)⁻¹ * 0 = 0; norm_num
  let p_h : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfr : (S.F' i).framing p_h = S.outerCollarTwistedChart k y_dom := hx.trans htw_eq.symm
  have hstat := hcharts.stationary_sheet k i p_h ⟨y_dom, hfr.symm⟩ (fun h => hi h.1)
  obtain ⟨z, hzB, hzEq⟩ := hstat
  have hzy : z = y_dom := a4_outerCollarTwistedChart_injective S k (hzEq.trans hfr)
  rw [hzy] at hzB
  change |y_tw 2 - 1| < 1 / 4 at hzB
  rw [hy_tw_eq] at hzB
  change |(-1 + a1 / 8) - 1| < 1 / 4 at hzB
  have ha1s := abs_lt.mp ha1_lt7
  have hlt := (abs_lt.mp hzB).1
  linarith

/-! ## Section 2: Local `C^∞` Submersions for Disc Branches in Polar Tube Coordinates -/

/-- Local `C^∞` submersion representing one branch `(D, x₀)` in a regular `C^∞` chart `Φ`. -/
private lemma a4_exists_branch_submersion
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_D : Set M} {b : FramedDiskBoundary M K_D} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {U : Set Euc4} (hU : IsOpen U) {Φ : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    {z₀ : Euc4} (hz₀ : z₀ ∈ U)
    (hΦ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ Φ) z₀))
    {x₀ : ClosedD2} (hx₀_open : (x₀ : Euc 2) ∈ OpenD2)
    (hEq : Φ z₀ = D.core x₀)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (r_x ε : ℝ) (h : Euc4 → Euc 2),
      0 < r_x ∧ r_x ≤ r_max ∧ Metric.ball x₀.1 r_x ⊆ OpenD2 ∧
      0 < ε ∧ Metric.ball z₀ ε ⊆ U ∧
      ContDiffOn ℝ 1 h (Metric.ball z₀ ε) ∧
      (∀ z ∈ Metric.ball z₀ ε,
        (Φ z ∈ D.core '' {u : ClosedD2 | u.1 ∈ Metric.ball x₀.1 r_x}) ↔ h z = 0) ∧
      (∀ v : Euc4, fderiv ℝ h z₀ v = 0 ↔
        fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ Φ) z₀ v ∈
          LinearMap.range (fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ discCoreMap4D D) x₀.1).toLinearMap) ∧
      Function.Surjective (fderiv ℝ h z₀) ∧
      (∀ v : Euc4, fderiv ℝ h z₀ v = 0 →
        ∃ c : ℝ → Euc4, HasDerivAt c v 0 ∧ c 0 = z₀ ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball z₀ ε ∧ h (c t) = 0) ∧
      (∀ δ > 0, ∃ z ∈ Metric.ball z₀ ε, z ≠ z₀ ∧ dist z z₀ < δ ∧ h z = 0) := by
  let p₀ : StandardHandle := (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  let e := chartAt Euc4 (Φ z₀)
  have hD_eq_p₀ : D.extMap (handleToEuc4 p₀) = Φ z₀ := (D.extMap_eq p₀).trans hEq.symm
  have he_src : Φ z₀ ∈ e.source := mem_chart_source Euc4 (Φ z₀)
  have hD_cd : ContDiffAt ℝ ∞ (e ∘ D.extMap) (handleToEuc4 p₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (D.extMap (handleToEuc4 p₀)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ z₀))
        (hD_eq_p₀.symm ▸ he_src)
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp (handleToEuc4 p₀) D.contMDiff_extMap.contMDiffAt)
  have hD_bij_e : Function.Bijective (fderiv ℝ (e ∘ D.extMap) (handleToEuc4 p₀)) := by
    have hb := hD_bij p₀
    rwa [hD_eq_p₀] at hb
  let LD : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ D.extMap) (handleToEuc4 p₀)).toLinearMap hD_bij_e).toContinuousLinearEquiv
  have hD_fd : HasFDerivAt (e ∘ D.extMap) (LD : Euc4 →L[ℝ] Euc4) (handleToEuc4 p₀) := by
    have hLeq : (LD : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ D.extMap) (handleToEuc4 p₀) :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hD_cd.differentiableAt (by simp)).hasFDerivAt
  let phD := hD_cd.toOpenPartialHomeomorph (e ∘ D.extMap) hD_fd (by simp)
  have hp₀_phD : handleToEuc4 p₀ ∈ phD.source := hD_cd.mem_toOpenPartialHomeomorph_source hD_fd (by simp)
  have hphD_coe : ∀ w, phD w = e (D.extMap w) :=
    fun w => congrFun (hD_cd.toOpenPartialHomeomorph_coe hD_fd (by simp)) w
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x₀.1 hx₀_open
  let S_open : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (phD.source ∩ (D.extMap ⁻¹' e.source))
  have hS_open : IsOpen S_open :=
    (phD.open_source.inter (e.open_source.preimage D.contMDiff_extMap.continuous)).preimage
      contDiff_euc2ProdToEuc4.continuous
  have hS_mem : (x₀.1, (0 : Euc 2)) ∈ S_open :=
    ⟨hp₀_phD, show D.extMap (handleToEuc4 p₀) ∈ e.source by rwa [hD_eq_p₀]⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hS_open (x₀.1, 0) hS_mem
  let r_x : ℝ := min (min r₁ r_max) (min r₂ 1)
  have hr_x_pos : 0 < r_x := lt_min (lt_min hr₁_pos hr_max) (lt_min hr₂_pos zero_lt_one)
  have hr_x_le_max : r_x ≤ r_max := (min_le_left _ _).trans (min_le_right _ _)
  have hr_x_sub_open : Metric.ball x₀.1 r_x ⊆ OpenD2 :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr₁_sub
  have hr_x_le_r₂ : r_x ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  let W_box : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ Metric.ball x₀.1 r_x ∧
    (euc4ToEuc2Prod w).2 ∈ Metric.ball (0 : Euc 2) r_x}
  have hW_open : IsOpen W_box :=
    (Metric.isOpen_ball.preimage (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous))
  have hW_sub_phD : W_box ⊆ phD.source ∩ (D.extMap ⁻¹' e.source) := by
    intro w hw
    have hmem : euc4ToEuc2Prod w ∈ Metric.ball (x₀.1, (0 : Euc 2)) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hw.1 hr_x_le_r₂, lt_of_lt_of_le hw.2 hr_x_le_r₂⟩
    have h4 := hr₂_sub hmem
    rwa [Set.mem_preimage, euc2ProdToEuc4_euc4ToEuc2Prod] at h4
  have hp₀_W : handleToEuc4 p₀ ∈ W_box := by
    simp [W_box, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p₀, hr_x_pos]
  have hΦ_cd : ContDiffAt ℝ ∞ (e ∘ Φ) z₀ := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (Φ z₀) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ z₀)) he_src
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp z₀ (hΦ_sm.contMDiffAt (hU.mem_nhds hz₀)))
  have hphD_symm_cd : ContDiffAt ℝ ∞ phD.symm (e (Φ z₀)) := by
    have hval : (e ∘ D.extMap) (handleToEuc4 p₀) = e (Φ z₀) := congrArg e hD_eq_p₀
    rw [← hval]
    exact hD_cd.to_localInverse hD_fd (by simp)
  let H : Euc4 → Euc4 := phD.symm ∘ e ∘ Φ
  let proj2 : Euc4 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
      (LinearEquiv.toContinuousLinearEquiv
        { toFun := euc4ToEuc2Prod
          invFun := euc2ProdToEuc4
          left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
          right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
          map_add' := fun a b => by
            apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
          map_smul' := fun c a => by
            apply Prod.ext <;> ext i <;> fin_cases i <;> rfl }).toContinuousLinearMap
  let h : Euc4 → Euc 2 := proj2 ∘ H
  have hH_cd : ContDiffAt ℝ ∞ H z₀ := hphD_symm_cd.comp z₀ hΦ_cd
  have hh_cd : ContDiffAt ℝ ∞ h z₀ := proj2.contDiff.contDiffAt.comp z₀ hH_cd
  let LΦ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Φ) z₀).toLinearMap hΦ_bij).toContinuousLinearEquiv
  have hΦ_fd : HasFDerivAt (e ∘ Φ) (LΦ : Euc4 →L[ℝ] Euc4) z₀ := by
    have hLeq : (LΦ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Φ) z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hΦ_cd.differentiableAt (by simp)).hasFDerivAt
  have hphD_symm_fd : HasFDerivAt phD.symm (LD.symm : Euc4 →L[ℝ] Euc4) (e (Φ z₀)) := by
    have hval : (e ∘ D.extMap) (handleToEuc4 p₀) = e (Φ z₀) := congrArg e hD_eq_p₀
    have hdiff : DifferentiableAt ℝ phD.symm (e (Φ z₀)) := hphD_symm_cd.differentiableAt (by simp)
    have hcomp_id : (phD.symm ∘ (e ∘ D.extMap)) =ᶠ[𝓝 (handleToEuc4 p₀)] id := by
      filter_upwards [phD.open_source.mem_nhds hp₀_phD] with w hw
      change phD.symm (e (D.extMap w)) = w
      rw [← hphD_coe w]
      exact phD.left_inv hw
    have hcomp_fd : (fderiv ℝ phD.symm (e (Φ z₀))).comp (LD : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hdiff' : HasFDerivAt phD.symm (fderiv ℝ phD.symm (e (Φ z₀)))
          ((e ∘ D.extMap) (handleToEuc4 p₀)) := by
        rw [hval]; exact hdiff.hasFDerivAt
      have h1 := (hdiff'.comp (handleToEuc4 p₀) hD_fd).fderiv
      have h2 : fderiv ℝ (phD.symm ∘ e ∘ D.extMap) (handleToEuc4 p₀) =
          fderiv ℝ id (handleToEuc4 p₀) := hcomp_id.fderiv_eq
      rw [fderiv_id] at h2
      rw [← h1, h2]
    have heq : fderiv ℝ phD.symm (e (Φ z₀)) = (LD.symm : Euc4 →L[ℝ] Euc4) := by
      apply ContinuousLinearMap.ext; intro v
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (LD.symm v)) hcomp_fd
      simpa [ContinuousLinearMap.comp_apply] using this
    rw [← heq]
    exact hdiff.hasFDerivAt
  let LH : Euc4 ≃L[ℝ] Euc4 := LΦ.trans LD.symm
  have hH_fd : HasFDerivAt H (LH : Euc4 →L[ℝ] Euc4) z₀ := by
    have h := hphD_symm_fd.comp z₀ hΦ_fd
    have hLeq : (LD.symm : Euc4 →L[ℝ] Euc4).comp (LΦ : Euc4 →L[ℝ] Euc4) = (LH : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => rfl
    rwa [hLeq] at h
  let phH := hH_cd.toOpenPartialHomeomorph H hH_fd (by simp)
  have hz₀_phH : z₀ ∈ phH.source := hH_cd.mem_toOpenPartialHomeomorph_source hH_fd (by simp)
  have hphH_coe : ∀ z, phH z = H z :=
    fun z => congrFun (hH_cd.toOpenPartialHomeomorph_coe hH_fd (by simp)) z
  have hH_z₀ : H z₀ = handleToEuc4 p₀ := by
    change phD.symm (e (Φ z₀)) = handleToEuc4 p₀
    rw [← hD_eq_p₀, ← hphD_coe]
    exact phD.left_inv hp₀_phD
  have hphH_symm_cd : ContDiffAt ℝ ∞ phH.symm (handleToEuc4 p₀) := by
    rw [← hH_z₀]
    exact hH_cd.to_localInverse hH_fd (by simp)
  have hphH_symm_fd : HasFDerivAt phH.symm (LH.symm : Euc4 →L[ℝ] Euc4) (handleToEuc4 p₀) := by
    have hdiff : DifferentiableAt ℝ phH.symm (handleToEuc4 p₀) := hphH_symm_cd.differentiableAt (by simp)
    have hcomp_id : (phH.symm ∘ H) =ᶠ[𝓝 z₀] id := by
      filter_upwards [phH.open_source.mem_nhds hz₀_phH] with z hz
      change phH.symm (H z) = z
      rw [← hphH_coe z]
      exact phH.left_inv hz
    have hcomp_fd : (fderiv ℝ phH.symm (handleToEuc4 p₀)).comp (LH : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hdiff' : HasFDerivAt phH.symm (fderiv ℝ phH.symm (handleToEuc4 p₀)) (H z₀) := by
        rw [hH_z₀]; exact hdiff.hasFDerivAt
      have h1 := (hdiff'.comp z₀ hH_fd).fderiv
      have h2 : fderiv ℝ (phH.symm ∘ H) z₀ = fderiv ℝ id z₀ := hcomp_id.fderiv_eq
      rw [fderiv_id] at h2
      rw [← h1, h2]
    have heq : fderiv ℝ phH.symm (handleToEuc4 p₀) = (LH.symm : Euc4 →L[ℝ] Euc4) := by
      apply ContinuousLinearMap.ext; intro v
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (LH.symm v)) hcomp_fd
      simpa [ContinuousLinearMap.comp_apply] using this
    rw [← heq]
    exact hdiff.hasFDerivAt
  have hImg_open : IsOpen (phD '' W_box) := by
    have heq : phD '' W_box = phD.target ∩ phD.symm ⁻¹' W_box := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_src := (hW_sub_phD hw).1
        exact ⟨phD.map_source hw_src, by rwa [Set.mem_preimage, phD.left_inv hw_src]⟩
      · rintro ⟨hyT, hyW⟩
        exact ⟨phD.symm y, hyW, phD.right_inv hyT⟩
    rw [heq]
    exact phD.continuousOn_symm.isOpen_inter_preimage phD.open_target hW_open
  obtain ⟨V_cd, hV_cd_nhds, hV_cd_on⟩ := hh_cd.contDiffOn (by simp : (1 : WithTop ℕ∞) ≤ ∞) (by simp)
  obtain ⟨V_cd_open, hV_sub, hV_open, hz₀_V⟩ := _root_.mem_nhds_iff.mp hV_cd_nhds
  let V_all : Set Euc4 :=
    (V_cd_open ∩ phH.source) ∩ ((U ∩ Φ ⁻¹' e.source) ∩ (e ∘ Φ) ⁻¹' (phD '' W_box))
  have hΦ_cont_U : ContinuousOn Φ U := hΦ_sm.continuousOn
  have heΦ_cont : ContinuousOn (e ∘ Φ) (U ∩ Φ ⁻¹' e.source) :=
    e.continuousOn.comp (hΦ_cont_U.mono Set.inter_subset_left) Set.inter_subset_right
  have hU_esrc_open : IsOpen (U ∩ Φ ⁻¹' e.source) :=
    hΦ_cont_U.isOpen_inter_preimage hU e.open_source
  have hV_all_open : IsOpen V_all :=
    (hV_open.inter phH.open_source).inter (heΦ_cont.isOpen_inter_preimage hU_esrc_open hImg_open)
  have hz₀_Vall : z₀ ∈ V_all :=
    ⟨⟨hz₀_V, hz₀_phH⟩, ⟨⟨hz₀, he_src⟩, ⟨handleToEuc4 p₀, hp₀_W, by rw [hphD_coe, hD_eq_p₀]; rfl⟩⟩⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hV_all_open z₀ hz₀_Vall
  have hh_fd : HasFDerivAt h (proj2.comp (LH : Euc4 →L[ℝ] Euc4)) z₀ :=
    proj2.hasFDerivAt.comp z₀ hH_fd
  refine ⟨r_x, ε, h, hr_x_pos, hr_x_le_max, hr_x_sub_open, hε_pos,
    fun z hz => (hε_sub hz).2.1.1,
    hV_cd_on.mono (fun z hz => hV_sub (hε_sub hz).1.1), ?_, ?_, ?_, ?_, ?_⟩
  · -- Equivalence `Φ z ∈ D.core '' B(x₀, r_x) ↔ h z = 0` on `B(z₀, ε)`.
    intro z hz
    have hze := (hε_sub hz).2.1.2
    have hzw := (hε_sub hz).2.2
    obtain ⟨w, hwW, hwEq⟩ := hzw
    have hw_src : w ∈ phD.source := (hW_sub_phD hwW).1
    have hw_esrc : D.extMap w ∈ e.source := (hW_sub_phD hwW).2
    have hHz : H z = w := by
      change phD.symm ((e ∘ Φ) z) = w
      rw [← hwEq]
      exact phD.left_inv hw_src
    have hΦz_eq : Φ z = D.extMap w := by
      have h1 : e (Φ z) = e (D.extMap w) := hwEq.symm.trans (hphD_coe w)
      exact e.injOn hze hw_esrc h1
    constructor
    · rintro ⟨u, hu, huEq⟩
      let q : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hqW : handleToEuc4 q ∈ W_box :=
        ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q] using hu,
          by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q, hr_x_pos]⟩
      have hq_src : handleToEuc4 q ∈ phD.source := (hW_sub_phD hqW).1
      have hEq_phD : phD (handleToEuc4 q) = phD w := by
        rw [hphD_coe, hphD_coe, D.extMap_eq q, ← hΦz_eq]
        exact congrArg e huEq
      have hwq : w = handleToEuc4 q := (phD.injOn hq_src hw_src hEq_phD).symm
      change proj2 (H z) = 0
      rw [hHz, hwq]
      simp [proj2, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q]
    · intro hhz
      change (euc4ToEuc2Prod (H z)).2 = 0 at hhz
      rw [hHz] at hhz
      let u : ClosedD2 := ⟨(euc4ToEuc2Prod w).1, Metric.ball_subset_closedBall (hr_x_sub_open hwW.1)⟩
      refine ⟨u, hwW.1, ?_⟩
      let q : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hqw : handleToEuc4 q = w := by
        unfold handleToEuc4 q u
        change euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, 0) = w
        rw [← hhz, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hΦz_eq, ← hqw]
      exact (D.extMap_eq q).symm
  · -- Kernel characterization.
    intro v
    rw [hh_fd.fderiv]
    let incl1 : Euc 2 →L[ℝ] Euc4 :=
      (LinearEquiv.toContinuousLinearEquiv
        { toFun := euc2ProdToEuc4
          invFun := euc4ToEuc2Prod
          left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
          right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
          map_add' := fun a b => by ext i; fin_cases i <;> rfl
          map_smul' := fun c a => by ext i; fin_cases i <;> rfl }).toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    have hcore_fd : HasFDerivAt (e ∘ discCoreMap4D D) ((LD : Euc4 →L[ℝ] Euc4).comp incl1) x₀.1 := by
      have hcomp : (e ∘ discCoreMap4D D) = (e ∘ D.extMap) ∘ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) := rfl
      rw [hcomp]
      exact hD_fd.comp x₀.1 incl1.hasFDerivAt
    rw [hcore_fd.fderiv, hΦ_fd.fderiv]
    constructor
    · intro hv0
      have h2 : (euc4ToEuc2Prod (LD.symm (LΦ v))).2 = 0 := hv0
      refine ⟨(euc4ToEuc2Prod (LD.symm (LΦ v))).1, ?_⟩
      change LD (euc2ProdToEuc4 ((euc4ToEuc2Prod (LD.symm (LΦ v))).1, 0)) = LΦ v
      rw [← h2, euc2ProdToEuc4_euc4ToEuc2Prod]
      exact LD.apply_symm_apply (LΦ v)
    · rintro ⟨u, hu⟩
      change LD (euc2ProdToEuc4 (u, 0)) = LΦ v at hu
      have h1 : LD.symm (LΦ v) = euc2ProdToEuc4 (u, 0) := by
        rw [← hu]; exact LD.symm_apply_apply _
      change (euc4ToEuc2Prod (LD.symm (LΦ v))).2 = 0
      rw [h1, euc4ToEuc2Prod_euc2ProdToEuc4]
  · -- Surjectivity of `fderiv ℝ h z₀`.
    rw [hh_fd.fderiv]
    intro w
    refine ⟨LH.symm (euc2ProdToEuc4 (0, w)), ?_⟩
    simp [proj2, euc4ToEuc2Prod_euc2ProdToEuc4]
  · -- Curve tangent to any kernel vector `v`.
    intro v hv
    rw [hh_fd.fderiv] at hv
    let wv : Euc4 := LH v
    have hwv2 : (euc4ToEuc2Prod wv).2 = 0 := hv
    let c : ℝ → Euc4 := fun t => phH.symm (handleToEuc4 p₀ + t • wv)
    have hc0 : c 0 = z₀ := by
      dsimp [c]; rw [zero_smul, add_zero, ← hH_z₀, ← hphH_coe z₀]; exact phH.left_inv hz₀_phH
    have hc_deriv : HasDerivAt c v 0 := by
      have hline : HasDerivAt (fun t : ℝ => handleToEuc4 p₀ + t • wv) wv 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • wv) wv 0 := by
          have h := (hasDerivAt_id (0 : ℝ)).smul_const wv
          rwa [one_smul] at h
        exact h1.const_add (handleToEuc4 p₀)
      have hfd0 : HasFDerivAt phH.symm (LH.symm : Euc4 →L[ℝ] Euc4) (handleToEuc4 p₀ + (0 : ℝ) • wv) := by
        rw [zero_smul, add_zero]; exact hphH_symm_fd
      have hcomp : HasDerivAt (phH.symm ∘ fun t : ℝ => handleToEuc4 p₀ + t • wv) (LH.symm wv) 0 :=
        hfd0.comp_hasDerivAt 0 hline
      rw [LH.symm_apply_apply] at hcomp
      exact hcomp
    have htgt : handleToEuc4 p₀ ∈ phH.target := by
      rw [← hH_z₀, ← hphH_coe z₀]; exact phH.map_source hz₀_phH
    let U_tgt : Set Euc4 := phH.target ∩ phH.symm ⁻¹' Metric.ball z₀ ε
    have hU_tgt_open : IsOpen U_tgt :=
      phH.continuousOn_symm.isOpen_inter_preimage phH.open_target Metric.isOpen_ball
    have hU_tgt_mem : handleToEuc4 p₀ ∈ U_tgt := by
      refine ⟨htgt, ?_⟩
      have hinv : phH.symm (handleToEuc4 p₀) = z₀ := by
        rw [← hH_z₀, ← hphH_coe z₀]; exact phH.left_inv hz₀_phH
      rw [Set.mem_preimage, hinv]; exact Metric.mem_ball_self hε_pos
    have hline_cont : Continuous (fun t : ℝ => handleToEuc4 p₀ + t • wv) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ => handleToEuc4 p₀ + t • wv) ⁻¹' U_tgt ∈ 𝓝 (0 : ℝ) :=
      (hU_tgt_open.preimage hline_cont).mem_nhds (by simpa using hU_tgt_mem)
    refine ⟨c, hc_deriv, hc0, ?_⟩
    filter_upwards [hnhds] with t ht
    refine ⟨ht.2, ?_⟩
    have hHct : H (c t) = handleToEuc4 p₀ + t • wv := by
      rw [← hphH_coe (c t)]; exact phH.right_inv ht.1
    change proj2 (H (c t)) = 0
    rw [hHct, map_add, map_smul]
    have hp0 : proj2 (handleToEuc4 p₀) = 0 := by
      simp [proj2, handleToEuc4, p₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hpw : proj2 wv = 0 := hwv2
    rw [hp0, hpw, smul_zero, add_zero]
  · -- Sequence of points on the branch approaching `z₀`.
    intro δ hδ
    have htgt : handleToEuc4 p₀ ∈ phH.target := by
      rw [← hH_z₀, ← hphH_coe z₀]; exact phH.map_source hz₀_phH
    let U_tgt : Set Euc4 := phH.target ∩ phH.symm ⁻¹' Metric.ball z₀ (min ε δ)
    have hU_tgt_open : IsOpen U_tgt :=
      phH.continuousOn_symm.isOpen_inter_preimage phH.open_target Metric.isOpen_ball
    have hU_tgt_mem : handleToEuc4 p₀ ∈ U_tgt := by
      refine ⟨htgt, ?_⟩
      have hinv : phH.symm (handleToEuc4 p₀) = z₀ := by
        rw [← hH_z₀, ← hphH_coe z₀]; exact phH.left_inv hz₀_phH
      rw [Set.mem_preimage, hinv, Metric.mem_ball, dist_self]
      exact lt_min hε_pos hδ
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hU_tgt_open (handleToEuc4 p₀) hU_tgt_mem
    let step : Euc 2 := WithLp.toLp 2 ![η / 2, 0]
    let w_new : Euc4 := euc2ProdToEuc4 (x₀.1 + step, 0)
    have hw_dist : dist w_new (handleToEuc4 p₀) < η := by
      rw [dist_eq_norm]
      have hsq : ‖w_new - handleToEuc4 p₀‖ ^ 2 = (η / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [w_new, handleToEuc4, p₀, euc2ProdToEuc4, step, Real.norm_eq_abs, abs_of_pos hη_pos]
      nlinarith [norm_nonneg (w_new - handleToEuc4 p₀)]
    have hw_mem := hη_sub hw_dist
    let z_new := phH.symm w_new
    have hz_ball : z_new ∈ Metric.ball z₀ (min ε δ) := hw_mem.2
    have hz_ε : z_new ∈ Metric.ball z₀ ε := Metric.ball_subset_ball (min_le_left _ _) hz_ball
    have hz_δ : dist z_new z₀ < δ := lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_right _ _)
    have hHz_new : H z_new = w_new := by
      rw [← hphH_coe z_new]
      exact phH.right_inv hw_mem.1
    have hz_ne : z_new ≠ z₀ := by
      intro heq
      have h1 : w_new = handleToEuc4 p₀ := by rw [← hHz_new, heq, hH_z₀]
      have h2 := congrArg (fun v : Euc4 => v 0) h1
      simp [w_new, handleToEuc4, p₀, euc2ProdToEuc4, step] at h2
      linarith
    refine ⟨z_new, hz_ε, hz_ne, hz_δ, ?_⟩
    change (euc4ToEuc2Prod (H z_new)).2 = 0
    rw [hHz_new, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Two transverse 2D core tangent spaces in `Euc4` have trivial intersection. -/
private lemma a4_transverse_submersions_ker_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ : Euc4 → M} {z₀ : Euc4}
    (hΦ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ Φ) z₀))
    {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (hEqΦ : Φ z₀ = α x)
    (htransv : IsManifoldTransverseAt 4 α β x y)
    {h₀ h₁ : Euc4 → Euc 2}
    (hh₀ : ∀ v, fderiv ℝ h₀ z₀ v = 0 ↔
      fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ Φ) z₀ v ∈
        LinearMap.range (fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ α) x).toLinearMap)
    (hh₁ : ∀ v, fderiv ℝ h₁ z₀ v = 0 ↔
      fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ Φ) z₀ v ∈
        LinearMap.range (fderiv ℝ (chartAt Euc4 (Φ z₀) ∘ β) y).toLinearMap)
    {v : Euc4} (hv₀ : fderiv ℝ h₀ z₀ v = 0) (hv₁ : fderiv ℝ h₁ z₀ v = 0) :
    v = 0 := by
  let e := chartAt Euc4 (Φ z₀)
  let A : Submodule ℝ Euc4 := LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap
  let B : Submodule ℝ Euc4 := LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap
  have hsup : A ⊔ B = ⊤ := by
    have h := htransv hEq
    simpa [e, A, B, hEqΦ] using h
  have hfinA : Module.finrank ℝ A ≤ 2 := by
    have h := LinearMap.finrank_range_le (fderiv ℝ (e ∘ α) x).toLinearMap
    simpa [A, finrank_euclideanSpace_fin] using h
  have hfinB : Module.finrank ℝ B ≤ 2 := by
    have h := LinearMap.finrank_range_le (fderiv ℝ (e ∘ β) y).toLinearMap
    simpa [B, finrank_euclideanSpace_fin] using h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hsup, finrank_top, finrank_euclideanSpace_fin] at hsum
  have hinf0 : Module.finrank ℝ (A ⊓ B : Submodule ℝ Euc4) = 0 := by omega
  have hbot : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hinf0
  have hmem : fderiv ℝ (e ∘ Φ) z₀ v ∈ A ⊓ B := ⟨(hh₀ v).mp hv₀, (hh₁ v).mp hv₁⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hΦ_bij.1 (hmem.trans (map_zero _).symm)

/-! ## Section 3: Double-Point Analysis inside `outerCollar k` -/

private lemma a4_core_param_mem_openD2_of_mem_collar
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (k : S.κ) (i : ι) (x : ClosedD2)
    (hx : (S.F' i).core x ∈ Set.range (S.outerCollar k).collarMap) :
    (x : Euc 2) ∈ OpenD2 := by
  by_contra h
  have hnorm : ‖(x : Euc 2)‖ = 1 :=
    le_antisymm (norm_le_one_of_closedD2 x) (not_lt.mp (mt mem_ball_zero_iff.mpr h))
  let z : BoundaryS1 := ⟨x.1, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hxb : (S.F' i).core x ∈ Set.range (P.boundary i).map := by
    have hz : boundaryS1ToD2 z = x := Subtype.ext rfl
    rw [← hz, (S.F' i).core_agrees_boundary z]
    exact ⟨_, rfl⟩
  exact Set.disjoint_left.mp (S.outerCollar_avoid_bdy k i) hx hxb

private lemma a4_doublePoint_transverse
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) {i j : ι} {x y : ClosedD2}
    (hne : (i, x) ≠ (j, y)) (hEq : (S.F' i).core x = (S.F' j).core y) :
    IsManifoldTransverseAt 4 (discCoreMap4D (S.F' i)) (discCoreMap4D (S.F' j)) x.1 y.1 := by
  have hEq' : discCoreMap4D (S.F' i) x.1 = discCoreMap4D (S.F' j) y.1 :=
    (discCoreMap4D_eq_core (S.F' i) x).trans (hEq.trans (discCoreMap4D_eq_core (S.F' j) y).symm)
  rw [← manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq']
  by_cases hij : i = j
  · subst j
    have hxy : x ≠ y := fun h => hne (congrArg (Prod.mk i) h)
    rcases (S.FF_self_balanced i).2.1 (x, y) ⟨hxy, hEq⟩ with h | h <;> dsimp only at h <;> rw [h] <;> decide
  · rcases (S.FF_ne_balanced i j hij).2.1 (x, y) hEq with h | h <;> dsimp only at h <;> rw [h] <;> decide

private lemma a4_phi_bijective_fderiv
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ)
    (θ : BoundaryS1) {z : Euc4} (hz : z ∈ a4TubeBox) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Q.collarExt k (a4TubeParam θ z)) ∘
      (fun w => Q.collarExt k (a4TubeParam θ w))) z) := by
  have h1 := Q.collarExt_regular k (a4TubeParam θ z) (a4_collarExt_eq_collarTube Q k θ hz.2.le).1
  have h2 := fderiv_a4TubeParam_bijective θ (q3Gauge_lt_one_bounds hz.2).1
  have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Q.collarExt k (a4TubeParam θ z)) ∘ Q.collarExt k)
      (a4TubeParam θ z) := by
    have hm := (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (Q.collarExt k (a4TubeParam θ z)))
      (mem_chart_source Euc4 (Q.collarExt k (a4TubeParam θ z)))).comp (a4TubeParam θ z)
      ((Q.collarExt_smooth k).contMDiffAt
        ((Q.collarDomain_open k).mem_nhds (a4_collarExt_eq_collarTube Q k θ hz.2.le).1))
    exact contMDiffAt_iff_contDiffAt.mp hm
  have hcomp := ((hcd1.differentiableAt (by simp)).hasFDerivAt.comp z
    ((contDiff_a4TubeParam θ).differentiable (by simp) z).hasFDerivAt).fderiv
  change Function.Bijective (fderiv ℝ
    ((chartAt Euc4 (Q.collarExt k (a4TubeParam θ z)) ∘ Q.collarExt k) ∘ a4TubeParam θ) z)
  rw [hcomp]
  exact h1.comp h2

private lemma a4_exists_doublePoint_local_submersions
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ)
    (θ : BoundaryS1) {z₀ : Euc4} (hz₀ : z₀ ∈ a4TubeBox)
    {i j : ι} {x y : ClosedD2} (hne : (i, x) ≠ (j, y))
    (hEqx : Q.collarExt k (a4TubeParam θ z₀) = (Q.S.F' i).core x)
    (hEqy : Q.collarExt k (a4TubeParam θ z₀) = (Q.S.F' j).core y) :
    ∃ (ε : ℝ) (h₁ h₂ : Euc4 → Euc 2),
      0 < ε ∧ Metric.ball z₀ ε ⊆ a4TubeBox ∧
      ContDiffOn ℝ 1 h₁ (Metric.ball z₀ ε) ∧ ContDiffOn ℝ 1 h₂ (Metric.ball z₀ ε) ∧
      h₁ z₀ = 0 ∧ h₂ z₀ = 0 ∧
      (∀ z ∈ Metric.ball z₀ ε, h₁ z = 0 → Q.collarExt k (a4TubeParam θ z) ∈ Set.range (Q.S.F' i).core) ∧
      (∀ z ∈ Metric.ball z₀ ε, h₂ z = 0 → Q.collarExt k (a4TubeParam θ z) ∈ Set.range (Q.S.F' j).core) ∧
      (∀ z ∈ Metric.ball z₀ ε, i ≠ j → Q.collarExt k (a4TubeParam θ z) ∈ Set.range (Q.S.F' i).core → h₁ z = 0) ∧
      (∀ z ∈ Metric.ball z₀ ε, i ≠ j → Q.collarExt k (a4TubeParam θ z) ∈ Set.range (Q.S.F' j).core → h₂ z = 0) ∧
      (∀ z ∈ Metric.ball z₀ ε,
        Q.collarExt k (a4TubeParam θ z) ∈ stage3WhitneyObstacle P Q.S.F' ↔ h₁ z = 0 ∨ h₂ z = 0) ∧
      (∀ z ∈ Metric.ball z₀ ε, h₁ z = 0 → h₂ z = 0 → z = z₀) ∧
      (∀ v : Euc4, fderiv ℝ h₁ z₀ v = 0 → fderiv ℝ h₂ z₀ v = 0 → v = 0) ∧
      Function.Surjective (fderiv ℝ h₁ z₀) ∧ Function.Surjective (fderiv ℝ h₂ z₀) ∧
      (∀ v : Euc4, fderiv ℝ h₁ z₀ v = 0 →
        ∃ c : ℝ → Euc4, HasDerivAt c v 0 ∧ c 0 = z₀ ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball z₀ ε ∧ h₁ (c t) = 0) ∧
      (∀ v : Euc4, fderiv ℝ h₂ z₀ v = 0 →
        ∃ c : ℝ → Euc4, HasDerivAt c v 0 ∧ c 0 = z₀ ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball z₀ ε ∧ h₂ (c t) = 0) ∧
      (∀ δ > 0, ∃ z ∈ Metric.ball z₀ ε, z ≠ z₀ ∧ dist z z₀ < δ ∧ h₁ z = 0) ∧
      (∀ δ > 0, ∃ z ∈ Metric.ball z₀ ε, z ≠ z₀ ∧ dist z z₀ < δ ∧ h₂ z = 0) := by
  classical
  let Φ : Euc4 → M := fun z => Q.collarExt k (a4TubeParam θ z)
  have hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ a4TubeBox :=
    (Q.collarExt_smooth k).comp (contDiff_a4TubeParam θ).contMDiff.contMDiffOn
      (fun z hz => (a4_collarExt_eq_collarTube Q k θ hz.2.le).1)
  have hΦ_bij := a4_phi_bijective_fderiv Q k θ hz₀
  have hz₀_col : Φ z₀ ∈ Set.range (Q.S.outerCollar k).collarMap := by
    obtain ⟨p, hp1, hp2⟩ := a4_collarAnnulus_of_q3Gauge_le_one (a4RotS1 θ (z₀ 0)) hz₀.2.le
    have htp : a4TubeParam θ z₀ = handleToEuc4 p.1 := by
      unfold a4TubeParam handleToEuc4; congr 1; exact Prod.ext hp1.symm hp2.symm
    exact ⟨p, (Q.collarExt_eq k p).symm.trans (congrArg (Q.collarExt k) htp.symm)⟩
  have hx_open : (x : Euc 2) ∈ OpenD2 :=
    a4_core_param_mem_openD2_of_mem_collar Q.S k i x (hEqx ▸ hz₀_col)
  have hy_open : (y : Euc 2) ∈ OpenD2 :=
    a4_core_param_mem_openD2_of_mem_collar Q.S k j y (hEqy ▸ hz₀_col)
  let r_sep : ℝ := if hxy : x = y then 1 else dist x.1 y.1 / 2
  have hr_sep_pos : 0 < r_sep := by
    dsimp [r_sep]
    split_ifs with hxy
    · exact zero_lt_one
    · exact half_pos (dist_pos.mpr fun h => hxy (Subtype.ext h))
  obtain ⟨r₁, ε₁, h₁, hr₁_pos, hr₁_le, _, hε₁_pos, hε₁_sub, hh₁_sm, hh₁_iff, hh₁_ker, hh₁_surj, hh₁_crv, hh₁_seq⟩ :=
    a4_exists_branch_submersion (Q.S.F' i) (Q.S.F'_bij i) isOpen_a4TubeBox hΦ_sm hz₀ hΦ_bij
      hx_open hEqx hr_sep_pos
  obtain ⟨r₂, ε₂, h₂, hr₂_pos, hr₂_le, _, hε₂_pos, hε₂_sub, hh₂_sm, hh₂_iff, hh₂_ker, hh₂_surj, hh₂_crv, hh₂_seq⟩ :=
    a4_exists_branch_submersion (Q.S.F' j) (Q.S.F'_bij j) isOpen_a4TubeBox hΦ_sm hz₀ hΦ_bij
      hy_open hEqy hr_sep_pos
  let B₁ : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ Metric.ball x.1 r₁}
  let B₂ : Set ClosedD2 := {v : ClosedD2 | v.1 ∈ Metric.ball y.1 r₂}
  let restOther : Set M :=
    ⋃ (l : {l : ι // l ≠ i ∧ l ≠ j}), Set.range (Q.S.F' l.1).core
  have hrestOther_cl : IsClosed restOther :=
    (((Q.S.FG'_lf.subset fun l => (Q.S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
      Subtype.val_injective)).isClosed_iUnion fun l => (isCompact_range (Q.S.F' l.1).core.continuous).isClosed
  have hrestOther_miss : Φ z₀ ∉ restOther := by
    rintro h
    obtain ⟨⟨l, hli, hlj⟩, w, hw⟩ := Set.mem_iUnion.mp h
    have htag1 : (Sum.inl (i, x) : SheetDom ι) ≠ Sum.inl (j, y) := fun h => hne (Sum.inl.inj h)
    have htag2 : (Sum.inl (i, x) : SheetDom ι) ≠ Sum.inl (l, w) := fun h =>
      hli (congrArg Prod.fst (Sum.inl.inj h)).symm
    have htag3 : (Sum.inl (j, y) : SheetDom ι) ≠ Sum.inl (l, w) := fun h =>
      hlj (congrArg Prod.fst (Sum.inl.inj h)).symm
    exact Q.S.no_triple (Sum.inl (i, x)) (Sum.inl (j, y)) (Sum.inl (l, w)) htag1 htag2 htag3
      (hEqx.symm.trans hEqy) (hEqx.symm.trans hw.symm)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hB₁_open : IsOpen B₁ := Metric.isOpen_ball.preimage continuous_subtype_val
  have hB₂_open : IsOpen B₂ := Metric.isOpen_ball.preimage continuous_subtype_val
  let restIJ : Set M :=
    if hij : i = j then (Q.S.F' i).core '' (B₁ ∪ B₂)ᶜ
    else ((Q.S.F' i).core '' B₁ᶜ) ∪ ((Q.S.F' j).core '' B₂ᶜ)
  have hrestIJ_cl : IsClosed restIJ := by
    dsimp [restIJ]
    split_ifs
    · exact ((hB₁_open.union hB₂_open).isClosed_compl.isCompact.image (Q.S.F' i).core.continuous).isClosed
    · exact ((hB₁_open.isClosed_compl.isCompact.image (Q.S.F' i).core.continuous).isClosed).union
        ((hB₂_open.isClosed_compl.isCompact.image (Q.S.F' j).core.continuous).isClosed)
  have hrestIJ_miss : Φ z₀ ∉ restIJ := by
    dsimp [restIJ]
    split_ifs with hij
    · subst j
      rintro ⟨w, hw, hwEq⟩
      have hwx : w ≠ x := fun h => hw (Or.inl (by simp [B₁, h, hr₁_pos]))
      have hwy : w ≠ y := fun h => hw (Or.inr (by simp [B₂, h, hr₂_pos]))
      have hxy : x ≠ y := fun h => hne (congrArg (Prod.mk i) h)
      exact Q.S.no_triple (Sum.inl (i, x)) (Sum.inl (i, y)) (Sum.inl (i, w))
        (fun h => hxy (congrArg Prod.snd (Sum.inl.inj h)))
        (fun h => hwx.symm (congrArg Prod.snd (Sum.inl.inj h)))
        (fun h => hwy.symm (congrArg Prod.snd (Sum.inl.inj h)))
        (hEqx.symm.trans hEqy) (hEqx.symm.trans hwEq.symm)
    · rintro (⟨w, hw, hwEq⟩ | ⟨w, hw, hwEq⟩)
      · have hwx : w ≠ x := fun h => hw (by simp [B₁, h, hr₁_pos])
        exact Q.S.no_triple (Sum.inl (i, x)) (Sum.inl (j, y)) (Sum.inl (i, w))
          (fun h => hij (congrArg Prod.fst (Sum.inl.inj h)))
          (fun h => hwx.symm (congrArg Prod.snd (Sum.inl.inj h)))
          (fun h => (Ne.symm hij) (congrArg Prod.fst (Sum.inl.inj h)))
          (hEqx.symm.trans hEqy) (hEqx.symm.trans hwEq.symm)
      · have hwy : w ≠ y := fun h => hw (by simp [B₂, h, hr₂_pos])
        exact Q.S.no_triple (Sum.inl (i, x)) (Sum.inl (j, y)) (Sum.inl (j, w))
          (fun h => hij (congrArg Prod.fst (Sum.inl.inj h)))
          (fun h => hij (congrArg Prod.fst (Sum.inl.inj h)))
          (fun h => hwy.symm (congrArg Prod.snd (Sum.inl.inj h)))
          (hEqx.symm.trans hEqy) (hEqx.symm.trans hwEq.symm)
  let D_other : Set M :=
    (fun p : ClosedD2 × ClosedD2 => (Q.S.F' i).core p.1) ''
      ({p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧ (Q.S.F' i).core p.1 = (Q.S.F' j).core p.2 ∧
        (Q.S.F' i).core p.1 ≠ Φ z₀})
  have hD_other_fin : D_other.Finite := by
    apply Set.Finite.image
    by_cases hij : i = j
    · subst j
      exact (Q.S.FF_self_balanced i).1.subset fun p hp =>
        ⟨fun h => hp.1 (congrArg (Prod.mk i) h), hp.2.1⟩
    · exact (Q.S.FF_ne_balanced i j hij).1.subset fun p hp => hp.2.1
  have hD_other_cl : IsClosed D_other := hD_other_fin.isClosed
  have hD_other_miss : Φ z₀ ∉ D_other := by rintro ⟨_, ⟨_, _, hne'⟩, hEq'⟩; exact hne' hEq'
  let Bad : Set M := restOther ∪ restIJ ∪ D_other
  have hBad_cl : IsClosed Bad := (hrestOther_cl.union hrestIJ_cl).union hD_other_cl
  have hBad_miss : Φ z₀ ∉ Bad := fun h => h.elim (fun h1 => h1.elim hrestOther_miss hrestIJ_miss) hD_other_miss
  have hGood_open : IsOpen (a4TubeBox ∩ Φ ⁻¹' Badᶜ) :=
    hΦ_sm.continuousOn.isOpen_inter_preimage isOpen_a4TubeBox hBad_cl.isOpen_compl
  obtain ⟨ε₃, hε₃_pos, hε₃_sub⟩ := Metric.isOpen_iff.mp hGood_open z₀ ⟨hz₀, hBad_miss⟩
  let ε : ℝ := min (min ε₁ ε₂) ε₃
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) hε₃_pos
  have hε_le1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le3 : ε ≤ ε₃ := min_le_right _ _
  have hΦ_inj : Set.InjOn Φ a4TubeBox := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := (a4_collarExt_eq_collarTube Q k θ hz₁.2.le).2
    have h2 := (a4_collarExt_eq_collarTube Q k θ hz₂.2.le).2
    have hT := (Q.C.collarTubes k).isOpenEmbedding.injective (h1.symm.trans (hEq.trans h2))
    have hs := a4RotS1_injOn θ (abs_lt.mp hz₁.1) (abs_lt.mp hz₂.1) (congrArg Prod.fst hT)
    have hw : a4WOfZ z₁ = a4WOfZ z₂ := congrArg (fun p => p.2.1) hT
    rw [← a4ZOfSW_a4WOfZ z₁, ← a4ZOfSW_a4WOfZ z₂, hs, hw]
  have hh₁_0 : h₁ z₀ = 0 :=
    (hh₁_iff z₀ (Metric.mem_ball_self hε₁_pos)).mp ⟨x, Metric.mem_ball_self hr₁_pos, hEqx.symm⟩
  have hh₂_0 : h₂ z₀ = 0 :=
    (hh₂_iff z₀ (Metric.mem_ball_self hε₂_pos)).mp ⟨y, Metric.mem_ball_self hr₂_pos, hEqy.symm⟩
  refine ⟨ε, h₁, h₂, hε_pos,
    (Metric.ball_subset_ball hε_le1).trans hε₁_sub,
    hh₁_sm.mono (Metric.ball_subset_ball hε_le1),
    hh₂_sm.mono (Metric.ball_subset_ball hε_le2),
    hh₁_0, hh₂_0,
    fun z hz h0 => by
      obtain ⟨u, _, hu⟩ := (hh₁_iff z (Metric.ball_subset_ball hε_le1 hz)).mpr h0
      exact ⟨u, hu⟩,
    fun z hz h0 => by
      obtain ⟨v, _, hv⟩ := (hh₂_iff z (Metric.ball_subset_ball hε_le2 hz)).mpr h0
      exact ⟨v, hv⟩,
    ?_, ?_, ?_, ?_, ?_, hh₁_surj, hh₂_surj, ?_, ?_, ?_, ?_⟩
  · -- When `i ≠ j`, `Φ z ∈ range (F' i).core → h₁ z = 0`.
    intro z hz hij ⟨u, hu⟩
    have hz_good : Φ z ∉ Bad := (hε₃_sub (Metric.ball_subset_ball hε_le3 hz)).2
    by_cases hu1 : u ∈ B₁
    · exact (hh₁_iff z (Metric.ball_subset_ball hε_le1 hz)).mp ⟨u, hu1, hu⟩
    · exfalso; apply hz_good; left; right
      dsimp [restIJ]; rw [ite_eq_right_iff.mpr fun h => absurd h hij]
      exact Or.inl ⟨u, hu1, hu⟩
  · -- When `i ≠ j`, `Φ z ∈ range (F' j).core → h₂ z = 0`.
    intro z hz hij ⟨v, hv⟩
    have hz_good : Φ z ∉ Bad := (hε₃_sub (Metric.ball_subset_ball hε_le3 hz)).2
    by_cases hv2 : v ∈ B₂
    · exact (hh₂_iff z (Metric.ball_subset_ball hε_le2 hz)).mp ⟨v, hv2, hv⟩
    · exfalso; apply hz_good; left; right
      dsimp [restIJ]; rw [ite_eq_right_iff.mpr fun h => absurd h hij]
      exact Or.inr ⟨v, hv2, hv⟩
  · -- `Φ z ∈ stage3WhitneyObstacle ↔ h₁ z = 0 ∨ h₂ z = 0`.
    intro z hz
    have hz_box : z ∈ a4TubeBox := ((Metric.ball_subset_ball hε_le1).trans hε₁_sub) hz
    have hz_good : Φ z ∉ Bad := (hε₃_sub (Metric.ball_subset_ball hε_le3 hz)).2
    have hz_col : Φ z ∈ Set.range (Q.S.outerCollar k).collarMap := by
      obtain ⟨p, hp1, hp2⟩ := a4_collarAnnulus_of_q3Gauge_le_one (a4RotS1 θ (z 0)) hz_box.2.le
      have htp : a4TubeParam θ z = handleToEuc4 p.1 := by
        unfold a4TubeParam handleToEuc4; congr 1; exact Prod.ext hp1.symm hp2.symm
      exact ⟨p, (Q.collarExt_eq k p).symm.trans (congrArg (Q.collarExt k) htp.symm)⟩
    constructor
    · intro hObs
      have hCore : Φ z ∈ ⋃ l, Set.range (Q.S.F' l).core := by
        rcases hObs with (hK | hBdy) | hC
        · exact False.elim (Set.disjoint_left.mp (Q.S.outerCollar k).disjoint_K hz_col hK)
        · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hBdy
          exact False.elim (Set.disjoint_left.mp (Q.S.outerCollar_avoid_bdy k l) hz_col hl)
        · exact hC
      obtain ⟨l, w, hw⟩ := Set.mem_iUnion.mp hCore
      by_cases hli : l = i
      · subst l
        by_cases hw1 : w ∈ B₁
        · exact Or.inl ((hh₁_iff z (Metric.ball_subset_ball hε_le1 hz)).mp ⟨w, hw1, hw⟩)
        · by_cases hij : i = j
          · subst j
            by_cases hw2 : w ∈ B₂
            · exact Or.inr ((hh₂_iff z (Metric.ball_subset_ball hε_le2 hz)).mp ⟨w, hw2, hw⟩)
            · exfalso; apply hz_good; left; right
              dsimp [restIJ]; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
              exact ⟨w, fun h => h.elim hw1 hw2, hw⟩
          · exfalso; apply hz_good; left; right
            dsimp [restIJ]; rw [ite_eq_right_iff.mpr fun h => absurd h hij]
            exact Or.inl ⟨w, hw1, hw⟩
      · by_cases hlj : l = j
        · subst l
          by_cases hw2 : w ∈ B₂
          · exact Or.inr ((hh₂_iff z (Metric.ball_subset_ball hε_le2 hz)).mp ⟨w, hw2, hw⟩)
          · exfalso; apply hz_good; left; right
            dsimp [restIJ]; rw [ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hli)]
            exact Or.inr ⟨w, hw2, hw⟩
        · exfalso; apply hz_good; left; left
          exact Set.mem_iUnion.mpr ⟨⟨l, hli, hlj⟩, w, hw⟩
    · rintro (h0 | h0)
      · obtain ⟨u, _, hu⟩ := (hh₁_iff z (Metric.ball_subset_ball hε_le1 hz)).mpr h0
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, u, hu⟩)
      · obtain ⟨v, _, hv⟩ := (hh₂_iff z (Metric.ball_subset_ball hε_le2 hz)).mpr h0
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, v, hv⟩)
  · -- Unique intersection on `B(z₀, ε)`.
    intro z hz h01 h02
    obtain ⟨u, hu, huEq⟩ := (hh₁_iff z (Metric.ball_subset_ball hε_le1 hz)).mpr h01
    obtain ⟨v, hv, hvEq⟩ := (hh₂_iff z (Metric.ball_subset_ball hε_le2 hz)).mpr h02
    have hneq_uv : (i, u) ≠ (j, v) := by
      intro hEq_uv
      have hij : i = j := congrArg Prod.fst hEq_uv
      subst j
      have huv : u = v := congrArg Prod.snd hEq_uv
      subst v
      have hxy : x ≠ y := fun h => hne (congrArg (Prod.mk i) h)
      have hsep : r_sep = dist x.1 y.1 / 2 := by dsimp [r_sep]; simp [hxy]
      have h1 : dist u.1 x.1 < dist x.1 y.1 / 2 := lt_of_lt_of_le hu (hsep ▸ hr₁_le)
      have h2 : dist u.1 y.1 < dist x.1 y.1 / 2 := lt_of_lt_of_le hv (hsep ▸ hr₂_le)
      have htri := dist_triangle x.1 u.1 y.1
      rw [dist_comm x.1 u.1] at htri
      linarith
    have hz_good : Φ z ∉ Bad := (hε₃_sub (Metric.ball_subset_ball hε_le3 hz)).2
    have hΦeq : Φ z = Φ z₀ := by
      by_contra hneΦ
      apply hz_good; right
      exact ⟨(u, v), ⟨hneq_uv, huEq.trans hvEq.symm, huEq.symm ▸ hneΦ⟩, huEq⟩
    exact hΦ_inj ((Metric.ball_subset_ball hε_le1).trans hε₁_sub <| hz) hz₀ hΦeq
  · -- Transversality: `ker (fderiv h₁ z₀) ∩ ker (fderiv h₂ z₀) = {0}`.
    intro v hv1 hv2
    have htr := a4_doublePoint_transverse Q.S hne (hEqx.symm.trans hEqy)
    have hEq_core : discCoreMap4D (Q.S.F' i) x.1 = discCoreMap4D (Q.S.F' j) y.1 :=
      (discCoreMap4D_eq_core (Q.S.F' i) x).trans
        ((hEqx.symm.trans hEqy).trans (discCoreMap4D_eq_core (Q.S.F' j) y).symm)
    have hEqΦ : Φ z₀ = discCoreMap4D (Q.S.F' i) x.1 :=
      hEqx.trans (discCoreMap4D_eq_core (Q.S.F' i) x).symm
    exact a4_transverse_submersions_ker_disjoint hΦ_bij hEq_core hEqΦ htr hh₁_ker hh₂_ker hv1 hv2
  · intro v hv
    obtain ⟨c, hc_d, hc0, hc_ev⟩ := hh₁_crv v hv
    have hc_ball : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball z₀ ε :=
      hc_d.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hc0 ▸ Metric.mem_ball_self hε_pos))
    exact ⟨c, hc_d, hc0, hc_ev.and hc_ball |>.mono fun t ht => ⟨ht.2, ht.1.2⟩⟩
  · intro v hv
    obtain ⟨c, hc_d, hc0, hc_ev⟩ := hh₂_crv v hv
    have hc_ball : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball z₀ ε :=
      hc_d.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hc0 ▸ Metric.mem_ball_self hε_pos))
    exact ⟨c, hc_d, hc0, hc_ev.and hc_ball |>.mono fun t ht => ⟨ht.2, ht.1.2⟩⟩
  · intro δ hδ
    obtain ⟨z, _, hne', hdist, hh⟩ := hh₁_seq (min ε δ) (lt_min hε_pos hδ)
    exact ⟨z, Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _)), hne',
      lt_of_lt_of_le hdist (min_le_right _ _), hh⟩
  · intro δ hδ
    obtain ⟨z, _, hne', hdist, hh⟩ := hh₂_seq (min ε δ) (lt_min hε_pos hδ)
    exact ⟨z, Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _)), hne',
      lt_of_lt_of_le hdist (min_le_right _ _), hh⟩

/-- Step 5: Every double point of `Q.S.F'` inside `(Q.C.collarTubes k)` with `q3Gauge w < 1`
must have normal coordinate `w = 0`. -/
private lemma a4_doublePoint_normal_eq_zero
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ)
    (θ : BoundaryS1) {w : Euc 3} (hw : Outer.q3Gauge w < 1)
    {i j : ι} {x y : ClosedD2} (hne : (i, x) ≠ (j, y))
    (hEqx : (Q.C.collarTubes k).map (θ, ⟨w, lt_of_lt_of_le hw (by norm_num)⟩) = (Q.S.F' i).core x)
    (hEqy : (Q.C.collarTubes k).map (θ, ⟨w, lt_of_lt_of_le hw (by norm_num)⟩) = (Q.S.F' j).core y) :
    w = 0 := by
  let z₀ : Euc4 := a4ZOfSW 0 w
  have hz₀_box : z₀ ∈ a4TubeBox := by
    refine ⟨by simp [z₀, a4ZOfSW]; positivity, ?_⟩
    rwa [a4WOfZ_a4ZOfSW]
  have hΦz₀ : Q.collarExt k (a4TubeParam θ z₀) =
      (Q.C.collarTubes k).map (θ, ⟨w, lt_of_lt_of_le hw (by norm_num)⟩) := by
    have h := (a4_collarExt_eq_collarTube Q k θ (by rw [a4WOfZ_a4ZOfSW 0 w]; exact hw.le)).2
    rw [h]
    congr 1
    apply Prod.ext
    · exact a4RotS1_zero θ
    · exact Subtype.ext (a4WOfZ_a4ZOfSW 0 w)
  obtain ⟨ε, h₁, h₂, hε_pos, hε_box, hh₁_sm, hh₂_sm, _, _, _, _, _, _, hObs_iff, huniq,
      hker_disj, _, _, _, _, hh₁_seq, hh₂_seq⟩ :=
    a4_exists_doublePoint_local_submersions Q k θ hz₀_box hne (hΦz₀.trans hEqx) (hΦz₀.trans hEqy)
  have htan : ∀ (ha hb : Euc4 → Euc 2),
      ContDiffOn ℝ 1 ha (Metric.ball z₀ ε) → ContDiffOn ℝ 1 hb (Metric.ball z₀ ε) →
      (∀ z ∈ Metric.ball z₀ ε, Q.collarExt k (a4TubeParam θ z) ∈ stage3WhitneyObstacle P Q.S.F' ↔
        ha z = 0 ∨ hb z = 0) →
      (∀ z ∈ Metric.ball z₀ ε, ha z = 0 → hb z = 0 → z = z₀) →
      (∀ δ > 0, ∃ z ∈ Metric.ball z₀ ε, z ≠ z₀ ∧ dist z z₀ < δ ∧ ha z = 0) →
      fderiv ℝ ha z₀ (a4ZOfSW 0 w) = 0 := by
    intro ha hb hha_sm hhb_sm hObs' huniq' hseq'
    have hpt : ∀ n : ℕ, ∃ z ∈ Metric.ball z₀ ε, z ≠ z₀ ∧ dist z z₀ < 1 / ((n : ℝ) + 1) ∧ ha z = 0 :=
      fun n => hseq' (1 / ((n : ℝ) + 1)) (by positivity)
    choose zn hzn_ball hzn_ne hzn_dist hzn_ha using hpt
    have hderiv_at_zn : ∀ n : ℕ, fderiv ℝ ha (zn n) (a4ZOfSW 0 (a4WOfZ (zn n))) = 0 := by
      intro n
      have hhb_ne : hb (zn n) ≠ 0 := fun h0 => hzn_ne n (huniq' (zn n) (hzn_ball n) (hzn_ha n) h0)
      let ray (t : ℝ) : Euc4 := a4ZOfSW (zn n 0) (t • a4WOfZ (zn n))
      have hray_cont : Continuous ray := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun m => ?_)
        fin_cases m
        · exact continuous_const
        · exact continuous_id.mul continuous_const
        · exact continuous_id.mul continuous_const
        · exact continuous_id.mul continuous_const
      have hray_one : ray 1 = zn n := by
        dsimp [ray]; rw [one_smul]; exact a4ZOfSW_a4WOfZ (zn n)
      let V_hb : Set Euc4 := Metric.ball z₀ ε ∩ hb ⁻¹' {0}ᶜ
      have hV_hb_open : IsOpen V_hb :=
        hhb_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isClosed_singleton.isOpen_compl
      have h1_mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) ∩ ray ⁻¹' V_hb :=
        ⟨Set.mem_Ioi.mpr zero_lt_one, by rw [Set.mem_preimage, hray_one]; exact ⟨hzn_ball n, hhb_ne⟩⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioi.inter (hV_hb_open.preimage hray_cont)) 1 h1_mem
      have hray_ha_zero : ∀ t ∈ Set.Icc (1 - δ / 2) 1, ha (ray t) = 0 := by
        intro t ht
        have ht_ball : t ∈ Metric.ball (1 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have ht_prop := hδ_sub ht_ball
        have ht_pos : 0 < t := ht_prop.1
        have hray_mem : ray t ∈ Metric.ball z₀ ε := ht_prop.2.1
        have hray_hb : hb (ray t) ≠ 0 := ht_prop.2.2
        have hray_box : ray t ∈ a4TubeBox := hε_box hray_mem
        have hzn_box : zn n ∈ a4TubeBox := hε_box (hzn_ball n)
        have hzn_obs : Q.collarExt k (a4TubeParam θ (zn n)) ∈ stage3WhitneyObstacle P Q.S.F' :=
          (hObs' (zn n) (hzn_ball n)).mpr (Or.inl (hzn_ha n))
        have hray_obs : Q.collarExt k (a4TubeParam θ (ray t)) ∈ stage3WhitneyObstacle P Q.S.F' := by
          by_contra hnot
          have h1 := (a4_collarExt_eq_collarTube Q k θ hray_box.2.le).2
          have h2 := (a4_collarExt_eq_collarTube Q k θ hzn_box.2.le).2
          rw [h1] at hnot
          have ha_ge : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht.2
          have hsmul : t⁻¹ • a4WOfZ (ray t) = a4WOfZ (zn n) := by
            dsimp [ray]; rw [a4WOfZ_a4ZOfSW, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
          have hp_lt : Outer.q3Gauge (t⁻¹ • a4WOfZ (ray t)) < 1 + 1 / 64 := by
            rw [hsmul]; exact lt_of_lt_of_le hzn_box.2 (by norm_num)
          have hpushed := Q.C.ray k
            (a4RotS1 θ (ray t 0), ⟨a4WOfZ (ray t), lt_of_lt_of_le hray_box.2 (by norm_num)⟩)
            t⁻¹ ha_ge hp_lt hnot
          have hray0 : ray t 0 = zn n 0 := rfl
          have heq_pt : ((a4RotS1 θ (ray t 0), ⟨t⁻¹ • a4WOfZ (ray t), hp_lt⟩) :
                BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) =
              (a4RotS1 θ (zn n 0), ⟨a4WOfZ (zn n), lt_of_lt_of_le hzn_box.2 (by norm_num)⟩) :=
            Prod.ext (by rw [hray0]) (Subtype.ext hsmul)
          rw [heq_pt, ← h2] at hpushed
          exact hpushed hzn_obs
        exact ((hObs' (ray t) hray_mem).mp hray_obs).resolve_right hray_hb
      have hray_deriv : HasDerivAt ray (a4ZOfSW 0 (a4WOfZ (zn n))) 1 := by
        have hpi : HasDerivAt (fun t : ℝ => fun m : Fin 4 =>
            ![zn n 0, t * zn n 1, t * zn n 2, t * zn n 3] m)
            (fun m : Fin 4 => ![(0 : ℝ), zn n 1, zn n 2, zn n 3] m) 1 := by
          refine hasDerivAt_pi.mpr fun m => ?_
          fin_cases m
          · exact hasDerivAt_const 1 (zn n 0)
          · simpa using (hasDerivAt_id (1 : ℝ)).mul_const (zn n 1)
          · simpa using (hasDerivAt_id (1 : ℝ)).mul_const (zn n 2)
          · simpa using (hasDerivAt_id (1 : ℝ)).mul_const (zn n 3)
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 1 hpi
      have hha_diff : DifferentiableAt ℝ ha (zn n) :=
        (hha_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (hzn_ball n))).differentiableAt (by simp)
      have hcomp_deriv : HasDerivWithinAt (ha ∘ ray)
          (fderiv ℝ ha (zn n) (a4ZOfSW 0 (a4WOfZ (zn n)))) (Set.Icc (1 - δ / 2) 1) 1 := by
        have hha_diff' : HasFDerivAt ha (fderiv ℝ ha (zn n)) (ray 1) := by
          rw [hray_one]; exact hha_diff.hasFDerivAt
        exact (hha_diff'.comp_hasDerivAt 1 hray_deriv).hasDerivWithinAt
      have hzero_deriv : HasDerivWithinAt (ha ∘ ray) 0 (Set.Icc (1 - δ / 2) 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Icc (1 - δ / 2) 1) (0 : Euc 2)).congr
          (fun t ht => hray_ha_zero t ht) (hray_ha_zero 1 ⟨by linarith, le_rfl⟩)
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (1 - δ / 2) 1) 1 :=
        uniqueDiffOn_Icc (by linarith) 1 (Set.right_mem_Icc.mpr (by linarith))
      rw [← hcomp_deriv.derivWithin hud, hzero_deriv.derivWithin hud]
    have hzn_tendsto : Tendsto zn atTop (𝓝 z₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => lt_trans (hzn_dist n) (lt_of_le_of_lt ?_ hN)⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hvec_tendsto : Tendsto (fun n => a4ZOfSW 0 (a4WOfZ (zn n))) atTop (𝓝 (a4ZOfSW 0 w)) := by
      have hcont : Continuous (fun z : Euc4 => a4ZOfSW 0 (a4WOfZ z)) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun m => ?_)
        fin_cases m
        · exact continuous_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous
      have heq : a4ZOfSW 0 (a4WOfZ z₀) = a4ZOfSW 0 w := by rw [a4WOfZ_a4ZOfSW]
      rw [← heq]
      exact (hcont.tendsto z₀).comp hzn_tendsto
    have hfd_cont : ContinuousAt (fderiv ℝ ha) z₀ :=
      (hha_sm.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
    have heval_tendsto : Tendsto (fun n => fderiv ℝ ha (zn n) (a4ZOfSW 0 (a4WOfZ (zn n))))
        atTop (𝓝 (fderiv ℝ ha z₀ (a4ZOfSW 0 w))) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc4) (F := Euc 2)).continuous.continuousAt.tendsto.comp
        ((hfd_cont.tendsto.comp hzn_tendsto).prodMk_nhds hvec_tendsto)
    have heval_zero : Tendsto (fun n => fderiv ℝ ha (zn n) (a4ZOfSW 0 (a4WOfZ (zn n))))
        atTop (𝓝 0) := by
      simp_rw [hderiv_at_zn]; exact tendsto_const_nhds
    exact tendsto_nhds_unique heval_tendsto heval_zero
  have hv1 := htan h₁ h₂ hh₁_sm hh₂_sm hObs_iff huniq hh₁_seq
  have hv2 := htan h₂ h₁ hh₂_sm hh₁_sm
    (fun z hz => (hObs_iff z hz).trans Or.comm)
    (fun z hz h2 h1 => huniq z hz h1 h2) hh₂_seq
  have hv0 : a4ZOfSW 0 w = 0 := hker_disj (a4ZOfSW 0 w) hv1 hv2
  ext m
  fin_cases m
  · simpa [a4ZOfSW] using congrArg (fun v : Euc4 => v 1) hv0
  · simpa [a4ZOfSW] using congrArg (fun v : Euc4 => v 2) hv0
  · simpa [a4ZOfSW] using congrArg (fun v : Euc4 => v 3) hv0

/-! ## Section 4: Local Crossing Structure at `w = 0` and Circle Ownership -/

/-- The set of all double points of `Q.S.F'` inside `Set.range (Q.S.outerCollar k).collarMap` is finite. -/
private lemma a4_finite_doublePoints_in_collar
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (k : S.κ) :
    ({p ∈ Set.range (S.outerCollar k).collarMap |
      ∃ (i j : ι) (x y : ClosedD2), (i, x) ≠ (j, y) ∧
        (S.F' i).core x = p ∧ (S.F' j).core y = p}).Finite := by
  have : CompactSpace outerCollarAnnulus := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hC_cpt : IsCompact (Set.range (S.outerCollar k).collarMap) :=
    isCompact_range (S.outerCollar k).isEmbedding.continuous
  let J : Set ι := {i | (Set.range (S.F' i).core ∩ Set.range (S.outerCollar k).collarMap).Nonempty}
  have hJ_fin : J.Finite :=
    (S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left).finite_nonempty_inter_compact hC_cpt
  let Dpair (i j : ι) : Set M :=
    (fun xy : ClosedD2 × ClosedD2 => (S.F' i).core xy.1) ''
      {xy : ClosedD2 × ClosedD2 | (i, xy.1) ≠ (j, xy.2) ∧ (S.F' i).core xy.1 = (S.F' j).core xy.2}
  have hDpair_fin (i j : ι) : (Dpair i j).Finite := by
    apply Set.Finite.image
    by_cases hij : i = j
    · subst j
      exact (S.FF_self_balanced i).1.subset fun xy hxy =>
        ⟨fun h => hxy.1 (congrArg (Prod.mk i) h), hxy.2⟩
    · exact (S.FF_ne_balanced i j hij).1.subset fun xy hxy => hxy.2
  refine ((hJ_fin.prod hJ_fin).biUnion fun ij _ => hDpair_fin ij.1 ij.2).subset ?_
  rintro p ⟨hpC, i, j, x, y, hne, hx, hy⟩
  have hiJ : i ∈ J := ⟨p, ⟨x, hx⟩, hpC⟩
  have hjJ : j ∈ J := ⟨p, ⟨y, hy⟩, hpC⟩
  exact Set.mem_biUnion (show (i, j) ∈ J ×ˢ J from ⟨hiJ, hjJ⟩) ⟨(x, y), ⟨hne, hx.trans hy.symm⟩, hx⟩

/-- Every point on the center circle `γ_k(θ) = (Q.C.collarTubes k).map (θ, 0)` lies in some disc core. -/
private lemma a4_center_circle_mem_core
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) (θ : BoundaryS1) :
    ∃ i : ι, (Q.C.collarTubes k).map (θ, a4ZeroQ3) ∈
      Set.range (Q.S.F' i).core := by
  have hObs := Q.C.center k (θ, a4ZeroQ3) rfl
  have hcol : (Q.C.collarTubes k).map (θ, a4ZeroQ3) ∈
      Set.range (Q.S.outerCollar k).collarMap := by
    have h0 : Outer.q3Gauge (0 : Euc 3) ≤ 1 := by rw [Outer.q3Gauge_zero]; norm_num
    obtain ⟨p, hp1, hp2⟩ := a4_collarAnnulus_of_q3Gauge_le_one θ h0
    exact ⟨p, (a4_collarTube_agrees_collarMap (Q.C.collarTubes k) θ h0 p hp1 hp2).symm⟩
  rcases hObs with (hK | hBdy) | hC
  · exact False.elim (Set.disjoint_left.mp (Q.S.outerCollar k).disjoint_K hcol hK)
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hBdy
    exact False.elim (Set.disjoint_left.mp (Q.S.outerCollar_avoid_bdy k l) hcol hl)
  · exact Set.mem_iUnion.mp hC

/-- Local crossing package for the branch with `fderiv h_cross 0 e₀ ≠ 0` at a double point on `w = 0`. -/
private lemma a4_local_crossing_of_dir_ne_zero
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) (θ : BoundaryS1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_box : Metric.ball (0 : Euc4) ε ⊆ a4TubeBox)
    {h_stay h_cross : Euc4 → Euc 2}
    (hstay_sm : ContDiffOn ℝ 1 h_stay (Metric.ball (0 : Euc4) ε))
    (hcross_sm : ContDiffOn ℝ 1 h_cross (Metric.ball (0 : Euc4) ε))
    (hcross0 : h_cross 0 = 0)
    (hObs_iff : ∀ z ∈ Metric.ball (0 : Euc4) ε,
      Q.collarExt k (a4TubeParam θ z) ∈ stage3WhitneyObstacle P Q.S.F' ↔
        h_stay z = 0 ∨ h_cross z = 0)
    (huniq : ∀ z ∈ Metric.ball (0 : Euc4) ε, h_stay z = 0 → h_cross z = 0 → z = 0)
    (hne_dir : fderiv ℝ h_cross 0 (mkEuc4 1 0 0 0) ≠ 0) :
    ∃ δ > 0, δ ≤ ε ∧
      (∀ s : ℝ, |s| < δ → h_stay (s • mkEuc4 1 0 0 0) = 0) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) δ, h_cross z = 0 →
        z 0 = 0 ∧ fderiv ℝ h_cross 0 z = 0) := by
  let e₀ : Euc4 := mkEuc4 1 0 0 0
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [e₀]
  have hcross_diff : DifferentiableAt ℝ h_cross 0 :=
    (hcross_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))).differentiableAt (by simp)
  have hline_deriv : HasDerivAt (fun s : ℝ => h_cross (s • e₀)) (fderiv ℝ h_cross 0 e₀) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have hfd0 : HasFDerivAt h_cross (fderiv ℝ h_cross 0) ((0 : ℝ) • e₀) := by
      rw [zero_smul]; exact hcross_diff.hasFDerivAt
    exact hfd0.comp_hasDerivAt 0 h1
  have hslope := hline_deriv.tendsto_slope_zero
  have hne_nhds : {v : Euc 2 | v ≠ 0} ∈ 𝓝 (fderiv ℝ h_cross 0 e₀) :=
    isClosed_singleton.isOpen_compl.mem_nhds hne_dir
  have hev := hslope.eventually hne_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := min ε δ₁
  have hδ_pos : 0 < δ := lt_min hε_pos hδ₁_pos
  have hcross_ne_axis : ∀ s : ℝ, |s| < δ → s ≠ 0 → h_cross (s • e₀) ≠ 0 := by
    intro s hs hne0 h0
    have hs_mem : s ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact lt_of_lt_of_le hs (min_le_right _ _)
    have hne_sl : s⁻¹ • (h_cross (s • e₀) - h_cross 0) ≠ 0 := by
      simpa [slope_def_module] using hδ₁_prop ⟨hs_mem, hne0⟩
    apply hne_sl
    rw [h0, hcross0, sub_zero, smul_zero]
  have hstay_axis : ∀ s : ℝ, |s| < δ → h_stay (s • e₀) = 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      -- `0` is on both branches; check via `hObs_iff`? Wait: we know `h_stay 0 = 0` OR check!
      -- Actually `h_stay (s • e₀) = 0` for all `0 < |s| < δ`, so by continuity `h_stay 0 = 0`!
      have hcont : ContinuousAt (fun t : ℝ => h_stay (t • e₀)) 0 := by
        have h1 : ContinuousAt h_stay ((0 : ℝ) • e₀) := by
          rw [zero_smul]
          exact hstay_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
        have hmul : Continuous (fun t : ℝ => t • e₀) := continuous_id.smul continuous_const
        exact h1.comp (f := fun t : ℝ => t • e₀) (x := (0 : ℝ)) hmul.continuousAt
      have hseq : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < min δ (1 / ((n : ℝ) + 1)) :=
        fun n => ⟨min δ (1 / ((n : ℝ) + 1)) / 2, half_pos (lt_min hδ_pos (by positivity)),
          half_lt_self (lt_min hδ_pos (by positivity))⟩
      choose tn htn_pos htn_lt using hseq
      have htn_zero : ∀ n, h_stay (tn n • e₀) = 0 := fun n => by
        have hts : |tn n| < δ := by
          rw [abs_of_pos (htn_pos n)]; exact lt_of_lt_of_le (htn_lt n) (min_le_left _ _)
        have hball : tn n • e₀ ∈ Metric.ball (0 : Euc4) ε := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
          exact lt_of_lt_of_le hts (min_le_left _ _)
        have hbox := hε_box hball
        have hw0 : a4WOfZ (tn n • e₀) = 0 := by ext m; fin_cases m <;> simp [a4WOfZ, e₀]
        have hObs : Q.collarExt k (a4TubeParam θ (tn n • e₀)) ∈ stage3WhitneyObstacle P Q.S.F' := by
          rw [(a4_collarExt_eq_collarTube Q k θ hbox.2.le).2]
          exact Q.C.center k _ hw0
        exact ((hObs_iff _ hball).mp hObs).resolve_right (hcross_ne_axis (tn n) hts (htn_pos n).ne')
      have htn_tend : Tendsto tn atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (htn_pos n)]
        exact lt_trans (lt_of_lt_of_le (htn_lt n) (min_le_right _ _))
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)
      have ht1 := hcont.tendsto.comp htn_tend
      have ht2 : Tendsto (fun n => h_stay (tn n • e₀)) atTop (𝓝 0) := by
        simp_rw [htn_zero]; exact tendsto_const_nhds
      simpa using tendsto_nhds_unique ht1 ht2
    · have hball : s • e₀ ∈ Metric.ball (0 : Euc4) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        exact lt_of_lt_of_le hs (min_le_left _ _)
      have hbox := hε_box hball
      have hw0 : a4WOfZ (s • e₀) = 0 := by ext m; fin_cases m <;> simp [a4WOfZ, e₀]
      have hObs : Q.collarExt k (a4TubeParam θ (s • e₀)) ∈ stage3WhitneyObstacle P Q.S.F' := by
        rw [(a4_collarExt_eq_collarTube Q k θ hbox.2.le).2]
        exact Q.C.center k _ hw0
      exact ((hObs_iff _ hball).mp hObs).resolve_right (hcross_ne_axis s hs hs0)
  refine ⟨δ, hδ_pos, min_le_left _ _, hstay_axis, ?_⟩
  intro z hz hcz
  have hz_norm : ‖z‖ < δ := mem_ball_zero_iff.mp hz
  have hz0_lt : |z 0| < δ := by
    have hle : |z 0| ≤ ‖z‖ := by
      have hsq := EuclideanSpace.norm_sq_eq z
      rw [Fin.sum_univ_four] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_abs (z 0), abs_nonneg (z 0), norm_nonneg z, sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    exact lt_of_le_of_lt hle hz_norm
  by_cases hw0 : a4WOfZ z = 0
  · have hze : z = z 0 • e₀ := by
      ext m; fin_cases m
      · simp [e₀]
      · simpa [a4WOfZ, e₀] using congrArg (fun v : Euc 3 => v 0) hw0
      · simpa [a4WOfZ, e₀] using congrArg (fun v : Euc 3 => v 1) hw0
      · simpa [a4WOfZ, e₀] using congrArg (fun v : Euc 3 => v 2) hw0
    have hz0_eq : z 0 = 0 := by
      by_contra hne0
      exact hcross_ne_axis (z 0) hz0_lt hne0 (hze ▸ hcz)
    have hz_eq0 : z = 0 := by rw [hze, hz0_eq, zero_smul]
    exact ⟨hz0_eq, by rw [hz_eq0, map_zero]⟩
  · -- Ray `t ↦ (z 0, t • w)` stays in `B(0, δ) ⊆ B(0, ε)` and hits `{h_cross = 0}` for all `t ∈ (0, 1]`.
    let ray (t : ℝ) : Euc4 := a4ZOfSW (z 0) (t • a4WOfZ z)
    have hray_cont : Continuous ray := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun m => ?_)
      fin_cases m
      · exact continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
    have hray_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ray t ∈ Metric.ball (0 : Euc4) ε := by
      intro t ht
      rw [mem_ball_zero_iff]
      have hsq : ‖ray t‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        change ‖z 0‖ ^ 2 + ‖t * z 1‖ ^ 2 + ‖t * z 2‖ ^ 2 + ‖t * z 3‖ ^ 2 ≤
          ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2
        simp only [Real.norm_eq_abs, sq_abs]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
      have hle : ‖ray t‖ ≤ ‖z‖ := by nlinarith [norm_nonneg (ray t), norm_nonneg z]
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hz_norm (min_le_left _ _))
    have hray_obs : ∀ t ∈ Set.Ioc (0 : ℝ) 1, h_stay (ray t) = 0 ∨ h_cross (ray t) = 0 := by
      intro t ht
      have hrt_ball := hray_ball t ⟨ht.1.le, ht.2⟩
      have hrt_box := hε_box hrt_ball
      have hz_box := hε_box (Metric.ball_subset_ball (min_le_left _ _) hz)
      have hz_obs : Q.collarExt k (a4TubeParam θ z) ∈ stage3WhitneyObstacle P Q.S.F' :=
        (hObs_iff z (Metric.ball_subset_ball (min_le_left _ _) hz)).mpr (Or.inr hcz)
      refine (hObs_iff (ray t) hrt_ball).mp ?_
      by_contra hnot
      have h1 := (a4_collarExt_eq_collarTube Q k θ hrt_box.2.le).2
      have h2 := (a4_collarExt_eq_collarTube Q k θ hz_box.2.le).2
      rw [h1] at hnot
      have ha_ge : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2
      have hsmul : t⁻¹ • a4WOfZ (ray t) = a4WOfZ z := by
        dsimp [ray]; rw [a4WOfZ_a4ZOfSW, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
      have hp_lt : Outer.q3Gauge (t⁻¹ • a4WOfZ (ray t)) < 1 + 1 / 64 := by
        rw [hsmul]; exact lt_of_lt_of_le hz_box.2 (by norm_num)
      have hpushed := Q.C.ray k
        (a4RotS1 θ (ray t 0), ⟨a4WOfZ (ray t), lt_of_lt_of_le hrt_box.2 (by norm_num)⟩)
        t⁻¹ ha_ge hp_lt hnot
      have heq_pt : ((a4RotS1 θ (ray t 0), ⟨t⁻¹ • a4WOfZ (ray t), hp_lt⟩) :
            BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) =
          (a4RotS1 θ (z 0), ⟨a4WOfZ z, lt_of_lt_of_le hz_box.2 (by norm_num)⟩) :=
        Prod.ext rfl (Subtype.ext hsmul)
      rw [heq_pt, ← h2] at hpushed
      exact hpushed hz_obs
    have hray_ne0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ray t ≠ 0 := by
      intro t ht h0
      apply hw0
      have hw_eq : t • a4WOfZ z = 0 := by
        have h := congrArg a4WOfZ h0
        rw [show a4WOfZ (ray t) = t • a4WOfZ z from a4WOfZ_a4ZOfSW _ _] at h
        exact h.trans (by ext m; fin_cases m <;> rfl)
      exact (smul_eq_zero.mp hw_eq).resolve_left ht.1.ne'
    -- Partition `Ioc 0 1` into two closed disjoint subsets via `h_cross ∘ ray = 0` vs `h_stay ∘ ray = 0`.
    let S_c : Set (Set.Ioc (0 : ℝ) 1) := {t | h_cross (ray t.1) = 0}
    let S_s : Set (Set.Ioc (0 : ℝ) 1) := {t | h_stay (ray t.1) = 0}
    have hSc_cl : IsClosed S_c := by
      have hcont : Continuous (fun t : Set.Ioc (0 : ℝ) 1 => h_cross (ray t.1)) :=
        hcross_sm.continuousOn.comp_continuous (hray_cont.comp continuous_subtype_val)
          (fun t => hray_ball t.1 ⟨t.2.1.le, t.2.2⟩)
      exact isClosed_singleton.preimage hcont
    have hSs_cl : IsClosed S_s := by
      have hcont : Continuous (fun t : Set.Ioc (0 : ℝ) 1 => h_stay (ray t.1)) :=
        hstay_sm.continuousOn.comp_continuous (hray_cont.comp continuous_subtype_val)
          (fun t => hray_ball t.1 ⟨t.2.1.le, t.2.2⟩)
      exact isClosed_singleton.preimage hcont
    have hSc_compl : S_cᶜ = S_s := by
      ext t
      constructor
      · intro hnt; exact (hray_obs t.1 t.2).resolve_right hnt
      · intro hs hc; exact hray_ne0 t.1 t.2 (huniq (ray t.1) (hray_ball t.1 ⟨t.2.1.le, t.2.2⟩) hs hc)
    have hSc_open : IsOpen S_c := by rw [← isClosed_compl_iff, hSc_compl]; exact hSs_cl
    have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
    have hSc_ne : S_c.Nonempty := ⟨⟨1, zero_lt_one, le_rfl⟩, by
      show h_cross (ray 1) = 0
      dsimp [ray]; rw [one_smul, a4ZOfSW_a4WOfZ]; exact hcz⟩
    have hSc_univ : S_c = Set.univ := IsClopen.eq_univ ⟨hSc_cl, hSc_open⟩ hSc_ne
    have hray_cross : ∀ t ∈ Set.Ioc (0 : ℝ) 1, h_cross (ray t) = 0 := fun t ht => by
      have hmem : (⟨t, ht⟩ : Set.Ioc (0 : ℝ) 1) ∈ S_c := by rw [hSc_univ]; trivial
      exact hmem
    -- Pass to `t → 0⁺` to get `h_cross (z 0 • e₀) = 0`, hence `z 0 = 0`.
    have hray0_cross : h_cross (ray 0) = 0 := by
      have hcont : ContinuousAt (fun t : ℝ => h_cross (ray t)) 0 :=
        (hcross_sm.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (hray_ball 0 ⟨le_rfl, zero_le_one⟩))).comp hray_cont.continuousAt
      have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
      have h1 : Tendsto (fun n : ℕ => h_cross (ray (1 / ((n : ℝ) + 1)))) atTop (𝓝 (h_cross (ray 0))) :=
        hcont.tendsto.comp hseq
      have h2 : (fun n : ℕ => h_cross (ray (1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
        funext n
        exact hray_cross _ ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hray0_eq : ray 0 = z 0 • e₀ := by
      ext m; fin_cases m <;> simp [ray, a4ZOfSW, e₀]
    have hz0_eq : z 0 = 0 := by
      by_contra hne0
      exact hcross_ne_axis (z 0) hz0_lt hne0 (hray0_eq ▸ hray0_cross)
    refine ⟨hz0_eq, ?_⟩
    -- Now `ray t = t • z` satisfies `h_cross (t • z) = 0` on `Icc 0 1`; differentiate at `0`.
    have hray_smul : ∀ t : ℝ, ray t = t • z := fun t => by
      ext m; fin_cases m
      · simp [ray, a4ZOfSW, hz0_eq]
      · simp [ray, a4ZOfSW, a4WOfZ]
      · simp [ray, a4ZOfSW, a4WOfZ]
      · simp [ray, a4ZOfSW, a4WOfZ]
    have hray_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, h_cross (t • z) = 0 := fun t ht => by
      rw [← hray_smul t]
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact hray0_cross
      · exact hray_cross t ⟨hpos, ht.2⟩
    have hcomp_deriv : HasDerivWithinAt (fun t : ℝ => h_cross (t • z))
        (fderiv ℝ h_cross 0 z) (Set.Icc (0 : ℝ) 1) 0 := by
      have hline : HasDerivAt (fun t : ℝ => t • z) z 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
      have hfd0 : HasFDerivAt h_cross (fderiv ℝ h_cross 0) ((0 : ℝ) • z) := by
        rw [zero_smul]; exact hcross_diff.hasFDerivAt
      exact (hfd0.comp_hasDerivAt 0 hline).hasDerivWithinAt
    have hzero_deriv : HasDerivWithinAt (fun t : ℝ => h_cross (t • z)) 0 (Set.Icc (0 : ℝ) 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) 1) (0 : Euc 2)).congr
        (fun t ht => hray_all t ht) (hray_all 0 ⟨le_rfl, zero_le_one⟩)
    have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one)
    rw [← hcomp_deriv.derivWithin hud, hzero_deriv.derivWithin hud]

/-- Step 6a: At a double point on `w = 0`, one of the two branches contains the center circle locally
on both sides while the other branch is locally contained in `{z 0 = 0}` with tangent plane in `{z 0 = 0}`. -/
private lemma a4_doublePoint_on_circle_local
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) (θ : BoundaryS1)
    {i j : ι} {x y : ClosedD2} (hne : (i, x) ≠ (j, y))
    (hEqx : (Q.C.collarTubes k).map (θ, a4ZeroQ3) = (Q.S.F' i).core x)
    (hEqy : (Q.C.collarTubes k).map (θ, a4ZeroQ3) = (Q.S.F' j).core y) :
    (∃ (δ : ℝ) (h_cross : Euc4 → Euc 2),
        0 < δ ∧ Metric.ball (0 : Euc4) δ ⊆ a4TubeBox ∧
        ContDiffOn ℝ 1 h_cross (Metric.ball (0 : Euc4) δ) ∧
        Function.Surjective (fderiv ℝ h_cross 0) ∧
        (∀ s : ℝ, |s| < δ →
          (Q.C.collarTubes k).map (a4RotS1 θ s, a4ZeroQ3) ∈
            Set.range (Q.S.F' i).core) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) δ, i ≠ j →
          Q.collarExt k (a4TubeParam θ z) ∈ Set.range (Q.S.F' j).core → h_cross z = 0) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) δ, h_cross z = 0 →
          z 0 = 0 ∧ fderiv ℝ h_cross 0 z = 0) ∧
        (∀ v : Euc4, fderiv ℝ h_cross 0 v = 0 → v 0 = 0)) ∨
    (∃ (δ : ℝ) (h_cross : Euc4 → Euc 2),
        0 < δ ∧ Metric.ball (0 : Euc4) δ ⊆ a4TubeBox ∧
        ContDiffOn ℝ 1 h_cross (Metric.ball (0 : Euc4) δ) ∧
        Function.Surjective (fderiv ℝ h_cross 0) ∧
        (∀ s : ℝ, |s| < δ →
          (Q.C.collarTubes k).map (a4RotS1 θ s, a4ZeroQ3) ∈
            Set.range (Q.S.F' j).core) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) δ, i ≠ j →
          Q.collarExt k (a4TubeParam θ z) ∈ Set.range (Q.S.F' i).core → h_cross z = 0) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) δ, h_cross z = 0 →
          z 0 = 0 ∧ fderiv ℝ h_cross 0 z = 0) ∧
        (∀ v : Euc4, fderiv ℝ h_cross 0 v = 0 → v 0 = 0)) := by
  have hz₀_box : (0 : Euc4) ∈ a4TubeBox := by
    refine ⟨by simp; positivity, ?_⟩
    have hw0 : a4WOfZ (0 : Euc4) = 0 := by ext m; fin_cases m <;> rfl
    rw [hw0, Outer.q3Gauge_zero]; exact zero_lt_one
  have hΦ0 : Q.collarExt k (a4TubeParam θ 0) =
      (Q.C.collarTubes k).map (θ, a4ZeroQ3) := by
    have hw0 : a4WOfZ (0 : Euc4) = 0 := by ext m; fin_cases m <;> rfl
    have h := (a4_collarExt_eq_collarTube Q k θ (by rw [hw0, Outer.q3Gauge_zero]; norm_num)).2
    rw [h]
    congr 1
    apply Prod.ext
    · exact a4RotS1_zero θ
    · exact Subtype.ext hw0
  obtain ⟨ε, h₁, h₂, hε_pos, hε_box, hh₁_sm, hh₂_sm, hh₁_0, hh₂_0, hh₁_core, hh₂_core,
      hh₁_of_core, hh₂_of_core, hObs_iff, huniq, hker_disj, hh₁_surj, hh₂_surj,
      hh₁_crv, hh₂_crv, _, _⟩ :=
    a4_exists_doublePoint_local_submersions Q k θ hz₀_box hne (hΦ0.trans hEqx) (hΦ0.trans hEqy)
  let e₀ : Euc4 := mkEuc4 1 0 0 0
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [e₀]
  have hcenter_mem : ∀ s : ℝ, |s| < ε → h₁ (s • e₀) = 0 ∨ h₂ (s • e₀) = 0 := by
    intro s hs
    have hs_ball : s • e₀ ∈ Metric.ball (0 : Euc4) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]; exact hs
    have hs_box := hε_box hs_ball
    have hw0 : a4WOfZ (s • e₀) = 0 := by ext m; fin_cases m <;> simp [a4WOfZ, e₀]
    have hObs : Q.collarExt k (a4TubeParam θ (s • e₀)) ∈ stage3WhitneyObstacle P Q.S.F' := by
      rw [(a4_collarExt_eq_collarTube Q k θ hs_box.2.le).2]
      exact Q.C.center k _ hw0
    exact (hObs_iff (s • e₀) hs_ball).mp hObs
  have hdir_zero : fderiv ℝ h₁ 0 e₀ = 0 ∨ fderiv ℝ h₂ 0 e₀ = 0 := by
    have hinf : ({n : ℕ | h₁ ((1 / ((n : ℝ) + 1)) • e₀) = 0}).Infinite ∨
        ({n : ℕ | h₂ ((1 / ((n : ℝ) + 1)) • e₀) = 0}).Infinite := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos
      have htail : (Set.Ici N).Infinite := Set.Ici_infinite N
      have hsub : Set.Ici N ⊆ {n : ℕ | h₁ ((1 / ((n : ℝ) + 1)) • e₀) = 0} ∪
          {n : ℕ | h₂ ((1 / ((n : ℝ) + 1)) • e₀) = 0} := by
        intro n hn
        have hlt : |(1 : ℝ) / ((n : ℝ) + 1)| < ε := by
          rw [abs_of_pos (by positivity)]
          exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
        exact hcenter_mem _ hlt
      exact Set.infinite_union.mp (htail.mono hsub)
    have hlim : ∀ (ha : Euc4 → Euc 2), ContDiffOn ℝ 1 ha (Metric.ball 0 ε) → ha 0 = 0 →
        ({n : ℕ | ha ((1 / ((n : ℝ) + 1)) • e₀) = 0}).Infinite → fderiv ℝ ha 0 e₀ = 0 := by
      intro ha hha_sm hha0 hS_inf
      have hdiff : DifferentiableAt ℝ ha 0 :=
        (hha_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => ha (t • e₀)) (fderiv ℝ ha 0 e₀) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • e₀) e₀ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
        have hfd0 : HasFDerivAt ha (fderiv ℝ ha 0) ((0 : ℝ) • e₀) := by
          rw [zero_smul]; exact hdiff.hasFDerivAt
        exact hfd0.comp_hasDerivAt 0 h1
      have hslope := hline.tendsto_slope_zero_right
      have hex : ∀ N : ℕ, ∃ n > N, ha ((1 / ((n : ℝ) + 1)) • e₀) = 0 := fun N => by
        obtain ⟨n, hnS, hgt⟩ := hS_inf.exists_gt N
        exact ⟨n, hgt, hnS⟩
      choose next hnext_gt hnext_mem using hex
      let φ : ℕ → ℕ := fun m => next^[m + 1] 0
      have hφ_mem : ∀ m : ℕ, ha ((1 / (((φ m : ℕ) : ℝ) + 1)) • e₀) = 0 := fun m => by
        dsimp [φ]
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
        exact hnext_mem (next^[m] 0)
      have hgt : ∀ m : ℕ, m ≤ φ m := fun m => by
        induction m with
        | zero => exact Nat.zero_le _
        | succ k ih =>
            dsimp [φ] at ih ⊢
            rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
            exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hnext_gt (next^[k + 1] 0)))
      have hφ_tend : Tendsto (fun m : ℕ => (1 : ℝ) / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun m => Set.mem_Ioi.mpr (by positivity))
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
        refine ⟨M, fun m hm => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hm.trans (hgt m)) 1)) hM
      have h1 : Tendsto (fun m : ℕ => ((1 : ℝ) / (((φ m : ℕ) : ℝ) + 1))⁻¹ •
          (ha ((1 / (((φ m : ℕ) : ℝ) + 1)) • e₀) - ha 0)) atTop (𝓝 (fderiv ℝ ha 0 e₀)) := by
        simpa [Function.comp_def, slope_def_module] using hslope.comp hφ_tend
      have h2 : (fun m : ℕ => ((1 : ℝ) / (((φ m : ℕ) : ℝ) + 1))⁻¹ •
          (ha ((1 / (((φ m : ℕ) : ℝ) + 1)) • e₀) - ha 0)) = fun _ => (0 : Euc 2) := by
        funext m; rw [hφ_mem m, hha0, sub_zero, smul_zero]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    rcases hinf with h | h
    · exact Or.inl (hlim h₁ hh₁_sm hh₁_0 h)
    · exact Or.inr (hlim h₂ hh₂_sm hh₂_0 h)
  have he₀_ne0 : e₀ ≠ 0 := fun h => by
    have := congrArg (fun v : Euc4 => v 0) h
    simp [e₀] at this
  have hker_v0 : ∀ {δ : ℝ} {hc : Euc4 → Euc 2}, 0 < δ →
      (∀ z ∈ Metric.ball (0 : Euc4) δ, hc z = 0 → z 0 = 0) →
      (∀ v : Euc4, fderiv ℝ hc 0 v = 0 →
        ∃ c : ℝ → Euc4, HasDerivAt c v 0 ∧ c 0 = 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball (0 : Euc4) ε ∧ hc (c t) = 0) →
      ∀ v : Euc4, fderiv ℝ hc 0 v = 0 → v 0 = 0 := by
    intro δ hc hδ hzero hcrv v hv
    obtain ⟨c, hcd, hc0, hcev⟩ := hcrv v hv
    have hc_ball : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.ball (0 : Euc4) δ :=
      hcd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hc0 ▸ Metric.mem_ball_self hδ))
    have hproj_zero : (fun t => (c t) 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) :=
      (hcev.and hc_ball).mono fun t ht => hzero (c t) ht.2 ht.1.2
    have hd1 : HasDerivAt (fun t => (c t) 0) (v 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0 hcd
    have hd2 : HasDerivAt (fun t => (c t) 0) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hproj_zero
    exact hd1.unique hd2
  rcases hdir_zero with h1_zero | h2_zero
  · have h2_ne : fderiv ℝ h₂ 0 e₀ ≠ 0 := fun h2_zero => he₀_ne0 (hker_disj e₀ h1_zero h2_zero)
    obtain ⟨δ, hδ_pos, hδ_le, hstay_ax, hcross_prop⟩ :=
      a4_local_crossing_of_dir_ne_zero Q k θ hε_pos hε_box hh₁_sm hh₂_sm hh₂_0 hObs_iff huniq h2_ne
    left
    refine ⟨δ, h₂, hδ_pos, (Metric.ball_subset_ball hδ_le).trans hε_box,
      hh₂_sm.mono (Metric.ball_subset_ball hδ_le), hh₂_surj, ?_, ?_, hcross_prop,
      hker_v0 hδ_pos (fun z hz h0 => (hcross_prop z hz h0).1) hh₂_crv⟩
    · intro s hs
      have hs_ball : s • e₀ ∈ Metric.ball (0 : Euc4) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        exact lt_of_lt_of_le hs hδ_le
      have hcore := hh₁_core (s • e₀) hs_ball (hstay_ax s hs)
      have hw0 : a4WOfZ (s • e₀) = 0 := by ext m; fin_cases m <;> simp [a4WOfZ, e₀]
      have htube := (a4_collarExt_eq_collarTube Q k θ (by rw [hw0, Outer.q3Gauge_zero]; norm_num)).2
      have hs0 : (s • e₀) 0 = s := by simp [e₀]
      have heq_t : Q.collarExt k (a4TubeParam θ (s • e₀)) =
          (Q.C.collarTubes k).map (a4RotS1 θ s, a4ZeroQ3) := by
        rw [htube]; congr 1; apply Prod.ext
        · rw [hs0]
        · exact Subtype.ext hw0
      rwa [← heq_t]
    · intro z hz hij hmem
      exact hh₂_of_core z (Metric.ball_subset_ball hδ_le hz) hij hmem
  · have h1_ne : fderiv ℝ h₁ 0 e₀ ≠ 0 := fun h1_zero => he₀_ne0 (hker_disj e₀ h1_zero h2_zero)
    obtain ⟨δ, hδ_pos, hδ_le, hstay_ax, hcross_prop⟩ :=
      a4_local_crossing_of_dir_ne_zero Q k θ hε_pos hε_box hh₂_sm hh₁_sm hh₁_0
        (fun z hz => (hObs_iff z hz).trans Or.comm) (fun z hz h2 h1 => huniq z hz h1 h2) h1_ne
    right
    refine ⟨δ, h₁, hδ_pos, (Metric.ball_subset_ball hδ_le).trans hε_box,
      hh₁_sm.mono (Metric.ball_subset_ball hδ_le), hh₁_surj, ?_, ?_, hcross_prop,
      hker_v0 hδ_pos (fun z hz h0 => (hcross_prop z hz h0).1) hh₁_crv⟩
    · intro s hs
      have hs_ball : s • e₀ ∈ Metric.ball (0 : Euc4) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        exact lt_of_lt_of_le hs hδ_le
      have hcore := hh₂_core (s • e₀) hs_ball (hstay_ax s hs)
      have hw0 : a4WOfZ (s • e₀) = 0 := by ext m; fin_cases m <;> simp [a4WOfZ, e₀]
      have htube := (a4_collarExt_eq_collarTube Q k θ (by rw [hw0, Outer.q3Gauge_zero]; norm_num)).2
      have hs0 : (s • e₀) 0 = s := by simp [e₀]
      have heq_t : Q.collarExt k (a4TubeParam θ (s • e₀)) =
          (Q.C.collarTubes k).map (a4RotS1 θ s, a4ZeroQ3) := by
        rw [htube]; congr 1; apply Prod.ext
        · rw [hs0]
        · exact Subtype.ext hw0
      rwa [← heq_t]
    · intro z hz hij hmem
      exact hh₁_of_core z (Metric.ball_subset_ball hδ_le hz) hij hmem

/-- Step 6b: The entire center circle `γ_k(S¹)` lies on a SINGLE disc core `Set.range (Q.S.F' i_circle).core`. -/
private lemma a4_circle_single_owner
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ) :
    ∃ i_circle : ι, ∀ θ : BoundaryS1,
      (Q.C.collarTubes k).map (θ, a4ZeroQ3) ∈
        Set.range (Q.S.F' i_circle).core := by
  classical
  let γ : BoundaryS1 → M := fun θ => (Q.C.collarTubes k).map (θ, a4ZeroQ3)
  have hγ_cont : Continuous γ :=
    (Q.C.collarTubes k).isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hγ_inj : Function.Injective γ := fun θ₁ θ₂ hEq =>
    congrArg Prod.fst ((Q.C.collarTubes k).isOpenEmbedding.injective hEq)
  have hγ_col : ∀ θ, γ θ ∈ Set.range (Q.S.outerCollar k).collarMap := fun θ => by
    have h0 : Outer.q3Gauge (0 : Euc 3) ≤ 1 := by rw [Outer.q3Gauge_zero]; norm_num
    obtain ⟨p, hp1, hp2⟩ := a4_collarAnnulus_of_q3Gauge_le_one θ h0
    exact ⟨p, (a4_collarTube_agrees_collarMap (Q.C.collarTubes k) θ h0 p hp1 hp2).symm⟩
  -- Finite set of double-point angles on `S¹`.
  let D_M : Set M := {p ∈ Set.range (Q.S.outerCollar k).collarMap |
    ∃ (i j : ι) (x y : ClosedD2), (i, x) ≠ (j, y) ∧ (Q.S.F' i).core x = p ∧ (Q.S.F' j).core y = p}
  have hDM_fin : D_M.Finite := a4_finite_doublePoints_in_collar Q.S k
  let D_θ : Set BoundaryS1 := γ ⁻¹' D_M
  have hDθ_fin : D_θ.Finite := hDM_fin.preimage hγ_inj.injOn
  -- Every `θ` has a locally staying owner `i` such that `γ '' U ⊆ range (F' i).core` on a nhd `U` of `θ`.
  have hlocal_owner : ∀ θ : BoundaryS1, ∃ (i : ι) (U : Set BoundaryS1),
      U ∈ 𝓝 θ ∧ ∀ θ' ∈ U, γ θ' ∈ Set.range (Q.S.F' i).core := by
    intro θ
    by_cases hD : θ ∈ D_θ
    · obtain ⟨_, i, j, x, y, hne, hx, hy⟩ := hD
      rcases a4_doublePoint_on_circle_local Q k θ hne hx.symm hy.symm with
        ⟨δ, _, hδ_pos, _, _, _, hstay, _, _, _⟩ | ⟨δ, _, hδ_pos, _, _, _, hstay, _, _, _⟩
      · refine ⟨i, a4RotS1 θ '' Metric.ball (0 : ℝ) δ, a4RotS1_image_nhds θ hδ_pos, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact hstay s (by simpa [mem_ball_zero_iff] using hs)
      · refine ⟨j, a4RotS1 θ '' Metric.ball (0 : ℝ) δ, a4RotS1_image_nhds θ hδ_pos, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact hstay s (by simpa [mem_ball_zero_iff] using hs)
    · obtain ⟨i, hi⟩ := a4_center_circle_mem_core Q k θ
      let rest : Set M := ⋃ (l : {l : ι // l ≠ i}), Set.range (Q.S.F' l.1).core
      have hrest_cl : IsClosed rest :=
        ((Q.S.FG'_lf.subset fun l => (Q.S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
          Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (Q.S.F' l.1).core.continuous).isClosed
      have hmiss : γ θ ∉ rest := by
        intro hmem
        obtain ⟨⟨l, hli⟩, y, hy⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨x, hx⟩ := hi
        apply hD
        exact ⟨hγ_col θ, i, l, x, y, fun h => hli (congrArg Prod.fst h).symm, hx, hy⟩
      refine ⟨i, γ ⁻¹' restᶜ, (hrest_cl.isOpen_compl.preimage hγ_cont).mem_nhds hmiss, fun θ' hθ' => ?_⟩
      obtain ⟨l, hl⟩ := a4_center_circle_mem_core Q k θ'
      by_cases hli : l = i
      · rwa [← hli]
      · exact False.elim (hθ' (Set.mem_iUnion.mpr ⟨⟨l, hli⟩, hl⟩))
  choose owner U_own hU_nhds hU_core using hlocal_owner
  -- Show `IsLocallyConstant owner`!
  have hloc_const : IsLocallyConstant owner := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    -- `D_θ \ {θ}` is finite hence closed and avoids `θ`.
    have hother_cl : IsClosed (D_θ \ {θ}) := (hDθ_fin.sdiff).isClosed
    have hV_nhds : U_own θ ∩ (D_θ \ {θ})ᶜ ∈ 𝓝 θ :=
      Filter.inter_mem (hU_nhds θ) (hother_cl.isOpen_compl.mem_nhds (fun h => h.2 rfl))
    filter_upwards [hV_nhds] with θ' ⟨hθ'U, hθ'notD⟩
    by_cases heq : θ' = θ
    · rw [heq]
    · have hnotD : θ' ∉ D_θ := fun h => hθ'notD ⟨h, heq⟩
      have h1 : γ θ' ∈ Set.range (Q.S.F' (owner θ)).core := hU_core θ θ' hθ'U
      have h2 : γ θ' ∈ Set.range (Q.S.F' (owner θ')).core :=
        hU_core θ' θ' (mem_of_mem_nhds (hU_nhds θ'))
      by_contra hne
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h2
      exact hnotD ⟨hγ_col θ', owner θ, owner θ', x, y, fun h => hne (congrArg Prod.fst h).symm, hx, hy⟩
  have : PreconnectedSpace BoundaryS1 := a4_preconnectedSpace_boundaryS1
  refine ⟨owner a4ThetaTop, fun θ => ?_⟩
  have heq : owner θ = owner a4ThetaTop := hloc_const.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  rw [← heq]
  exact hU_core θ θ (mem_of_mem_nhds (hU_nhds θ))

/-! ## Section 5: Flat 2-Plane Characterization & Main Structural Obstruction -/

/-- No double point of `Q.S.F'` lies in `(Q.C.collarTubes k).map (θ, w)` with `0 < q3Gauge w < 1`. -/
private lemma a4_no_doublePoint_off_center
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ)
    (θ : BoundaryS1) {w : Euc 3} (hw_lt : Outer.q3Gauge w < 1) (hw_ne : w ≠ 0)
    {i j : ι} {x y : ClosedD2} (hne : (i, x) ≠ (j, y))
    (hEqx : (Q.C.collarTubes k).map (θ, ⟨w, lt_of_lt_of_le hw_lt (by norm_num)⟩) = (Q.S.F' i).core x)
    (hEqy : (Q.C.collarTubes k).map (θ, ⟨w, lt_of_lt_of_le hw_lt (by norm_num)⟩) = (Q.S.F' j).core y) :
    False :=
  hw_ne (a4_doublePoint_normal_eq_zero Q k θ hw_lt hne hEqx hEqy)

/-- Along any nonzero ray `(θ, t • w)` with `q3Gauge w < 1`, if `(θ, w)` hits `(Q.S.F' i_cross).core`
then the entire ray `(θ, t • w)` (`t ∈ [0, 1]`) stays on `(Q.S.F' i_cross).core`. -/
private lemma a4_ray_stays_on_sheet
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) (k : Q.S.κ)
    (i_cross : ι) (θ : BoundaryS1) {w : Euc 3} (hw_lt : Outer.q3Gauge w < 1) (hw_ne : w ≠ 0)
    (hmem : (Q.C.collarTubes k).map (θ, ⟨w, lt_of_lt_of_le hw_lt (by norm_num)⟩) ∈
      Set.range (Q.S.F' i_cross).core) :
    ∀ t : ℝ, ∀ ht : t ∈ Set.Icc (0 : ℝ) 1,
      (Q.C.collarTubes k).map (θ, ⟨t • w, by
        change Outer.q3Gauge (t • w) < 1 + 1 / 64
        rw [q3Gauge_smul_nonneg ht.1]
        have : t * Outer.q3Gauge w ≤ 1 * Outer.q3Gauge w :=
          mul_le_mul_of_nonneg_right ht.2 (Outer.q3Gauge_nonneg w)
        linarith⟩) ∈ Set.range (Q.S.F' i_cross).core := by
  let f : Set.Icc (0 : ℝ) 1 → M := fun t =>
    (Q.C.collarTubes k).map (θ, ⟨t.1 • w, by
      change Outer.q3Gauge (t.1 • w) < 1 + 1 / 64
      rw [q3Gauge_smul_nonneg t.2.1]
      have : t.1 * Outer.q3Gauge w ≤ 1 * Outer.q3Gauge w :=
        mul_le_mul_of_nonneg_right t.2.2 (Outer.q3Gauge_nonneg w)
      linarith⟩)
  have hf_cont : Continuous f := by
    refine (Q.C.collarTubes k).isOpenEmbedding.continuous.comp ?_
    refine continuous_const.prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.smul continuous_const
  let rest : Set M := ⋃ (l : {l : ι // l ≠ i_cross}), Set.range (Q.S.F' l.1).core
  have hrest_cl : IsClosed rest :=
    ((Q.S.FG'_lf.subset fun l => (Q.S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (Q.S.F' l.1).core.continuous).isClosed
  have hself_cl : IsClosed (Set.range (Q.S.F' i_cross).core) :=
    (isCompact_range (Q.S.F' i_cross).core.continuous).isClosed
  -- Restrict to `Ioc 0 1`.
  let g : Set.Ioc (0 : ℝ) 1 → M := fun t => f ⟨t.1, t.2.1.le, t.2.2⟩
  have hg_cont : Continuous g := hf_cont.comp (continuous_subtype_val.subtype_mk _)
  have hg_cover : ∀ t : Set.Ioc (0 : ℝ) 1, g t ∈ Set.range (Q.S.F' i_cross).core ∨ g t ∈ rest := by
    intro t
    have htw_lt : Outer.q3Gauge (t.1 • w) < 1 := by
      rw [q3Gauge_smul_nonneg t.2.1.le]
      have : t.1 * Outer.q3Gauge w ≤ 1 * Outer.q3Gauge w :=
        mul_le_mul_of_nonneg_right t.2.2 (Outer.q3Gauge_nonneg w)
      linarith
    have hgt_obs : g t ∈ stage3WhitneyObstacle P Q.S.F' := by
      by_contra hnot
      have ha_ge : 1 ≤ t.1⁻¹ := (one_le_inv₀ t.2.1).mpr t.2.2
      have hsmul : t.1⁻¹ • (t.1 • w) = w := by rw [smul_smul, inv_mul_cancel₀ t.2.1.ne', one_smul]
      have hp_lt : Outer.q3Gauge (t.1⁻¹ • (t.1 • w)) < 1 + 1 / 64 := by
        rw [hsmul]; exact lt_of_lt_of_le hw_lt (by norm_num)
      have hpushed := Q.C.ray k (θ, ⟨t.1 • w, lt_of_lt_of_le htw_lt (by norm_num)⟩)
        t.1⁻¹ ha_ge hp_lt hnot
      have heq : ((θ, ⟨t.1⁻¹ • (t.1 • w), hp_lt⟩) : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) =
          (θ, ⟨w, lt_of_lt_of_le hw_lt (by norm_num)⟩) :=
        Prod.ext rfl (Subtype.ext hsmul)
      rw [heq] at hpushed
      exact hpushed (Or.inr (Set.mem_iUnion.mpr ⟨i_cross, hmem⟩))
    have hgt_col : g t ∈ Set.range (Q.S.outerCollar k).collarMap := by
      obtain ⟨p, hp1, hp2⟩ := a4_collarAnnulus_of_q3Gauge_le_one θ htw_lt.le
      exact ⟨p, (a4_collarTube_agrees_collarMap (Q.C.collarTubes k) θ htw_lt.le p hp1 hp2).symm⟩
    rcases hgt_obs with (hK | hBdy) | hC
    · exact False.elim (Set.disjoint_left.mp (Q.S.outerCollar k).disjoint_K hgt_col hK)
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hBdy
      exact False.elim (Set.disjoint_left.mp (Q.S.outerCollar_avoid_bdy k l) hgt_col hl)
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hC
      by_cases hli : l = i_cross
      · left; rwa [← hli]
      · right; exact Set.mem_iUnion.mpr ⟨⟨l, hli⟩, hl⟩
  have hg_disj : ∀ t : Set.Ioc (0 : ℝ) 1, g t ∈ Set.range (Q.S.F' i_cross).core → g t ∉ rest := by
    intro t ⟨x, hx⟩ hrest
    obtain ⟨⟨l, hli⟩, y, hy⟩ := Set.mem_iUnion.mp hrest
    have htw_lt : Outer.q3Gauge (t.1 • w) < 1 := by
      rw [q3Gauge_smul_nonneg t.2.1.le]
      have : t.1 * Outer.q3Gauge w ≤ 1 * Outer.q3Gauge w :=
        mul_le_mul_of_nonneg_right t.2.2 (Outer.q3Gauge_nonneg w)
      linarith
    have htw_ne : t.1 • w ≠ 0 := smul_ne_zero t.2.1.ne' hw_ne
    exact a4_no_doublePoint_off_center Q k θ htw_lt htw_ne
      (fun h => hli (congrArg Prod.fst h).symm) hx.symm hy.symm
  let S_i : Set (Set.Ioc (0 : ℝ) 1) := g ⁻¹' Set.range (Q.S.F' i_cross).core
  let S_r : Set (Set.Ioc (0 : ℝ) 1) := g ⁻¹' rest
  have hSi_cl : IsClosed S_i := hself_cl.preimage hg_cont
  have hSr_cl : IsClosed S_r := hrest_cl.preimage hg_cont
  have hcompl : S_iᶜ = S_r := by
    ext t; constructor
    · intro h; exact (hg_cover t).resolve_left h
    · intro hr hi; exact hg_disj t hi hr
  have hSi_open : IsOpen S_i := by rw [← isClosed_compl_iff, hcompl]; exact hSr_cl
  have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  have hSi_ne : S_i.Nonempty := ⟨⟨1, zero_lt_one, le_rfl⟩, by
    change (Q.C.collarTubes k).map (θ, ⟨(1 : ℝ) • w, _⟩) ∈ Set.range (Q.S.F' i_cross).core
    simpa [one_smul] using hmem⟩
  have hSi_univ : S_i = Set.univ := IsClopen.eq_univ ⟨hSi_cl, hSi_open⟩ hSi_ne
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · -- Limit `t → 0⁺` by closedness of `Set.range (Q.S.F' i_cross).core`.
    have hseq : Tendsto (fun n : ℕ => (⟨(1 : ℝ) / ((n : ℝ) + 1),
        by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ : Set.Icc (0 : ℝ) 1))
        atTop (𝓝 ⟨0, le_rfl, zero_le_one⟩) := by
      rw [tendsto_subtype_rng]
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => ?_⟩
      change dist ((1 : ℝ) / ((n : ℝ) + 1)) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
    have hlim := (hf_cont.tendsto ⟨0, le_rfl, zero_le_one⟩).comp hseq
    refine hself_cl.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hmem_n : (⟨(1 : ℝ) / ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩ : Set.Ioc (0 : ℝ) 1) ∈ S_i := by
      rw [hSi_univ]; trivial
    exact hmem_n
  · have hmem_t : (⟨t, hpos, ht.2⟩ : Set.Ioc (0 : ℝ) 1) ∈ S_i := by
      rw [hSi_univ]; trivial
    exact hmem_t

/-- **Main Structural Obstruction**:
Every `Q : P1APreparedStage3Output η_fill P` forces all distinct disc cores `(Q.S.F' i).core`
and `(Q.S.F' j).core` (`i ≠ j`) to be completely disjoint. -/
theorem preparedStage3Output_disjoint_distinct_disc_cores
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (Q : P1APreparedStage3Output η_fill P) {i₀ i₁ : ι} (hneq : i₀ ≠ i₁) :
    Disjoint (Set.range (Q.S.F' i₀).core) (Set.range (Q.S.F' i₁).core) := by
  classical
  rw [Set.disjoint_left]
  rintro p ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩
  -- Step 1: Locate `k : Q.S.κ` via `Q.C.charts.collisions_covered`.
  let p₀_h : StandardHandle := (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  let p₁_h : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hhit_fr : (Q.S.F' i₀).framing p₀_h = (Q.S.F' i₁).framing p₁_h := hx₀.trans hx₁.symm
  have hcov := Q.C.charts.collisions_covered i₀ i₁ p₀_h p₁_h (fun h => hneq (congrArg Prod.fst h)) hhit_fr
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov
  change (Q.S.F' i₀).core x₀ ∈ Set.range (Q.S.outerCollarTwistedChart k) at hk
  rw [hx₀] at hk
  -- Step 2: Map `p` into `(Q.C.collarTubes k)` with `q3Gauge w < 1`, then prove `w = 0`.
  obtain ⟨θ_p, w_p, hw_p_lt, hw_p_eq⟩ := a4_twistedRange_to_collarTube Q.S k (Q.C.collarTubes k) hk
  have hw_p_zero : w_p = 0 :=
    a4_doublePoint_normal_eq_zero Q k θ_p hw_p_lt (fun h => hneq (congrArg Prod.fst h))
      (hw_p_eq.trans hx₀.symm) (hw_p_eq.trans hx₁.symm)
  subst hw_p_zero
  -- Step 3: Entire center circle `γ_k(S¹)` lies on a single disc core `i_circle`.
  obtain ⟨i_circle, hcircle⟩ := a4_circle_single_owner Q k
  -- Step 4: If `Q.S.movingDisc k ≠ i_circle`, immediately contradicted at `θ_top = (0, 1)`.
  by_cases hmov : Q.S.movingDisc k = i_circle
  · -- Pick `i_cross ∈ {i₀, i₁}` with `i_cross ≠ i_circle`.
    have hpick : ∃ (i_cross : ι) (x_c x_r : ClosedD2),
        i_circle ≠ i_cross ∧
        (Q.C.collarTubes k).map (θ_p, a4ZeroQ3) = (Q.S.F' i_circle).core x_c ∧
        (Q.C.collarTubes k).map (θ_p, a4ZeroQ3) = (Q.S.F' i_cross).core x_r := by
      by_cases h0 : i₀ = i_circle
      · subst h0
        exact ⟨i₁, x₀, x₁, hneq, hw_p_eq.trans hx₀.symm, hw_p_eq.trans hx₁.symm⟩
      · by_cases h1 : i₁ = i_circle
        · subst h1
          exact ⟨i₀, x₁, x₀, hneq.symm, hw_p_eq.trans hx₁.symm, hw_p_eq.trans hx₀.symm⟩
        · obtain ⟨xc, hxc⟩ := hcircle θ_p
          exact ⟨i₀, xc, x₀, Ne.symm h0, hxc.symm, hw_p_eq.trans hx₀.symm⟩
    obtain ⟨i_cross, x_c, x_r, hic_ne, hEq_c, hEq_r⟩ := hpick
    have hmov_ne_cross : Q.S.movingDisc k ≠ i_cross := hmov.symm ▸ hic_ne
    -- Finite set of double-point angles on `S¹`.
    let γ : BoundaryS1 → M := fun θ => (Q.C.collarTubes k).map (θ, a4ZeroQ3)
    have hγ_inj : Function.Injective γ := fun θ₁ θ₂ hEq =>
      congrArg Prod.fst ((Q.C.collarTubes k).isOpenEmbedding.injective hEq)
    have hγ_col : ∀ θ, γ θ ∈ Set.range (Q.S.outerCollar k).collarMap := fun θ => by
      have h0 : Outer.q3Gauge (0 : Euc 3) ≤ 1 := by rw [Outer.q3Gauge_zero]; norm_num
      obtain ⟨q, hq1, hq2⟩ := a4_collarAnnulus_of_q3Gauge_le_one θ h0
      exact ⟨q, (a4_collarTube_agrees_collarMap (Q.C.collarTubes k) θ h0 q hq1 hq2).symm⟩
    let D_M : Set M := {q ∈ Set.range (Q.S.outerCollar k).collarMap |
      ∃ (i j : ι) (x y : ClosedD2), (i, x) ≠ (j, y) ∧ (Q.S.F' i).core x = q ∧ (Q.S.F' j).core y = q}
    let D_θ : Set BoundaryS1 := γ ⁻¹' D_M
    have hDθ_fin : D_θ.Finite := (a4_finite_doublePoints_in_collar Q.S k).preimage hγ_inj.injOn
    -- Choose `s_rad ∈ (0, π/2)` isolating `θ_p` from `D_θ \ {θ_p}`.
    have hother_cl : IsClosed (D_θ \ {θ_p}) := (hDθ_fin.sdiff).isClosed
    obtain ⟨s_rad0, hs_rad0_pos, hs_rad0_sub⟩ := Metric.isOpen_iff.mp
      (hother_cl.isOpen_compl.preimage (a4RotS1_continuous θ_p)) 0
      (by rw [Set.mem_preimage, a4RotS1_zero]; exact fun h => h.2 rfl)
    let s_rad : ℝ := min s_rad0 (Real.pi / 2)
    have hs_rad_pos : 0 < s_rad := lt_min hs_rad0_pos (by positivity)
    have hs_rad_isol : ∀ s : ℝ, |s| < s_rad → s ≠ 0 → a4RotS1 θ_p s ∉ D_θ := by
      intro s hs hne0 hD
      have hs0 : s ∈ Metric.ball (0 : ℝ) s_rad0 := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact lt_of_lt_of_le hs (min_le_left _ _)
      have hne_θ : a4RotS1 θ_p s ≠ θ_p := by
        intro hEq
        have hs_ioo : s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))
        have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by positivity⟩
        exact hne0 (a4RotS1_injOn θ_p hs_ioo h0_ioo (hEq.trans (a4RotS1_zero θ_p).symm))
      exact hs_rad0_sub hs0 ⟨hD, hne_θ⟩
    -- Step 5: Apply `a4_doublePoint_on_circle_local` at `θ_p`; `i_cross` MUST be the crossing branch!
    have hloc := a4_doublePoint_on_circle_local Q k θ_p (fun h => hic_ne (congrArg Prod.fst h)) hEq_c hEq_r
    have hcross_data : ∃ (δ : ℝ) (h_cross : Euc4 → Euc 2),
        0 < δ ∧ Metric.ball (0 : Euc4) δ ⊆ a4TubeBox ∧
        ContDiffOn ℝ 1 h_cross (Metric.ball (0 : Euc4) δ) ∧
        Function.Surjective (fderiv ℝ h_cross 0) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) δ,
          Q.collarExt k (a4TubeParam θ_p z) ∈ Set.range (Q.S.F' i_cross).core → h_cross z = 0) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) δ, h_cross z = 0 →
          z 0 = 0 ∧ fderiv ℝ h_cross 0 z = 0) ∧
        (∀ v : Euc4, fderiv ℝ h_cross 0 v = 0 → v 0 = 0) := by
      rcases hloc with ⟨δ, hc, hδ, hbox, hsm, hsurj, _, hof, hprop, hv0⟩ |
          ⟨δ, _, hδ, _, _, _, hstay_r, _, _, _⟩
      · exact ⟨δ, hc, hδ, hbox, hsm, hsurj, fun z hz hm => hof z hz hic_ne hm, hprop, hv0⟩
      · exfalso
        let s_test : ℝ := min δ s_rad / 2
        have hs_pos : 0 < s_test := half_pos (lt_min hδ hs_rad_pos)
        have hs_lt_δ : |s_test| < δ := by
          rw [abs_of_pos hs_pos]; exact lt_of_lt_of_le (half_lt_self (lt_min hδ hs_rad_pos)) (min_le_left _ _)
        have hs_lt_r : |s_test| < s_rad := by
          rw [abs_of_pos hs_pos]; exact lt_of_lt_of_le (half_lt_self (lt_min hδ hs_rad_pos)) (min_le_right _ _)
        obtain ⟨u, hu⟩ := hcircle (a4RotS1 θ_p s_test)
        obtain ⟨v, hv⟩ := hstay_r s_test hs_lt_δ
        exact hs_rad_isol s_test hs_lt_r hs_pos.ne'
          ⟨hγ_col _, i_circle, i_cross, u, v, fun h => hic_ne (congrArg Prod.fst h), hu, hv⟩
    obtain ⟨δ, h_cross, hδ_pos, _, _, hsurj_c, hof_c, hprop_c, hv0_c⟩ := hcross_data
    -- Step 6: Define the 2-plane `P_sub ⊆ Euc 3` and prove `finrank ℝ P_sub = 2`.
    let inclW : Euc 3 →ₗ[ℝ] Euc4 :=
      { toFun := fun w => a4ZOfSW 0 w
        map_add' := fun u v => by ext m; fin_cases m <;> simp [a4ZOfSW]
        map_smul' := fun c u => by ext m; fin_cases m <;> simp [a4ZOfSW] }
    let Lc : Euc4 →ₗ[ℝ] Euc 2 := (fderiv ℝ h_cross 0).toLinearMap
    let P_sub : Submodule ℝ (Euc 3) := LinearMap.ker (Lc.comp inclW)
    have hfin_ker : Module.finrank ℝ (LinearMap.ker Lc) = 2 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Lc
      have hrg : LinearMap.range Lc = ⊤ := LinearMap.range_eq_top.mpr hsurj_c
      rw [hrg, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
      omega
    let equivP : P_sub ≃ₗ[ℝ] LinearMap.ker Lc :=
      { toFun := fun w => ⟨inclW w.1, w.2⟩
        invFun := fun v => ⟨a4WOfZ v.1, by
          show Lc (inclW (a4WOfZ v.1)) = 0
          have hv0 : v.1 0 = 0 := hv0_c v.1 v.2
          have heq : inclW (a4WOfZ v.1) = v.1 := by
            change a4ZOfSW 0 (a4WOfZ v.1) = v.1
            rw [← hv0]; exact a4ZOfSW_a4WOfZ v.1
          rw [heq]; exact v.2⟩
        left_inv := fun w => Subtype.ext (a4WOfZ_a4ZOfSW 0 w.1)
        right_inv := fun v => Subtype.ext (by
          change a4ZOfSW 0 (a4WOfZ v.1) = v.1
          rw [← hv0_c v.1 v.2]; exact a4ZOfSW_a4WOfZ v.1)
        map_add' := fun u v => Subtype.ext (inclW.map_add u.1 v.1)
        map_smul' := fun c u => Subtype.ext (inclW.map_smul c u.1) }
    have hfin_P : Module.finrank ℝ P_sub = 2 := by
      rw [equivP.finrank_eq, hfin_ker]
    -- Step 7: Show `E = P_sub ∩ Q3Open 1`!
    let E : Set (Euc 3) := {w : Euc 3 | ∃ hw : Outer.q3Gauge w < 1,
      (Q.C.collarTubes k).map (θ_p, ⟨w, lt_of_lt_of_le hw (by norm_num)⟩) ∈
        Set.range (Q.S.F' i_cross).core}
    have hE_sub : E ⊆ (P_sub : Set (Euc 3)) ∩ Outer.Q3Open 1 := by
      rintro w ⟨hw_lt, hw_mem⟩
      refine ⟨?_, hw_lt⟩
      by_cases hw0 : w = 0
      · rw [hw0]; exact P_sub.zero_mem
      · have hray := a4_ray_stays_on_sheet Q k i_cross θ_p hw_lt hw0 hw_mem
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let t : ℝ := min 1 (δ / (2 * ‖w‖))
        have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
        have ht_le1 : t ≤ 1 := min_le_left _ _
        have ht_mem := hray t ⟨ht_pos.le, ht_le1⟩
        let zt : Euc4 := a4ZOfSW 0 (t • w)
        have hzt_ball : zt ∈ Metric.ball (0 : Euc4) δ := by
          rw [mem_ball_zero_iff]
          have hnorm_zt : ‖zt‖ = t * ‖w‖ := by
            have hsq : ‖zt‖ ^ 2 = (t * ‖w‖) ^ 2 := by
              rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
              change ‖(0 : ℝ)‖ ^ 2 + ‖t * w 0‖ ^ 2 + ‖t * w 1‖ ^ 2 + ‖t * w 2‖ ^ 2 =
                t ^ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2)
              simp only [Real.norm_eq_abs, sq_abs]
              ring
            nlinarith [norm_nonneg zt, mul_nonneg ht_pos.le hw_pos.le]
          rw [hnorm_zt]
          calc t * ‖w‖ ≤ (δ / (2 * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le
            _ = δ / 2 := by field_simp [hw_pos.ne']
            _ < δ := half_lt_self hδ_pos
        have htw_le : Outer.q3Gauge (a4WOfZ zt) ≤ 1 := by
          rw [a4WOfZ_a4ZOfSW, q3Gauge_smul_nonneg ht_pos.le]
          have : t * Outer.q3Gauge w ≤ 1 * Outer.q3Gauge w :=
            mul_le_mul_of_nonneg_right ht_le1 (Outer.q3Gauge_nonneg w)
          linarith
        have hΦ_zt : Q.collarExt k (a4TubeParam θ_p zt) =
            (Q.C.collarTubes k).map (θ_p, ⟨t • w, by
              change Outer.q3Gauge (t • w) < 1 + 1 / 64
              rw [q3Gauge_smul_nonneg ht_pos.le]
              have : t * Outer.q3Gauge w ≤ 1 * Outer.q3Gauge w :=
                mul_le_mul_of_nonneg_right ht_le1 (Outer.q3Gauge_nonneg w)
              linarith⟩) := by
          have h := (a4_collarExt_eq_collarTube Q k θ_p htw_le).2
          rw [h]; congr 1; apply Prod.ext (a4RotS1_zero θ_p) (Subtype.ext (a4WOfZ_a4ZOfSW 0 (t • w)))
        have hhc : h_cross zt = 0 := hof_c zt hzt_ball (hΦ_zt.symm ▸ ht_mem)
        have hfd0 : fderiv ℝ h_cross 0 zt = 0 := (hprop_c zt hzt_ball hhc).2
        have hlin : t • Lc (inclW w) = 0 := by
          change t • fderiv ℝ h_cross 0 (a4ZOfSW 0 w) = 0
          rw [← map_smul]
          have heq : t • a4ZOfSW 0 w = zt := by ext m; fin_cases m <;> simp [zt, a4ZOfSW]
          rw [heq]; exact hfd0
        exact (smul_eq_zero.mp hlin).resolve_left ht_pos.ne'
    -- Any `(s, w) ∈ a4TubeBox` with `|s| < s_rad` hitting `(F' i_cross).core` has `s = 0` and `w ∈ Π`!
    have hlocal_slice : ∀ z ∈ a4TubeBox, |z 0| < s_rad →
        Q.collarExt k (a4TubeParam θ_p z) ∈ Set.range (Q.S.F' i_cross).core →
        z 0 = 0 ∧ a4WOfZ z ∈ E := by
      intro z hz hzs hmem
      have hT := (a4_collarExt_eq_collarTube Q k θ_p hz.2.le).2
      rw [hT] at hmem
      have hcenter_hit : γ (a4RotS1 θ_p (z 0)) ∈ Set.range (Q.S.F' i_cross).core := by
        by_cases hw0 : a4WOfZ z = 0
        · convert hmem using 2
          exact Prod.ext rfl (Subtype.ext hw0.symm)
        · have h0 := a4_ray_stays_on_sheet Q k i_cross (a4RotS1 θ_p (z 0)) hz.2 hw0 hmem 0 ⟨le_rfl, zero_le_one⟩
          convert h0 using 2
          exact Prod.ext rfl (Subtype.ext (zero_smul ℝ (a4WOfZ z)).symm)
      have hz0_zero : z 0 = 0 := by
        by_contra hne0
        obtain ⟨u, hu⟩ := hcircle (a4RotS1 θ_p (z 0))
        obtain ⟨v, hv⟩ := hcenter_hit
        exact hs_rad_isol (z 0) hzs hne0
          ⟨hγ_col _, i_circle, i_cross, u, v, fun h => hic_ne (congrArg Prod.fst h), hu, hv⟩
      refine ⟨hz0_zero, hz.2, ?_⟩
      simpa [hz0_zero, a4RotS1_zero] using hmem
    -- Show `E_sub := Subtype.val ⁻¹' E` is clopen and nonempty in the connected space `P_sub ∩ Q3Open 1`.
    let Dom := {w : Euc 3 // w ∈ (P_sub : Set (Euc 3)) ∩ Outer.Q3Open 1}
    have hDom_conv : Convex ℝ ((P_sub : Set (Euc 3)) ∩ Outer.Q3Open 1) :=
      P_sub.convex.inter (a4_convex_Q3Open 1)
    have : PreconnectedSpace Dom := Subtype.preconnectedSpace hDom_conv.isPreconnected
    let E_dom : Set Dom := {w : Dom | w.1 ∈ E}
    have hE_dom_ne : E_dom.Nonempty := ⟨⟨0, P_sub.zero_mem, by simp [Outer.Q3Open, Outer.q3Gauge_zero]⟩,
      ⟨by simp [Outer.q3Gauge_zero], ⟨x_r, hEq_r.symm⟩⟩⟩
    have hE_dom_cl : IsClosed E_dom := by
      let fD : Dom → M := fun w =>
        (Q.C.collarTubes k).map (θ_p, ⟨w.1, lt_of_lt_of_le (show Outer.q3Gauge w.1 < 1 from w.2.2) (by norm_num)⟩)
      have hfD_cont : Continuous fD :=
        (Q.C.collarTubes k).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk ((continuous_subtype_val.comp continuous_id).subtype_mk _))
      have heq : E_dom = fD ⁻¹' Set.range (Q.S.F' i_cross).core := by
        ext w; constructor
        · rintro ⟨_, hmem⟩; exact hmem
        · intro hmem; exact ⟨w.2.2, hmem⟩
      rw [heq]
      exact (isCompact_range (Q.S.F' i_cross).core.continuous).isClosed.preimage hfD_cont
    have hE_dom_open : IsOpen E_dom := by
      rw [isOpen_iff_mem_nhds]
      intro w₀ hw₀
      obtain ⟨hw₀_lt, y₀, hy₀⟩ := hw₀
      let z_w : Euc4 := a4ZOfSW 0 w₀.1
      have hzw_box : z_w ∈ a4TubeBox := ⟨by simp [z_w, a4ZOfSW]; positivity, by rwa [a4WOfZ_a4ZOfSW]⟩
      have hΦ_zw : Q.collarExt k (a4TubeParam θ_p z_w) = (Q.S.F' i_cross).core y₀ := by
        have h := (a4_collarExt_eq_collarTube Q k θ_p (by rw [a4WOfZ_a4ZOfSW 0 w₀.1]; exact hw₀_lt.le)).2
        rw [h]
        refine (congrArg (Q.C.collarTubes k).map (Prod.ext (a4RotS1_zero θ_p)
          (Subtype.ext (a4WOfZ_a4ZOfSW 0 w₀.1)))).trans hy₀.symm
      have hzw_col : (Q.S.F' i_cross).core y₀ ∈ Set.range (Q.S.outerCollar k).collarMap := by
        obtain ⟨q, hq1, hq2⟩ := a4_collarAnnulus_of_q3Gauge_le_one θ_p hw₀_lt.le
        exact ⟨q, (hy₀.trans (a4_collarTube_agrees_collarMap (Q.C.collarTubes k) θ_p hw₀_lt.le q hq1 hq2)).symm⟩
      have hy₀_open : (y₀ : Euc 2) ∈ OpenD2 :=
        a4_core_param_mem_openD2_of_mem_collar Q.S k i_cross y₀ hzw_col
      -- Local `C^∞` inverse `phΦ.symm` of `e ∘ Φ` at `z_w`.
      let Φ : Euc4 → M := fun z => Q.collarExt k (a4TubeParam θ_p z)
      let e := chartAt Euc4 (Φ z_w)
      have he_src : Φ z_w ∈ e.source := mem_chart_source Euc4 (Φ z_w)
      have hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ a4TubeBox :=
        (Q.collarExt_smooth k).comp (contDiff_a4TubeParam θ_p).contMDiff.contMDiffOn
          (fun z hz => (a4_collarExt_eq_collarTube Q k θ_p hz.2.le).1)
      have hΦ_cd : ContDiffAt ℝ ∞ (e ∘ Φ) z_w := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (Φ z_w) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ z_w)) he_src
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp z_w (hΦ_sm.contMDiffAt (isOpen_a4TubeBox.mem_nhds hzw_box)))
      have hΦ_bij := a4_phi_bijective_fderiv Q k θ_p hzw_box
      let LΦ : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Φ) z_w).toLinearMap hΦ_bij).toContinuousLinearEquiv
      have hΦ_fd : HasFDerivAt (e ∘ Φ) (LΦ : Euc4 →L[ℝ] Euc4) z_w := by
        have hLeq : (LΦ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Φ) z_w := ContinuousLinearMap.ext fun _ => rfl
        rw [hLeq]; exact (hΦ_cd.differentiableAt (by simp)).hasFDerivAt
      let phΦ := hΦ_cd.toOpenPartialHomeomorph (e ∘ Φ) hΦ_fd (by simp)
      have hzw_phΦ : z_w ∈ phΦ.source := hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_fd (by simp)
      have hphΦ_coe : ∀ z, phΦ z = e (Φ z) :=
        fun z => congrFun (hΦ_cd.toOpenPartialHomeomorph_coe hΦ_fd (by simp)) z
      -- `C^∞` map `ψ : Euc 2 → Euc4` given by `phΦ.symm ∘ e ∘ discCoreMap4D (F' i_cross)`.
      let α : Euc 2 → M := discCoreMap4D (Q.S.F' i_cross)
      have hα_y₀ : α y₀.1 = Φ z_w := (discCoreMap4D_eq_core (Q.S.F' i_cross) y₀).trans hΦ_zw.symm
      have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
        (Q.S.F' i_cross).contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have heα_cd : ContDiffAt ℝ ∞ (e ∘ α) y₀.1 := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (α y₀.1) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ z_w)) (hα_y₀.symm ▸ he_src)
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp y₀.1 hα_sm.contMDiffAt)
      have hphΦ_symm_cd : ContDiffAt ℝ ∞ phΦ.symm (e (Φ z_w)) := hΦ_cd.to_localInverse hΦ_fd (by simp)
      let ψ : Euc 2 → Euc4 := phΦ.symm ∘ e ∘ α
      have hψ_cd : ContDiffAt ℝ ∞ ψ y₀.1 := (hα_y₀.symm ▸ hphΦ_symm_cd).comp y₀.1 heα_cd
      have hψ_y₀ : ψ y₀.1 = z_w := by
        change phΦ.symm (e (α y₀.1)) = z_w
        rw [hα_y₀, ← hphΦ_coe z_w]
        exact phΦ.left_inv hzw_phΦ
      -- `fderiv ℝ (e ∘ α) y₀.1` is injective (from `F'_bij i_cross`).
      have hα_inj_fd : Function.Injective (fderiv ℝ (e ∘ α) y₀.1) := by
        let p_y₀ : StandardHandle := (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hbij_D := Q.S.F'_bij i_cross p_y₀
        have hD_eq : (Q.S.F' i_cross).extMap (handleToEuc4 p_y₀) = Φ z_w :=
          ((Q.S.F' i_cross).extMap_eq p_y₀).trans hΦ_zw.symm
        rw [hD_eq] at hbij_D
        let incl1 : Euc 2 →L[ℝ] Euc4 :=
          (LinearEquiv.toContinuousLinearEquiv
            { toFun := euc2ProdToEuc4
              invFun := euc4ToEuc2Prod
              left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
              right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
              map_add' := fun a b => by ext m; fin_cases m <;> rfl
              map_smul' := fun c a => by ext m; fin_cases m <;> rfl }).toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
        have hD_cd : ContDiffAt ℝ ∞ (e ∘ (Q.S.F' i_cross).extMap) (handleToEuc4 p_y₀) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e ((Q.S.F' i_cross).extMap (handleToEuc4 p_y₀)) :=
            contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ z_w)) (hD_eq.symm ▸ he_src)
          exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ (Q.S.F' i_cross).contMDiff_extMap.contMDiffAt)
        have hcomp : fderiv ℝ (e ∘ α) y₀.1 =
            (fderiv ℝ (e ∘ (Q.S.F' i_cross).extMap) (handleToEuc4 p_y₀)).comp incl1 :=
          ((hD_cd.differentiableAt (by simp)).hasFDerivAt.comp y₀.1 incl1.hasFDerivAt).fderiv
        rw [hcomp]
        intro u₁ u₂ hEq
        have h1 := hbij_D.1 hEq
        have h2 := congrArg (fun v : Euc4 => (euc4ToEuc2Prod v).1) h1
        simpa [incl1, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
      -- Find a small ball `B(y₀.1, ry) ⊆ OpenD2` where `ψ u ∈ a4TubeBox`, `|ψ u 0| < s_rad`, `Φ (ψ u) = α u`.
      let U_z' : Set Euc4 :=
        (a4TubeBox ∩ Φ ⁻¹' e.source) ∩ phΦ.source ∩ {z : Euc4 | |z 0| < s_rad}
      have hUz'_open : IsOpen U_z' :=
        ((hΦ_sm.continuousOn.isOpen_inter_preimage isOpen_a4TubeBox e.open_source).inter phΦ.open_source).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const)
      have hzw_Uz' : z_w ∈ U_z' :=
        ⟨⟨⟨hzw_box, he_src⟩, hzw_phΦ⟩, by simp [z_w, a4ZOfSW, hs_rad_pos]⟩
      have hImg_Uz'_open : IsOpen (phΦ '' U_z') := by
        have heq : phΦ '' U_z' = phΦ.target ∩ phΦ.symm ⁻¹' U_z' := by
          ext v; constructor
          · rintro ⟨z, hz, rfl⟩
            exact ⟨phΦ.map_source hz.1.2, by rwa [Set.mem_preimage, phΦ.left_inv hz.1.2]⟩
          · rintro ⟨hvT, hvU⟩
            exact ⟨phΦ.symm v, hvU, phΦ.right_inv hvT⟩
        rw [heq]
        exact phΦ.continuousOn_symm.isOpen_inter_preimage phΦ.open_target hUz'_open
      let V_u : Set (Euc 2) :=
        OpenD2 ∩ (α ⁻¹' e.source) ∩ ((e ∘ α) ⁻¹' (phΦ '' U_z'))
      have hα_esrc_open : IsOpen (OpenD2 ∩ α ⁻¹' e.source) :=
        Metric.isOpen_ball.inter (e.open_source.preimage hα_sm.continuous)
      have heα_cont : ContinuousOn (e ∘ α) (OpenD2 ∩ α ⁻¹' e.source) :=
        e.continuousOn.comp hα_sm.continuous.continuousOn Set.inter_subset_right
      have hVu_open : IsOpen V_u :=
        heα_cont.isOpen_inter_preimage hα_esrc_open hImg_Uz'_open
      have hy₀_Vu : y₀.1 ∈ V_u :=
        ⟨⟨hy₀_open, show α y₀.1 ∈ e.source by rwa [hα_y₀]⟩,
          ⟨z_w, hzw_Uz', by rw [hphΦ_coe]; change e (Φ z_w) = e (α y₀.1); rw [hα_y₀]⟩⟩
      -- For EVERY `u ∈ V_u`, `ψ u ∈ U_z'`, `Φ (ψ u) = α u ∈ range (F' i_cross).core`, so `a4WOfZ (ψ u) ∈ E ⊆ P_sub`!
      have hψ_lands : ∀ u ∈ V_u, ψ u ∈ U_z' ∧ Φ (ψ u) = α u ∧ a4WOfZ (ψ u) ∈ E := by
        intro u hu
        obtain ⟨z, hzU, hzEq⟩ := hu.2
        have hψu : ψ u = z := by
          change phΦ.symm ((e ∘ α) u) = z
          rw [← hzEq]; exact phΦ.left_inv hzU.1.2
        have hΦeq : Φ (ψ u) = α u := by
          rw [hψu]
          exact e.injOn hzU.1.1.2 hu.1.2 ((hphΦ_coe z).symm.trans hzEq)
        have hmem_core : Φ (ψ u) ∈ Set.range (Q.S.F' i_cross).core := by
          rw [hΦeq]
          let u_cl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu.1.1⟩
          exact ⟨u_cl, (discCoreMap4D_eq_core (Q.S.F' i_cross) u_cl).symm⟩
        have hslice := hlocal_slice (ψ u) (hψu ▸ hzU.1.1.1) (hψu ▸ hzU.2) hmem_core
        exact ⟨hψu ▸ hzU, hΦeq, hslice.2⟩
      -- Orthogonal projection onto `P_sub` and linear equiv `eP : P_sub ≃L[ℝ] Euc 2`!
      let projP : Euc 3 →L[ℝ] P_sub := P_sub.orthogonalProjectionOnto
      let eP : P_sub ≃L[ℝ] Euc 2 :=
        (LinearEquiv.ofFinrankEq P_sub (Euc 2) (by rw [hfin_P, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
      let Wmap : Euc4 →L[ℝ] Euc 3 :=
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4), EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)])
      have hWmap_eq : ∀ z : Euc4, Wmap z = a4WOfZ z := fun z => by ext m; fin_cases m <;> rfl
      let g : Euc 2 → Euc 2 := fun u => eP (projP (Wmap (ψ u)))
      have hg_cd : ContDiffAt ℝ ∞ g y₀.1 :=
        (eP.toContinuousLinearMap.comp (projP.comp Wmap)).contDiff.contDiffAt.comp y₀.1 hψ_cd
      -- Show `fderiv ℝ g y₀.1` is injective (hence bijective on `Euc 2`)!
      have hψ_fd_inj : Function.Injective (fderiv ℝ ψ y₀.1) := by
        have hphΦ_symm_fd : HasFDerivAt phΦ.symm (LΦ.symm : Euc4 →L[ℝ] Euc4) (e (Φ z_w)) := by
          have hdiff : DifferentiableAt ℝ phΦ.symm (e (Φ z_w)) := hphΦ_symm_cd.differentiableAt (by simp)
          have hcomp_id : (phΦ.symm ∘ (e ∘ Φ)) =ᶠ[𝓝 z_w] id := by
            filter_upwards [phΦ.open_source.mem_nhds hzw_phΦ] with z hz
            change phΦ.symm (e (Φ z)) = z
            rw [← hphΦ_coe z]; exact phΦ.left_inv hz
          have hcomp_fd : (fderiv ℝ phΦ.symm (e (Φ z_w))).comp (LΦ : Euc4 →L[ℝ] Euc4) =
              ContinuousLinearMap.id ℝ Euc4 := by
            have h1 := (hdiff.hasFDerivAt.comp z_w hΦ_fd).fderiv
            have h2 : fderiv ℝ (phΦ.symm ∘ e ∘ Φ) z_w = fderiv ℝ id z_w := hcomp_id.fderiv_eq
            rw [fderiv_id] at h2; rw [← h1, h2]
          have heq : fderiv ℝ phΦ.symm (e (Φ z_w)) = (LΦ.symm : Euc4 →L[ℝ] Euc4) := by
            apply ContinuousLinearMap.ext; intro v
            have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (LΦ.symm v)) hcomp_fd
            simpa [ContinuousLinearMap.comp_apply] using this
          rw [← heq]; exact hdiff.hasFDerivAt
        have hcomp : fderiv ℝ ψ y₀.1 = (LΦ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ α) y₀.1) :=
          ((hα_y₀.symm ▸ hphΦ_symm_fd).comp y₀.1 (heα_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hcomp]
        exact LΦ.symm.injective.comp hα_inj_fd
      have hψ_tan_in_P : ∀ v : Euc 2, (fderiv ℝ ψ y₀.1 v) 0 = 0 ∧ Wmap (fderiv ℝ ψ y₀.1 v) ∈ P_sub := by
        intro v
        have hline_ev : ∀ᶠ t in 𝓝 (0 : ℝ), y₀.1 + t • v ∈ V_u :=
          (hVu_open.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
            (by simpa using hy₀_Vu)
        have hψ_diff : DifferentiableAt ℝ ψ y₀.1 := hψ_cd.differentiableAt (by simp)
        have hcurv : HasDerivAt (fun t : ℝ => ψ (y₀.1 + t • v)) (fderiv ℝ ψ y₀.1 v) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => y₀.1 + t • v) v 0 := by
            have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
              have h := (hasDerivAt_id (0 : ℝ)).smul_const v
              rwa [one_smul] at h
            exact hd.const_add y₀.1
          have hfd0 : HasFDerivAt ψ (fderiv ℝ ψ y₀.1) (y₀.1 + (0 : ℝ) • v) := by
            rw [zero_smul, add_zero]; exact hψ_diff.hasFDerivAt
          exact hfd0.comp_hasDerivAt 0 h1
        have h0_ev : (fun t : ℝ => (ψ (y₀.1 + t • v)) 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) :=
          hline_ev.mono fun t ht => by
            have h1 := hψ_lands _ ht
            refine (hlocal_slice _ h1.1.1.1.1 h1.1.2 ?_).1
            change Φ (ψ (y₀.1 + t • v)) ∈ Set.range (Q.S.F' i_cross).core
            rw [h1.2.1]
            let u_cl : ClosedD2 := ⟨y₀.1 + t • v, Metric.ball_subset_closedBall ht.1.1⟩
            exact ⟨u_cl, (discCoreMap4D_eq_core (Q.S.F' i_cross) u_cl).symm⟩
        have hv0 : (fderiv ℝ ψ y₀.1 v) 0 = 0 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0 hcurv).unique
            ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0_ev)
        have hP_ev : (fun t : ℝ => Lc (inclW (Wmap (ψ (y₀.1 + t • v))))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : Euc 2) :=
          hline_ev.mono fun t ht => by
            have hmemP : a4WOfZ (ψ (y₀.1 + t • v)) ∈ P_sub := (hE_sub (hψ_lands _ ht).2.2).1
            change Lc (inclW (Wmap (ψ (y₀.1 + t • v)))) = 0
            rw [hWmap_eq]; exact hmemP
        let CL : Euc4 →L[ℝ] Euc 2 := (Lc.comp inclW).toContinuousLinearMap.comp Wmap
        have hCL0 : CL (fderiv ℝ ψ y₀.1 v) = 0 :=
          (CL.hasFDerivAt.comp_hasDerivAt 0 hcurv).unique
            ((hasDerivAt_const (0 : ℝ) (0 : Euc 2)).congr_of_eventuallyEq hP_ev)
        exact ⟨hv0, hCL0⟩
      have hg_bij : Function.Bijective (fderiv ℝ g y₀.1) := by
        have hg_fd : fderiv ℝ g y₀.1 =
            (eP.toContinuousLinearMap.comp (projP.comp Wmap)).comp (fderiv ℝ ψ y₀.1) :=
          ((eP.toContinuousLinearMap.comp (projP.comp Wmap)).hasFDerivAt.comp y₀.1
            (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        have hinj : Function.Injective (fderiv ℝ g y₀.1) := by
          intro v₁ v₂ hEq
          rw [hg_fd] at hEq
          have h1 : projP (Wmap (fderiv ℝ ψ y₀.1 v₁)) = projP (Wmap (fderiv ℝ ψ y₀.1 v₂)) :=
            eP.injective hEq
          have hmem1 := (hψ_tan_in_P v₁).2
          have hmem2 := (hψ_tan_in_P v₂).2
          have h2 : Wmap (fderiv ℝ ψ y₀.1 v₁) = Wmap (fderiv ℝ ψ y₀.1 v₂) := by
            have he1 : (projP (Wmap (fderiv ℝ ψ y₀.1 v₁)) : Euc 3) = Wmap (fderiv ℝ ψ y₀.1 v₁) :=
              congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem1⟩)
            have he2 : (projP (Wmap (fderiv ℝ ψ y₀.1 v₂)) : Euc 3) = Wmap (fderiv ℝ ψ y₀.1 v₂) :=
              congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem2⟩)
            rw [← he1, ← he2, h1]
          have h3 : fderiv ℝ ψ y₀.1 v₁ = fderiv ℝ ψ y₀.1 v₂ := by
            ext m; fin_cases m
            · change (fderiv ℝ ψ y₀.1 v₁) 0 = (fderiv ℝ ψ y₀.1 v₂) 0
              rw [(hψ_tan_in_P v₁).1, (hψ_tan_in_P v₂).1]
            · simpa [Wmap] using congrArg (fun w : Euc 3 => w 0) h2
            · simpa [Wmap] using congrArg (fun w : Euc 3 => w 1) h2
            · simpa [Wmap] using congrArg (fun w : Euc 3 => w 2) h2
          exact hψ_fd_inj h3
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      -- Apply `ContDiffAt.toOpenPartialHomeomorph` to `g` at `y₀.1`!
      let Lg : Euc 2 ≃L[ℝ] Euc 2 :=
        (LinearEquiv.ofBijective (fderiv ℝ g y₀.1).toLinearMap hg_bij).toContinuousLinearEquiv
      have hg_hasfd : HasFDerivAt g (Lg : Euc 2 →L[ℝ] Euc 2) y₀.1 := by
        have hLeq : (Lg : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ g y₀.1 := ContinuousLinearMap.ext fun _ => rfl
        rw [hLeq]; exact (hg_cd.differentiableAt (by simp)).hasFDerivAt
      let phg := hg_cd.toOpenPartialHomeomorph g hg_hasfd (by simp)
      have hy₀_phg : y₀.1 ∈ phg.source := hg_cd.mem_toOpenPartialHomeomorph_source hg_hasfd (by simp)
      have hphg_coe : ∀ u, phg u = g u :=
        fun u => congrFun (hg_cd.toOpenPartialHomeomorph_coe hg_hasfd (by simp)) u
      have hImg_open : IsOpen (phg '' (phg.source ∩ V_u)) := by
        have heq : phg '' (phg.source ∩ V_u) = phg.target ∩ phg.symm ⁻¹' (phg.source ∩ V_u) := by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨phg.map_source hu.1, by rwa [Set.mem_preimage, phg.left_inv hu.1]⟩
          · rintro ⟨hyT, hyU⟩
            exact ⟨phg.symm y, hyU, phg.right_inv hyT⟩
        rw [heq]
        exact phg.continuousOn_symm.isOpen_inter_preimage phg.open_target (phg.open_source.inter hVu_open)
      -- Pull `phg '' (phg.source ∩ V_u)` back to `Dom` via `w ↦ eP ⟨w.1, w.2.1⟩`.
      let toEuc2 : Dom → Euc 2 := fun w => eP ⟨w.1, w.2.1⟩
      have htoEuc2_cont : Continuous toEuc2 :=
        eP.continuous.comp ((continuous_subtype_val.comp continuous_id).subtype_mk _)
      have hw₀_map : toEuc2 w₀ = phg y₀.1 := by
        rw [hphg_coe]
        dsimp [toEuc2, g]
        congr 1
        rw [hψ_y₀, hWmap_eq, a4WOfZ_a4ZOfSW]
        exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w₀.1, w₀.2.1⟩).symm
      refine Filter.mem_of_superset
        ((hImg_open.preimage htoEuc2_cont).mem_nhds
          (by rw [Set.mem_preimage, hw₀_map]; exact ⟨y₀.1, ⟨hy₀_phg, hy₀_Vu⟩, rfl⟩)) ?_
      rintro w ⟨u, ⟨_, huV⟩, huEq⟩
      have hland := hψ_lands u huV
      have hmemP : a4WOfZ (ψ u) ∈ P_sub := (hE_sub hland.2.2).1
      have hproj : projP (Wmap (ψ u)) = ⟨a4WOfZ (ψ u), hmemP⟩ := by
        rw [hWmap_eq]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a4WOfZ (ψ u), hmemP⟩
      have hgu : phg u = eP ⟨a4WOfZ (ψ u), hmemP⟩ := by rw [hphg_coe]; dsimp [g]; rw [hproj]
      have hw_eq : w.1 = a4WOfZ (ψ u) := by
        have h1 : (⟨w.1, w.2.1⟩ : P_sub) = ⟨a4WOfZ (ψ u), hmemP⟩ := eP.injective (huEq.symm.trans hgu)
        exact congrArg Subtype.val h1
      show w.1 ∈ E
      rw [hw_eq]
      exact hland.2.2
    -- Connectedness of `Dom` gives `E_dom = Set.univ`, i.e. `P_sub ∩ Q3Open 1 ⊆ E`!
    have hE_dom_univ : E_dom = Set.univ := IsClopen.eq_univ ⟨hE_dom_cl, hE_dom_open⟩ hE_dom_ne
    have hP_in_E : ∀ w : Euc 3, w ∈ P_sub → Outer.q3Gauge w < 1 → w ∈ E := fun w hwP hw1 => by
      have hmem : (⟨w, hwP, hw1⟩ : Dom) ∈ E_dom := by rw [hE_dom_univ]; trivial
      exact hmem
    -- Step 8: Pick nonzero normal `n ∈ P_subᗮ` and split into Case 1 (`b_W k` hit) vs Case 2 (`y_test ∉ thickModelSheetB`).
    have hbot_ne : P_subᗮ ≠ ⊥ := by
      intro hbot
      have hadd := Submodule.finrank_add_finrank_orthogonal P_sub
      rw [hfin_P, hbot, finrank_bot, finrank_euclideanSpace_fin] at hadd
      omega
    obtain ⟨n, hn_orth, hn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_ne
    have hP_of_dot : ∀ w : Euc 3, n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0 → w ∈ P_sub := by
      intro w hdot
      have horth : ∀ u ∈ P_subᗮ, inner ℝ u w = 0 := by
        -- `finrank P_subᗮ = 1`, so `P_subᗮ = span {n}`.
        have hfin_orth : Module.finrank ℝ (P_subᗮ : Submodule ℝ (Euc 3)) = 1 := by
          have hadd := Submodule.finrank_add_finrank_orthogonal P_sub
          rw [hfin_P, finrank_euclideanSpace_fin] at hadd
          omega
        have hspan : Submodule.span ℝ ({n} : Set (Euc 3)) = P_subᗮ := by
          refine Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_orth)) ?_
          rw [finrank_span_singleton hn_ne, hfin_orth]
        intro u hu
        rw [← hspan, Submodule.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        rw [inner_smul_left]
        have hnw : inner ℝ n w = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp only [star_trivial]
          linarith
        rw [hnw, mul_zero]
      have hmem_double : w ∈ (P_subᗮ)ᗮ := fun u hu => horth u hu
      rwa [Submodule.orthogonal_orthogonal] at hmem_double
    by_cases hcase : n 0 ^ 2 ≤ n 1 ^ 2 + n 2 ^ 2
    · -- Case 1: `n 0 ^ 2 ≤ n 1 ^ 2 + n 2 ^ 2` → hit the inner seam `b_W k` at `w_bdy 0 = -1`!
      have hR2_pos : 0 < n 1 ^ 2 + n 2 ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
        have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
        have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0)]
        apply hn_ne; ext m; fin_cases m <;> assumption
      let R2 : ℝ := n 1 ^ 2 + n 2 ^ 2
      let w_bdy : Euc 3 := WithLp.toLp 2 ![-1, n 0 * n 1 / R2, n 0 * n 2 / R2]
      have hw_bdy_P : w_bdy ∈ P_sub := by
        apply hP_of_dot
        change n 0 * (-1) + n 1 * (n 0 * n 1 / R2) + n 2 * (n 0 * n 2 / R2) = 0
        dsimp [R2]; field_simp [hR2_pos.ne']; ring
      have hw_bdy_gauge : Outer.q3Gauge w_bdy = 1 := by
        unfold Outer.q3Gauge
        have h0 : |w_bdy 0| = 1 := by simp [w_bdy]
        have h12 : Real.sqrt (w_bdy 1 ^ 2 + w_bdy 2 ^ 2) ≤ 1 := by
          have hsq : w_bdy 1 ^ 2 + w_bdy 2 ^ 2 ≤ 1 := by
            change (n 0 * n 1 / R2) ^ 2 + (n 0 * n 2 / R2) ^ 2 ≤ 1
            have heq : (n 0 * n 1 / R2) ^ 2 + (n 0 * n 2 / R2) ^ 2 = n 0 ^ 2 / R2 := by
              dsimp [R2]; field_simp [hR2_pos.ne']
            rw [heq, div_le_one hR2_pos]; exact hcase
          exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
        rw [h0, max_eq_left h12]
      -- For `t ∈ (0, 1)`, `t • w_bdy ∈ P_sub ∩ Q3Open 1 ⊆ E`, so limit `t → 1⁻` puts `T(θ_p, w_bdy) ∈ range (F' i_cross).core`.
      let p_bdy : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) :=
        (θ_p, ⟨w_bdy, by change Outer.q3Gauge w_bdy < 1 + 1 / 64; rw [hw_bdy_gauge]; norm_num⟩)
      have hlim_core : (Q.C.collarTubes k).map p_bdy ∈ Set.range (Q.S.F' i_cross).core := by
        let seq : ℕ → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) := fun m =>
          let t : ℝ := 1 - 1 / ((m : ℝ) + 2)
          have ht0_seq : 0 ≤ t := by
            dsimp [t]
            have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          (θ_p, ⟨t • w_bdy, by
            change Outer.q3Gauge (t • w_bdy) < 1 + 1 / 64
            rw [q3Gauge_smul_nonneg ht0_seq, hw_bdy_gauge, mul_one]
            dsimp [t]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩)
        have hseq_tend : Tendsto seq atTop (𝓝 p_bdy) := by
          refine tendsto_const_nhds.prodMk_nhds ?_
          rw [tendsto_subtype_rng]
          have ht_tend : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
              rw [Metric.tendsto_atTop]
              intro r hr
              obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
              refine ⟨N, fun m hm => ?_⟩
              rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
              exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast show N + 1 ≤ m + 2 by omega)) hN
            simpa using tendsto_const_nhds.sub hinv
          simpa [one_smul] using ht_tend.smul_const w_bdy
        have hcl : IsClosed (Set.range (Q.S.F' i_cross).core) :=
          (isCompact_range (Q.S.F' i_cross).core.continuous).isClosed
        refine hcl.mem_of_tendsto (((Q.C.collarTubes k).isOpenEmbedding.continuous.tendsto p_bdy).comp hseq_tend)
          (Eventually.of_forall fun m => ?_)
        let t : ℝ := 1 - 1 / ((m : ℝ) + 2)
        have ht0 : 0 ≤ t := by
          dsimp [t]; have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
        have ht1 : t < 1 := by dsimp [t]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
        have htw_lt : Outer.q3Gauge (t • w_bdy) < 1 := by
          rw [q3Gauge_smul_nonneg ht0, hw_bdy_gauge, mul_one]; exact ht1
        have htw_E : t • w_bdy ∈ E := hP_in_E (t • w_bdy) (P_sub.smul_mem t hw_bdy_P) htw_lt
        exact htw_E.2
      -- On the other hand, `w_bdy 0 = -1` places `(Q.C.collarTubes k).map p_bdy` on `(Q.S.b_W k).map`!
      have hbdy_hit : (Q.C.collarTubes k).map p_bdy ∈ Set.range (Q.S.b_W k).map := by
        have hv_norm : ‖(WithLp.toLp 2 ![w_bdy 1, w_bdy 2] : Euc 2)‖ ≤ 1 :=
          (q3Gauge_le_one_bounds hw_bdy_gauge.le).2
        let v_cl : ClosedD2 := ⟨WithLp.toLp 2 ![w_bdy 1, w_bdy 2], mem_closedBall_zero_iff.mpr hv_norm⟩
        let att : attachingRegion :=
          ⟨(boundaryS1ToD2 θ_p, v_cl), θ_p.2⟩
        refine ⟨att, ?_⟩
        rw [← (Q.S.outerCollar k).seam_eq att]
        symm
        refine a4_collarTube_agrees_collarMap (Q.C.collarTubes k) θ_p hw_bdy_gauge.le _ ?_ ?_
        · change (1 / 2 : ℝ) • θ_p.1 = (3 / 4 + w_bdy 0 / 4) • θ_p.1
          have h0 : w_bdy 0 = -1 := rfl
          rw [h0]; norm_num
        · rfl
      exact Set.disjoint_left.mp (Q.S.b_W k).disjoint_obstacle hbdy_hit
        (Or.inr (Set.mem_iUnion.mpr ⟨i_cross, hlim_core⟩))
    · -- Case 2: `n 1 ^ 2 + n 2 ^ 2 < n 0 ^ 2` → test `w_test = (-n 1 / (2 n 0), 1/2, 0)`!
      push Not at hcase
      have hn0_ne : n 0 ≠ 0 := fun h0 => by
        rw [h0] at hcase; nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
      let y₀ : ℝ := -n 1 / (2 * n 0)
      have hy₀_lt : |y₀| < 1 / 2 := by
        dsimp [y₀]
        rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |n 1| < |n 0| := by
          have hsq : n 1 ^ 2 < n 0 ^ 2 := by linarith [sq_nonneg (n 2)]
          rw [← sq_abs (n 1), ← sq_abs (n 0)] at hsq
          nlinarith [abs_nonneg (n 1), abs_nonneg (n 0)]
        have h0pos : 0 < |n 0| := abs_pos.mpr hn0_ne
        rw [div_lt_iff₀ (by positivity)]
        linarith
      let w_test : Euc 3 := WithLp.toLp 2 ![y₀, 1 / 2, 0]
      have hw_test_P : w_test ∈ P_sub := by
        apply hP_of_dot
        change n 0 * (-n 1 / (2 * n 0)) + n 1 * (1 / 2) + n 2 * 0 = 0
        field_simp [hn0_ne]; ring
      have hw_test_lt : Outer.q3Gauge w_test < 1 := by
        unfold Outer.q3Gauge
        have h1 : |w_test 0| < 1 := by
          change |y₀| < 1; linarith [(abs_lt.mp hy₀_lt).1, (abs_lt.mp hy₀_lt).2]
        have h2 : Real.sqrt (w_test 1 ^ 2 + w_test 2 ^ 2) < 1 := by
          change Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) < 1
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        exact max_lt h1 h2
      have hw_test_E := hP_in_E w_test hw_test_P hw_test_lt
      exact a4_normal_half_not_stationary Q.S Q.C.charts k (Q.C.collarTubes k) θ_p hy₀_lt
        hmov_ne_cross hw_test_E.2
  · exact a4_top_center_not_stationary Q.S Q.C.charts k (Q.C.collarTubes k) hmov (hcircle a4ThetaTop)

end A4PreparedObstruction

#print axioms Poincare4DModern.Core.preparedStage3Output_disjoint_distinct_disc_cores

end Poincare4DModern.Core
