import JunctionDeriv

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: the cone smoothing is a strongly monotone local diffeomorphism

The parent half of a junction chart is `jPolar = jLocal + w·(jOut − jLocal)` in port polar coordinates. The weight
is `w = 1 − smoothTransition(2 s_j (Re x − τ_j)/(−Im x))`.

**Monotonicity mechanism (no smallness of the speed jump).** Pair a polar vector `y` with a parameter vector `Δ` by
`jPair p₁ = p₁(−s_j) y_r Δ₁ + y_ρ Δ₂ + s_j y_α Δ₃ + y_θ' Δ₄`. Along every line through a parent point, the paired
derivative is a model part plus errors (`main_eq`, `line_pos`).
- **Model part.** `p₁((a + 2dk) Δ₁² + cr Δ₁Δ₂) + Δ₂² + Δ₃²/2 + Δ₄²`, where `a = (1 − w)2(R − L) + w(3/2) ≥ 1/2`,
  `d = smoothTransition′ ≥ 0`, and `k = (s_j(2(R − L) − 3/2)X + H)/H`. On the support of `d`
  (`0 ≤ s_j X ≤ H/2`) one has `1/2 ≤ k ≤ 5` (`cone_bounds`). This holds for BOTH signs: for the negative sign the local
  speed `2π + 1/2` EXCEEDS the outside speed `3/2`.
- **Errors.** They are `ε`-small, from continuity of the derivatives on a thickening of the compact junction slice
  (`soft_estimates`) and the first-order Taylor estimate of the collar difference (`taylor_est`).

The constants depend only on `smoothTransition` (`jB`, `jC1`, `jp`, `jε`). Consequently, on the parent box `jPar`:
- **strong monotonicity** `jp/8·|Δ|² ≤ jPair(jPolar ξ − jPolar ξ′, ξ − ξ′)` (`strong_mono`, mean value theorem);
- **injectivity** (`injOn_jPolar`);
- **invertible derivative** (`isInvertible_jPolar`).
The box comes from `exists_box`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### The monotonicity pairing -/

/-- The pairing of a polar vector `y` with a parameter vector `Δ`, weighted by `p₁` in the radial row. -/
def jPair (p₁ : ℝ) (j : Bool) (y Δ : ℂ × ℂ) : ℝ :=
  p₁ * (-jSide j) * y.1.re * Δ.1.re + y.1.im * Δ.1.im + jSide j * y.2.re * Δ.2.re + y.2.im * Δ.2.im

/-- The squared Euclidean norm in the four real coordinates. -/
def nsq (Δ : ℂ × ℂ) : ℝ := Δ.1.re ^ 2 + Δ.1.im ^ 2 + Δ.2.re ^ 2 + Δ.2.im ^ 2

theorem jSide_sq (j : Bool) : jSide j * jSide j = 1 := by cases j <;> norm_num [jSide]

theorem abs_jSide (j : Bool) : |jSide j| = 1 := by cases j <;> norm_num [jSide]

theorem jPair_add (p₁ : ℝ) (j : Bool) (y y' Δ : ℂ × ℂ) :
    jPair p₁ j (y + y') Δ = jPair p₁ j y Δ + jPair p₁ j y' Δ := by
  unfold jPair; simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring

theorem jPair_smul (p₁ : ℝ) (j : Bool) (c : ℝ) (y Δ : ℂ × ℂ) : jPair p₁ j (c • y) Δ = c * jPair p₁ j y Δ := by
  unfold jPair; simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem jPair_sub (p₁ : ℝ) (j : Bool) (y y' Δ : ℂ × ℂ) :
    jPair p₁ j (y - y') Δ = jPair p₁ j y Δ - jPair p₁ j y' Δ := by
  unfold jPair; simp only [Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]; ring

theorem abs_re_le_prod (y : ℂ × ℂ) : |y.1.re| ≤ ‖y‖ := (Complex.abs_re_le_norm _).trans (norm_fst_le y)
theorem abs_im_le_prod (y : ℂ × ℂ) : |y.1.im| ≤ ‖y‖ := (Complex.abs_im_le_norm _).trans (norm_fst_le y)
theorem abs_re2_le_prod (y : ℂ × ℂ) : |y.2.re| ≤ ‖y‖ := (Complex.abs_re_le_norm _).trans (norm_snd_le y)
theorem abs_im2_le_prod (y : ℂ × ℂ) : |y.2.im| ≤ ‖y‖ := (Complex.abs_im_le_norm _).trans (norm_snd_le y)

theorem abs_jPair_le {p₁ : ℝ} (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) (j : Bool) (y Δ : ℂ × ℂ) :
    |jPair p₁ j y Δ| ≤ 4 * ‖y‖ * ‖Δ‖ := by
  unfold jPair
  have h1 := abs_re_le_prod y; have h2 := abs_im_le_prod y
  have h3 := abs_re2_le_prod y; have h4 := abs_im2_le_prod y
  have g1 := abs_re_le_prod Δ; have g2 := abs_im_le_prod Δ
  have g3 := abs_re2_le_prod Δ; have g4 := abs_im2_le_prod Δ
  have hs := abs_jSide j
  have e1 : |p₁ * (-jSide j) * y.1.re * Δ.1.re| ≤ ‖y‖ * ‖Δ‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, hs, abs_of_nonneg hp0, mul_one]
    calc p₁ * |y.1.re| * |Δ.1.re| ≤ 1 * ‖y‖ * ‖Δ‖ := by gcongr
      _ = _ := by ring
  have e2 : |y.1.im * Δ.1.im| ≤ ‖y‖ * ‖Δ‖ := by rw [abs_mul]; gcongr
  have e3 : |jSide j * y.2.re * Δ.2.re| ≤ ‖y‖ * ‖Δ‖ := by
    rw [abs_mul, abs_mul, hs, one_mul]; gcongr
  have e4 : |y.2.im * Δ.2.im| ≤ ‖y‖ * ‖Δ‖ := by rw [abs_mul]; gcongr
  calc _ ≤ |p₁ * (-jSide j) * y.1.re * Δ.1.re| + |y.1.im * Δ.1.im| + |jSide j * y.2.re * Δ.2.re| +
        |y.2.im * Δ.2.im| := by
          have := abs_add_le (p₁ * (-jSide j) * y.1.re * Δ.1.re + y.1.im * Δ.1.im + jSide j * y.2.re * Δ.2.re)
            (y.2.im * Δ.2.im)
          have := abs_add_le (p₁ * (-jSide j) * y.1.re * Δ.1.re + y.1.im * Δ.1.im) (jSide j * y.2.re * Δ.2.re)
          have := abs_add_le (p₁ * (-jSide j) * y.1.re * Δ.1.re) (y.1.im * Δ.1.im)
          linarith
    _ ≤ _ := by linarith

theorem norm_sq_le_nsq (Δ : ℂ × ℂ) : ‖Δ‖ ^ 2 ≤ nsq Δ := by
  unfold nsq
  rw [Prod.norm_def]
  have h1 : ‖Δ.1‖ ^ 2 = Δ.1.re ^ 2 + Δ.1.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖Δ.2‖ ^ 2 = Δ.2.re ^ 2 + Δ.2.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases le_total ‖Δ.1‖ ‖Δ.2‖ with h | h
  · rw [max_eq_right h, h2]; nlinarith [sq_nonneg Δ.1.re, sq_nonneg Δ.1.im]
  · rw [max_eq_left h, h1]; nlinarith [sq_nonneg Δ.2.re, sq_nonneg Δ.2.im]

theorem nsq_eq_zero {Δ : ℂ × ℂ} (h : nsq Δ = 0) : Δ = 0 := by
  unfold nsq at h
  have a := sq_nonneg Δ.1.re; have b := sq_nonneg Δ.1.im; have c := sq_nonneg Δ.2.re; have d := sq_nonneg Δ.2.im
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero,
    Complex.zero_re, Complex.zero_im] <;> nlinarith

/-- **Model positivity.** The radial row is controlled by a small weight `p₁`. -/
theorem model_pos {p₁ a e cr C₁ d₁ d₂ d₃ d₄ : ℝ} (hp0 : 0 < p₁) (hC : 1 ≤ C₁) (hp : p₁ ≤ 1 / (2 * C₁ ^ 2))
    (ha : 1 / 2 ≤ a) (he : 0 ≤ e) (hcr : |cr| ≤ C₁) :
    p₁ / 4 * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2) ≤
      p₁ * ((a + e) * d₁ ^ 2 + cr * d₁ * d₂) + d₂ ^ 2 + d₃ ^ 2 / 2 + d₄ ^ 2 := by
  have hC2 : 0 < C₁ ^ 2 := by positivity
  have hp1 : p₁ * C₁ ^ 2 ≤ 1 / 2 := by
    calc p₁ * C₁ ^ 2 ≤ 1 / (2 * C₁ ^ 2) * C₁ ^ 2 := by gcongr
      _ = 1 / 2 := by field_simp
  have hp2 : p₁ ≤ 1 / 2 := by nlinarith
  have hcross : |cr * d₁ * d₂| ≤ d₁ ^ 2 / 4 + C₁ ^ 2 * d₂ ^ 2 := by
    rw [abs_mul, abs_mul]
    have := two_mul_le_add_sq (|d₁| / 2) (C₁ * |d₂|)
    have hcr' : |cr| * |d₁| * |d₂| ≤ C₁ * |d₁| * |d₂| := by gcongr
    nlinarith [sq_abs d₁, sq_abs d₂, abs_nonneg d₁, abs_nonneg d₂]
  have hx : -(p₁ * (d₁ ^ 2 / 4 + C₁ ^ 2 * d₂ ^ 2)) ≤ p₁ * (cr * d₁ * d₂) := by
    have := neg_abs_le (cr * d₁ * d₂)
    nlinarith
  have hq : p₁ * (1 / 2 * d₁ ^ 2) ≤ p₁ * ((a + e) * d₁ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hp0.le
    nlinarith [sq_nonneg d₁]
  nlinarith [sq_nonneg d₁, sq_nonneg d₂, sq_nonneg d₃, sq_nonneg d₄]


/-! ### The cutoff -/

/-- The derivative of the smooth transition. -/
def stD (y : ℝ) : ℝ := deriv Real.smoothTransition y

theorem hasDerivAt_st (y : ℝ) : HasDerivAt Real.smoothTransition (stD y) y :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt

theorem stD_nonneg (y : ℝ) : 0 ≤ stD y := Real.smoothTransition.monotone.deriv_nonneg

theorem stD_support {y : ℝ} (h : stD y ≠ 0) : 0 ≤ y ∧ y ≤ 1 := by
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  apply h
  rcases hc with hy | hy
  · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
    exact (hev.deriv_eq).trans (deriv_const _ _)

theorem exists_stD_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, stD y ≤ B := by
  have hc : Continuous stD :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun y => ?_⟩
  by_cases h : stD y = 0
  · rw [h]; exact le_max_right _ _
  · have := hB y (stD_support h)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-! ### Line derivatives -/

theorem hasDerivAt_jPair {p₁ : ℝ} {j : Bool} {Δ : ℂ × ℂ} {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => jPair p₁ j (f t) Δ) (jPair p₁ j f' Δ) x := by
  have h1 : HasDerivAt (fun t => (f t).1.re) f'.1.re x :=
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt).comp_hasDerivAt x hf
  have h2 : HasDerivAt (fun t => (f t).1.im) f'.1.im x :=
    ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt).comp_hasDerivAt x hf
  have h3 : HasDerivAt (fun t => (f t).2.re) f'.2.re x :=
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt).comp_hasDerivAt x hf
  have h4 : HasDerivAt (fun t => (f t).2.im) f'.2.im x :=
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt).comp_hasDerivAt x hf
  unfold jPair
  exact ((((h1.const_mul (p₁ * -jSide j)).mul_const Δ.1.re).add (h2.mul_const Δ.1.im)).add
    ((h3.const_mul (jSide j)).mul_const Δ.2.re)).add (h4.mul_const Δ.2.im) |>.congr_deriv (by ring)

/-- The derivative of the cone weight along a line, at depth `−Im x > 0`. -/
theorem hasDerivAt_jWeight (j : Bool) {ξ : ℂ × ℂ} (hξ : ξ.1.im < 0) (Δ : ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => jWeight j (ξ + t • Δ))
      (-stD (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im) *
        (2 * jSide j * (Δ.1.re * -ξ.1.im + (ξ.1.re - jTau j) * Δ.1.im) / (-ξ.1.im) ^ 2)) 0 := by
  have hN : HasDerivAt (fun t : ℝ => 2 * jSide j * ((ξ + t • Δ).1.re - jTau j)) (2 * jSide j * Δ.1.re) 0 := by
    have : (fun t : ℝ => 2 * jSide j * ((ξ + t • Δ).1.re - jTau j)) =
        fun t => 2 * jSide j * (ξ.1.re - jTau j) + t * (2 * jSide j * Δ.1.re) := by
      funext t; simp; ring
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * jSide j * Δ.1.re)).const_add (2 * jSide j * (ξ.1.re - jTau j))
  have hD : HasDerivAt (fun t : ℝ => -(ξ + t • Δ).1.im) (-Δ.1.im) 0 := by
    have : (fun t : ℝ => -(ξ + t • Δ).1.im) = fun t => -ξ.1.im + t * (-Δ.1.im) := by funext t; simp; ring
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-Δ.1.im)).const_add (-ξ.1.im)
  have hD0 : -(ξ + (0 : ℝ) • Δ).1.im ≠ 0 := by simp; linarith
  have hq := hN.div hD hD0
  have hs := (hasDerivAt_st _).comp (0 : ℝ) hq
  have e0 : ((fun t : ℝ => 2 * jSide j * ((ξ + t • Δ).1.re - jTau j)) / fun t : ℝ => -(ξ + t • Δ).1.im) 0 =
      2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im := by simp
  rw [e0] at hs
  unfold jWeight
  convert hs.const_sub 1 using 1
  · rfl
  · simp only [zero_smul, add_zero]
    ring


/-! ### Soft estimates near the compact junction slice -/

/-- The slice derivative of the local collar, as a continuous linear map. -/
def LA (negative j : Bool) : ℂ × ℂ →L[ℝ] ℂ × ℂ := fderiv ℝ (jLocal negative j) ((jTau j : ℂ), (0 : ℂ))

/-- The slice derivative of the outside collar. -/
def LB (negative j : Bool) : ℂ × ℂ →L[ℝ] ℂ × ℂ := fderiv ℝ (jOut negative j) ((jTau j : ℂ), (0 : ℂ))

theorem LA_apply (negative j : Bool) (Δ : ℂ × ℂ) : LA negative j Δ = mA negative j Δ :=
  fderiv_jLocal_slice negative j 0 (by simp) Δ

theorem LB_apply (negative j : Bool) (Δ : ℂ × ℂ) : LB negative j Δ = mB j Δ :=
  fderiv_jOut_slice negative j 0 (by simp) Δ

theorem fderiv_jLocal_eq_LA (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    fderiv ℝ (jLocal negative j) ((jTau j : ℂ), ζ) = LA negative j :=
  ContinuousLinearMap.ext fun Δ => by rw [fderiv_jLocal_slice negative j ζ hu, LA_apply]

theorem fderiv_jOut_eq_LB (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    fderiv ℝ (jOut negative j) ((jTau j : ℂ), ζ) = LB negative j :=
  ContinuousLinearMap.ext fun Δ => by rw [fderiv_jOut_slice negative j ζ hu, LB_apply]

theorem contDiffOn_jLocal (negative j : Bool) : ContDiffOn ℝ ∞ (jLocal negative j) (goodL negative) :=
  fun _ hq => (cda_jLocal negative j hq).contDiffWithinAt

theorem contDiffOn_jOut (negative j : Bool) : ContDiffOn ℝ ∞ (jOut negative j) (goodB j) :=
  fun _ hq => (cda_jOut negative j hq).contDiffWithinAt

/-- **Soft estimates.** Near the compact junction slice of radius `δ < 1/16`, both collar formulas are smooth and
their derivatives are `ε`-close to the slice models. -/
theorem soft_estimates (negative j : Bool) {δ : ℝ} (hδ : δ < 1 / 16) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ ξ : ℂ × ℂ, ‖ξ.1 - (jTau j : ℂ)‖ < η → ‖ξ.2‖ ≤ δ →
      ξ ∈ goodL negative ∧ ξ ∈ goodB j ∧ ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖ < ε ∧
        ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖ < ε := by
  set K : Set (ℂ × ℂ) := (fun ζ : ℂ => (((jTau j : ℂ), ζ) : ℂ × ℂ)) '' closedBall 0 δ with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 δ).image (continuous_const.prodMk continuous_id)
  have hA : ContinuousOn (fun ξ => ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖) (goodL negative ∩ goodB j) :=
    (((contDiffOn_jLocal negative j).continuousOn_fderiv_of_isOpen (isOpen_goodL negative) (by simp)).mono
      inter_subset_left).sub continuousOn_const |>.norm
  have hB : ContinuousOn (fun ξ => ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖) (goodL negative ∩ goodB j) :=
    (((contDiffOn_jOut negative j).continuousOn_fderiv_of_isOpen (isOpen_goodB j) (by simp)).mono
      inter_subset_right).sub continuousOn_const |>.norm
  have hO1 := hA.isOpen_inter_preimage ((isOpen_goodL negative).inter (isOpen_goodB j)) (isOpen_Iio (a := ε))
  have hO := (hB.mono inter_subset_left).isOpen_inter_preimage hO1 (isOpen_Iio (a := ε))
  have hKO : K ⊆ (goodL negative ∩ goodB j) ∩ (fun ξ => ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖) ⁻¹' Iio ε ∩
      (fun ξ => ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖) ⁻¹' Iio ε := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hu : |ζ.re| < 1 / 16 := (Complex.abs_re_le_norm ζ).trans_lt ((mem_closedBall_zero_iff.mp hζ).trans_lt hδ)
    refine ⟨⟨⟨slice_mem_goodL negative j ζ hu, slice_mem_goodB j ζ (hu.trans (by norm_num))⟩, ?_⟩, ?_⟩
    · simp only [mem_preimage, mem_Iio]; rw [fderiv_jLocal_eq_LA negative j ζ hu, sub_self, norm_zero]; exact hε
    · simp only [mem_preimage, mem_Iio]; rw [fderiv_jOut_eq_LB negative j ζ hu, sub_self, norm_zero]; exact hε
  obtain ⟨η, hη, hsub⟩ := hKc.exists_thickening_subset_open hO hKO
  refine ⟨η, hη, fun ξ hξ1 hξ2 => ?_⟩
  have hmem : ξ ∈ thickening η K := by
    rw [mem_thickening_iff]
    refine ⟨((jTau j : ℂ), ξ.2), ⟨ξ.2, mem_closedBall_zero_iff.mpr hξ2, rfl⟩, ?_⟩
    rw [dist_eq_norm, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    rw [max_eq_left (norm_nonneg _)]
    exact hξ1
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hsub hmem
  exact ⟨h1, h2, h3, h4⟩


/-- The linear part of the collar difference: the radial row only. -/
def jLin (negative j : Bool) (ξ : ℂ × ℂ) : ℂ × ℂ :=
  (⟨jSide j * (2 * jRL negative - 3 / 2) * (ξ.1.re - jTau j) - ξ.1.im, 0⟩, 0)

theorem slice_diff_zero (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    jOut negative j ((jTau j : ℂ), ζ) - jLocal negative j ((jTau j : ℂ), ζ) = 0 := by
  have hg : (1 / 16 : ℝ) < gap := by rw [gap_val]; norm_num
  rw [jOut_slice negative j ζ (hu.trans (by norm_num)), jLocal_slice negative j ζ (hu.trans hg), sub_self]

/-- **First-order Taylor estimate of the collar difference.** -/
theorem taylor_est (negative j : Bool) {δ η ε : ℝ} (hδ : δ < 1 / 16)
    (hsoft : ∀ ξ : ℂ × ℂ, ‖ξ.1 - (jTau j : ℂ)‖ < η → ‖ξ.2‖ ≤ δ →
      ξ ∈ goodL negative ∧ ξ ∈ goodB j ∧ ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖ < ε ∧
        ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖ < ε)
    (ξ : ℂ × ℂ) (h1 : ‖ξ.1 - (jTau j : ℂ)‖ < η) (h2 : ‖ξ.2‖ ≤ δ) :
    ‖(jOut negative j ξ - jLocal negative j ξ) - jLin negative j ξ‖ ≤ 2 * ε * ‖ξ.1 - (jTau j : ℂ)‖ := by
  set π0 : ℂ × ℂ := ((jTau j : ℂ), ξ.2) with hπ0
  set f : ℂ × ℂ → ℂ × ℂ := fun q => jOut negative j q - jLocal negative j q - (LB negative j - LA negative j) q
    with hf
  have hseg : ∀ q ∈ segment ℝ π0 ξ, ‖q.1 - (jTau j : ℂ)‖ < η ∧ ‖q.2‖ ≤ δ := by
    intro q hq
    rw [segment_eq_image'] at hq
    obtain ⟨θ, hθ, rfl⟩ := hq
    simp only [hπ0, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, sub_self,
      smul_zero, add_zero]
    refine ⟨?_, h2⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    calc θ * ‖ξ.1 - (jTau j : ℂ)‖ ≤ 1 * ‖ξ.1 - (jTau j : ℂ)‖ := by gcongr; exact hθ.2
      _ < η := by rw [one_mul]; exact h1
  have hdiff : ∀ q ∈ segment ℝ π0 ξ, DifferentiableAt ℝ f q := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hseg q hq
    obtain ⟨g1, g2, -, -⟩ := hsoft q hq1 hq2
    exact (((cda_jOut negative j g2).differentiableAt (by simp)).sub
      ((cda_jLocal negative j g1).differentiableAt (by simp))).sub (LB negative j - LA negative j).differentiableAt
  have hbound : ∀ q ∈ segment ℝ π0 ξ, ‖fderiv ℝ f q‖ ≤ 2 * ε := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hseg q hq
    obtain ⟨g1, g2, g3, g4⟩ := hsoft q hq1 hq2
    have hfd : fderiv ℝ f q = (fderiv ℝ (jOut negative j) q - LB negative j) -
        (fderiv ℝ (jLocal negative j) q - LA negative j) := by
      have hh := ((((cda_jOut negative j g2).differentiableAt (by simp)).hasFDerivAt.sub
        ((cda_jLocal negative j g1).differentiableAt (by simp)).hasFDerivAt).sub
          (LB negative j - LA negative j).hasFDerivAt)
      have hh' : HasFDerivAt (fun q => jOut negative j q - jLocal negative j q - (LB negative j - LA negative j) q)
          (fderiv ℝ (jOut negative j) q - fderiv ℝ (jLocal negative j) q - (LB negative j - LA negative j)) q := hh
      rw [hf, hh'.fderiv]
      abel
    rw [hfd]
    calc _ ≤ ‖fderiv ℝ (jOut negative j) q - LB negative j‖ + ‖fderiv ℝ (jLocal negative j) q - LA negative j‖ :=
          norm_sub_le _ _
      _ ≤ ε + ε := add_le_add g4.le g3.le
      _ = 2 * ε := by ring
  have hmv := (convex_segment π0 ξ).norm_image_sub_le_of_norm_fderiv_le hdiff hbound (left_mem_segment ℝ π0 ξ)
    (right_mem_segment ℝ π0 ξ)
  have hu : |ξ.2.re| < 1 / 16 := (Complex.abs_re_le_norm _).trans_lt (h2.trans_lt hδ)
  have hf0 : f π0 = -((LB negative j - LA negative j) π0) := by
    rw [hf]; simp only [hπ0]; rw [slice_diff_zero negative j ξ.2 hu, zero_sub]
  have hlin : (LB negative j - LA negative j) (ξ - π0) = jLin negative j ξ := by
    rw [show (LB negative j - LA negative j) (ξ - π0) = LB negative j (ξ - π0) - LA negative j (ξ - π0) from rfl,
      LB_apply, LA_apply]
    unfold mA mB jLin jRL
    simp only [hπ0, Prod.fst_sub, Prod.snd_sub, sub_self, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, Complex.zero_re, Complex.zero_im, mul_zero]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
    ring
  have hnorm : ‖ξ - π0‖ = ‖ξ.1 - (jTau j : ℂ)‖ := by
    rw [Prod.norm_def]; simp only [hπ0, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    exact max_eq_left (norm_nonneg _)
  have hkey : f ξ - f π0 = (jOut negative j ξ - jLocal negative j ξ) - jLin negative j ξ := by
    rw [hf0, ← hlin, map_sub]
    simp only [hf]
    abel
  rw [← hkey, ← hnorm]
  exact hmv


/-! ### The constants -/

def jB : ℝ := exists_stD_bound.choose
theorem jB_nonneg : 0 ≤ jB := exists_stD_bound.choose_spec.1
theorem stD_le_jB (y : ℝ) : stD y ≤ jB := exists_stD_bound.choose_spec.2 y

def jC1 : ℝ := 1 + 5 * jB
def jp : ℝ := 1 / (2 * jC1 ^ 2)
def jε : ℝ := jp / (8 * (4 + 36 * jB))

theorem jC1_ge : 1 ≤ jC1 := by unfold jC1; linarith [jB_nonneg]
theorem jp_pos : 0 < jp := by unfold jp; have := jC1_ge; positivity
theorem jp_le : jp ≤ 1 := by
  unfold jp
  have h := jC1_ge
  rw [div_le_one (by positivity)]
  nlinarith
theorem jε_pos : 0 < jε := by unfold jε; have := jp_pos; have := jB_nonneg; positivity

theorem jRL_bounds (negative : Bool) : 1 / 4 ≤ jRL negative ∧ jRL negative ≤ Real.pi + 1 / 4 := by
  have hg := gap_val
  cases negative <;> simp [jRL, BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, hg] <;>
    constructor <;> linarith [Real.pi_pos]

/-! ### The line derivative of the paired cone-smoothed collar -/

theorem hasDerivAt_line (ξ Δ : ℂ × ℂ) : HasDerivAt (fun t : ℝ => ξ + t • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add ξ

/-- The weight derivative along `Δ`. -/
def jWD (j : Bool) (ξ Δ : ℂ × ℂ) : ℝ :=
  -stD (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im) *
    (2 * jSide j * (Δ.1.re * -ξ.1.im + (ξ.1.re - jTau j) * Δ.1.im) / (-ξ.1.im) ^ 2)

theorem hasDerivAt_jPolar_line (negative j : Bool) {ξ : ℂ × ℂ} (him : ξ.1.im < 0) (hL : ξ ∈ goodL negative)
    (hB : ξ ∈ goodB j) (Δ : ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => jPolar negative j (ξ + t • Δ))
      (fderiv ℝ (jLocal negative j) ξ Δ + (jWeight j ξ • (fderiv ℝ (jOut negative j) ξ Δ -
        fderiv ℝ (jLocal negative j) ξ Δ) + jWD j ξ Δ • (jOut negative j ξ - jLocal negative j ξ))) 0 := by
  have hl := hasDerivAt_line ξ Δ
  have hA := ((cda_jLocal negative j hL).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have hBd := ((cda_jOut negative j hB).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have hw := hasDerivAt_jWeight j him Δ
  have h := hA.add (hw.smul (hBd.sub hA))
  unfold jPolar
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, Pi.sub_apply, zero_smul, add_zero, jWD]


theorem jWeight_mem (j : Bool) (ξ : ℂ × ℂ) : 0 ≤ jWeight j ξ ∧ jWeight j ξ ≤ 1 := by
  unfold jWeight
  constructor <;> linarith [Real.smoothTransition.nonneg (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im),
    Real.smoothTransition.le_one (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im)]

theorem norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

/-- **The main algebraic identity**: the model part of the line derivative, in the four coordinates. -/
theorem main_eq (negative j : Bool) (ξ Δ : ℂ × ℂ) (him : ξ.1.im < 0) :
    jPair jp j ((1 - jWeight j ξ) • mA negative j Δ + jWeight j ξ • mB j Δ + jWD j ξ Δ • jLin negative j ξ) Δ =
      jp * (((1 - jWeight j ξ) * (2 * jRL negative) + jWeight j ξ * (3 / 2) +
          2 * stD (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im) *
            ((jSide j * (2 * jRL negative - 3 / 2) * (ξ.1.re - jTau j) + -ξ.1.im) / -ξ.1.im)) * Δ.1.re ^ 2 +
        (-jSide j * (1 - jWeight j ξ) + 2 * stD (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im) *
            ((jSide j * (2 * jRL negative - 3 / 2) * (ξ.1.re - jTau j) + -ξ.1.im) / -ξ.1.im) *
            ((ξ.1.re - jTau j) / -ξ.1.im)) * Δ.1.re * Δ.1.im) +
        Δ.1.im ^ 2 + Δ.2.re ^ 2 / 2 + Δ.2.im ^ 2 := by
  have hH : -ξ.1.im ≠ 0 := by linarith
  unfold jPair mA mB jLin jWD
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
  generalize stD (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im) = d
  generalize jWeight j ξ = w
  generalize jRL negative = R
  generalize ξ.1.re - jTau j = X
  generalize hHd : -ξ.1.im = H at hH
  have hI : ξ.1.im = -H := by linarith
  rw [hI]
  cases j <;> simp only [jSide, Bool.false_eq_true, ite_false, ite_true] <;> field_simp <;> ring


/-- Bounds in the blend cone: where the cutoff moves, `|X| ≤ H/2` and `1/2 ≤ k ≤ 5`. -/
theorem cone_bounds (negative j : Bool) {X H : ℝ} (hH : 0 < H) (hd : stD (2 * jSide j * X / H) ≠ 0) :
    |X| ≤ H / 2 ∧ 1 / 2 ≤ (jSide j * (2 * jRL negative - 3 / 2) * X + H) / H ∧
      (jSide j * (2 * jRL negative - 3 / 2) * X + H) / H ≤ 5 := by
  obtain ⟨h0, h1⟩ := stD_support hd
  have hs := abs_jSide j
  have hss := jSide_sq j
  have hsX0 : 0 ≤ jSide j * X := by
    have : 0 ≤ 2 * (jSide j * X) / H := by rw [show 2 * (jSide j * X) = 2 * jSide j * X by ring]; exact h0
    rw [div_nonneg_iff] at this
    rcases this with ⟨a, _⟩ | ⟨_, b⟩
    · linarith
    · linarith
  have hsX1 : jSide j * X ≤ H / 2 := by
    have : 2 * (jSide j * X) / H ≤ 1 := by rw [show 2 * (jSide j * X) = 2 * jSide j * X by ring]; exact h1
    rw [div_le_one hH] at this; linarith
  have hXabs : |X| = jSide j * X := by
    have : |X| = |jSide j * X| := by rw [abs_mul, hs, one_mul]
    rw [this, abs_of_nonneg hsX0]
  obtain ⟨hR1, hR2⟩ := jRL_bounds negative
  have hπ := Real.pi_le_four
  refine ⟨by rw [hXabs]; exact hsX1, ?_, ?_⟩
  · rw [le_div_iff₀ hH]
    have : jSide j * (2 * jRL negative - 3 / 2) * X = (2 * jRL negative - 3 / 2) * (jSide j * X) := by ring
    rw [this]
    nlinarith
  · rw [div_le_iff₀ hH]
    have : jSide j * (2 * jRL negative - 3 / 2) * X = (2 * jRL negative - 3 / 2) * (jSide j * X) := by ring
    rw [this]
    nlinarith

/-- **Uniform positivity of the paired line derivative** at every parent point satisfying the soft estimates. -/
theorem line_pos (negative j : Bool) {ξ : ℂ × ℂ} (him : ξ.1.im < 0)
    (hA' : ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖ ≤ jε)
    (hB' : ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖ ≤ jε)
    (hT : ‖(jOut negative j ξ - jLocal negative j ξ) - jLin negative j ξ‖ ≤ 2 * jε * ‖ξ.1 - (jTau j : ℂ)‖)
    (Δ : ℂ × ℂ) :
    jp / 8 * nsq Δ ≤ jPair jp j (fderiv ℝ (jLocal negative j) ξ Δ + (jWeight j ξ • (fderiv ℝ (jOut negative j) ξ Δ -
      fderiv ℝ (jLocal negative j) ξ Δ) + jWD j ξ Δ • (jOut negative j ξ - jLocal negative j ξ))) Δ := by
  set w := jWeight j ξ with hw
  set VA := fderiv ℝ (jLocal negative j) ξ Δ - mA negative j Δ with hVA
  set VB := fderiv ℝ (jOut negative j) ξ Δ - mB j Δ with hVB
  set R := (jOut negative j ξ - jLocal negative j ξ) - jLin negative j ξ with hR
  set W := jWD j ξ Δ with hW
  have hH : 0 < -ξ.1.im := by linarith
  have hwm := jWeight_mem j ξ
  have hnVA : ‖VA‖ ≤ jε * ‖Δ‖ := by
    have : VA = (fderiv ℝ (jLocal negative j) ξ - LA negative j) Δ := by
      rw [hVA, show (fderiv ℝ (jLocal negative j) ξ - LA negative j) Δ =
        fderiv ℝ (jLocal negative j) ξ Δ - LA negative j Δ from rfl, LA_apply]
    rw [this]
    exact ((fderiv ℝ (jLocal negative j) ξ - LA negative j).le_opNorm Δ).trans (by gcongr)
  have hnVB : ‖VB‖ ≤ jε * ‖Δ‖ := by
    have : VB = (fderiv ℝ (jOut negative j) ξ - LB negative j) Δ := by
      rw [hVB, show (fderiv ℝ (jOut negative j) ξ - LB negative j) Δ =
        fderiv ℝ (jOut negative j) ξ Δ - LB negative j Δ from rfl, LB_apply]
    rw [this]
    exact ((fderiv ℝ (jOut negative j) ξ - LB negative j).le_opNorm Δ).trans (by gcongr)
  -- decomposition into model and error
  have hdec : fderiv ℝ (jLocal negative j) ξ Δ + (w • (fderiv ℝ (jOut negative j) ξ Δ -
      fderiv ℝ (jLocal negative j) ξ Δ) + W • (jOut negative j ξ - jLocal negative j ξ)) =
      ((1 - w) • mA negative j Δ + w • mB j Δ + W • jLin negative j ξ) + ((1 - w) • VA + w • VB + W • R) := by
    rw [hVA, hVB, hR]; module
  rw [hdec, jPair_add, main_eq negative j ξ Δ him]
  set d := stD (2 * jSide j * (ξ.1.re - jTau j) / -ξ.1.im) with hd
  set k := (jSide j * (2 * jRL negative - 3 / 2) * (ξ.1.re - jTau j) + -ξ.1.im) / -ξ.1.im with hk
  set X := ξ.1.re - jTau j with hX
  have hd0 : 0 ≤ d := stD_nonneg _
  have hdB : d ≤ jB := stD_le_jB _
  obtain ⟨hR1, hR2⟩ := jRL_bounds negative
  -- bounds depending on whether the cutoff moves
  have hcases : (0 ≤ 2 * d * k) ∧ |-jSide j * (1 - w) + 2 * d * k * (X / -ξ.1.im)| ≤ jC1 ∧
      |W| * ‖R‖ ≤ 9 * jB * jε * ‖Δ‖ := by
    by_cases hd' : d = 0
    · have hW0 : W = 0 := by rw [hW, jWD, ← hd, hd']; ring
      refine ⟨by rw [hd']; simp, ?_, by
        rw [hW0, abs_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) jB_nonneg) jε_pos.le) (norm_nonneg _)⟩
      rw [hd', mul_zero, zero_mul, zero_mul, add_zero, abs_mul, abs_neg, abs_jSide, one_mul,
        abs_of_nonneg (by linarith)]
      unfold jC1; linarith [jB_nonneg, hwm.1]
    · obtain ⟨hXH, hk1, hk5⟩ := cone_bounds negative j hH hd'
      rw [← hX] at hXH hk1 hk5
      rw [← hk] at hk1 hk5
      have hjB := jB_nonneg
      refine ⟨mul_nonneg (mul_nonneg (by norm_num) hd0) (by linarith), ?_, ?_⟩
      · have hXq : |X / -ξ.1.im| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]; linarith
        calc _ ≤ |-jSide j * (1 - w)| + |2 * d * k * (X / -ξ.1.im)| := abs_add_le _ _
          _ ≤ 1 + 2 * jB * 5 * (1 / 2) := by
            gcongr
            · rw [abs_mul, abs_neg, abs_jSide, one_mul, abs_of_nonneg (by linarith)]; linarith [hwm.1]
            · rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hd0, abs_of_nonneg (by linarith)]
              gcongr
          _ = jC1 := by unfold jC1; ring
      · have hWb : |W| ≤ 3 * jB * ‖Δ‖ / -ξ.1.im := by
          rw [hW, jWD, ← hd, abs_mul, abs_neg, abs_of_nonneg hd0, abs_div, abs_of_pos (by positivity : 0 < (-ξ.1.im) ^ 2)]
          have h1 := abs_re_le_prod Δ
          have h2 := abs_im_le_prod Δ
          have hnum : |2 * jSide j * (Δ.1.re * -ξ.1.im + X * Δ.1.im)| ≤ 3 * ‖Δ‖ * -ξ.1.im := by
            rw [abs_mul, abs_mul, abs_two, abs_jSide, mul_one]
            calc 2 * |Δ.1.re * -ξ.1.im + X * Δ.1.im| ≤ 2 * (|Δ.1.re| * -ξ.1.im + |X| * |Δ.1.im|) := by
                  gcongr
                  calc _ ≤ |Δ.1.re * -ξ.1.im| + |X * Δ.1.im| := abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hH]
              _ ≤ 2 * (‖Δ‖ * -ξ.1.im + (-ξ.1.im / 2) * ‖Δ‖) := by gcongr
              _ = 3 * ‖Δ‖ * -ξ.1.im := by ring
          calc d * (|2 * jSide j * (Δ.1.re * -ξ.1.im + X * Δ.1.im)| / (-ξ.1.im) ^ 2) ≤
                jB * (3 * ‖Δ‖ * -ξ.1.im / (-ξ.1.im) ^ 2) := by gcongr
            _ = 3 * jB * ‖Δ‖ / -ξ.1.im := by field_simp
        have hRb : ‖R‖ ≤ 3 * jε * -ξ.1.im := by
          have hn : ‖ξ.1 - (jTau j : ℂ)‖ ≤ |X| + |ξ.1.im| := by
            have := norm_le_re_im (ξ.1 - (jTau j : ℂ))
            simpa [hX] using this
          rw [abs_of_neg him] at hn
          calc ‖R‖ ≤ 2 * jε * ‖ξ.1 - (jTau j : ℂ)‖ := hT
            _ ≤ 2 * jε * (-ξ.1.im / 2 + -ξ.1.im) := by have := jε_pos; gcongr; linarith
            _ = 3 * jε * -ξ.1.im := by ring
        calc |W| * ‖R‖ ≤ (3 * jB * ‖Δ‖ / -ξ.1.im) * (3 * jε * -ξ.1.im) := by
              gcongr
          _ = 9 * jB * jε * ‖Δ‖ := by have hne : ξ.1.im ≠ 0 := by linarith
                                      field_simp; ring
  obtain ⟨he, hcr, hWR⟩ := hcases
  have hmain := model_pos (a := (1 - w) * (2 * jRL negative) + w * (3 / 2)) (e := 2 * d * k)
    (cr := -jSide j * (1 - w) + 2 * d * k * (X / -ξ.1.im)) (C₁ := jC1) (d₁ := Δ.1.re) (d₂ := Δ.1.im)
    (d₃ := Δ.2.re) (d₄ := Δ.2.im) jp_pos jC1_ge le_rfl (by nlinarith [hwm.1, hwm.2]) he hcr
  -- the error
  have herr : |jPair jp j ((1 - w) • VA + w • VB + W • R) Δ| ≤ jp / 8 * nsq Δ := by
    have hE : ‖(1 - w) • VA + w • VB + W • R‖ ≤ jε * ‖Δ‖ + 9 * jB * jε * ‖Δ‖ := by
      calc _ ≤ ‖(1 - w) • VA‖ + ‖w • VB‖ + ‖W • R‖ := norm_add₃_le
        _ = (1 - w) * ‖VA‖ + w * ‖VB‖ + |W| * ‖R‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hwm.2]), Real.norm_of_nonneg hwm.1,
            Real.norm_eq_abs]
        _ ≤ (1 - w) * (jε * ‖Δ‖) + w * (jε * ‖Δ‖) + 9 * jB * jε * ‖Δ‖ := by
          gcongr
          · linarith [hwm.2]
          · exact hwm.1
        _ = _ := by ring
    have h4 := abs_jPair_le jp_pos.le jp_le j ((1 - w) • VA + w • VB + W • R) Δ
    have hsq := norm_sq_le_nsq Δ
    have hjε : (4 + 36 * jB) * jε = jp / 8 := by
      unfold jε; have := jB_nonneg; field_simp
    calc _ ≤ 4 * ‖(1 - w) • VA + w • VB + W • R‖ * ‖Δ‖ := h4
      _ ≤ 4 * (jε * ‖Δ‖ + 9 * jB * jε * ‖Δ‖) * ‖Δ‖ := by gcongr
      _ = (4 + 36 * jB) * jε * ‖Δ‖ ^ 2 := by ring
      _ ≤ (4 + 36 * jB) * jε * nsq Δ := by have := jε_pos; have := jB_nonneg; gcongr
      _ = jp / 8 * nsq Δ := by rw [hjε]
  have := neg_abs_le (jPair jp j ((1 - w) • VA + w • VB + W • R) Δ)
  have hp := jp_pos
  unfold nsq at herr hmain ⊢
  nlinarith


/-! ### The parent box -/

/-- The open parent half of the junction source. -/
def jPar (δ η : ℝ) (j : Bool) : Set (ℂ × ℂ) := jSrc δ η j ∩ {q | q.1.im < 0}

theorem convex_jSrc (δ η : ℝ) (j : Bool) : Convex ℝ (jSrc δ η j) := by
  have h1 : Convex ℝ {q : ℂ × ℂ | |q.1.re - jTau j| < η} := by
    have : {q : ℂ × ℂ | |q.1.re - jTau j| < η} = (fun q : ℂ × ℂ => q.1.re) ⁻¹' Ioo (jTau j - η) (jTau j + η) := by
      ext q; simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt]; constructor <;> intro h <;> constructor <;>
        linarith [h.1, h.2]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage ((Complex.reLm).comp (LinearMap.fst ℝ ℂ ℂ))
  have h2 : Convex ℝ {q : ℂ × ℂ | |q.1.im| < η} := by
    have : {q : ℂ × ℂ | |q.1.im| < η} = (fun q : ℂ × ℂ => q.1.im) ⁻¹' Ioo (-η) η := by
      ext q; simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage ((Complex.imLm).comp (LinearMap.fst ℝ ℂ ℂ))
  have h3 : Convex ℝ {q : ℂ × ℂ | ‖q.2‖ < δ} := by
    have : {q : ℂ × ℂ | ‖q.2‖ < δ} = (LinearMap.snd ℝ ℂ ℂ) ⁻¹' ball (0 : ℂ) δ := by ext q; simp
    rw [this]
    exact (convex_ball (0 : ℂ) δ).linear_preimage (LinearMap.snd ℝ ℂ ℂ)
  exact h1.inter (h2.inter h3)

theorem convex_jPar (δ η : ℝ) (j : Bool) : Convex ℝ (jPar δ η j) := by
  refine (convex_jSrc δ η j).inter ?_
  have : {q : ℂ × ℂ | q.1.im < 0} = (fun q : ℂ × ℂ => q.1.im) ⁻¹' Iio 0 := rfl
  rw [this]
  exact (convex_Iio 0).linear_preimage ((Complex.imLm).comp (LinearMap.fst ℝ ℂ ℂ))

theorem isOpen_jSrc (δ η : ℝ) (j : Bool) : IsOpen (jSrc δ η j) := by
  have hre : Continuous (fun q : ℂ × ℂ => |q.1.re - jTau j|) := by fun_prop
  have him : Continuous (fun q : ℂ × ℂ => |q.1.im|) := by fun_prop
  exact (isOpen_lt hre continuous_const).inter ((isOpen_lt him continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))

theorem isOpen_jPar (δ η : ℝ) (j : Bool) : IsOpen (jPar δ η j) :=
  (isOpen_jSrc δ η j).inter (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)

theorem jSrc_norm_lt {δ η : ℝ} {j : Bool} {q : ℂ × ℂ} (hq : q ∈ jSrc δ η j) : ‖q.1 - (jTau j : ℂ)‖ < 2 * η := by
  have := norm_le_re_im (q.1 - (jTau j : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  linarith [hq.1, hq.2.1]

/-- **The analytic box.** For `δ < 1/16` there is `η > 0` such that on the parent box every point satisfies the
soft estimates with constant `jε` and the Taylor estimate. -/
theorem exists_box (negative j : Bool) {δ : ℝ} (hδ : δ < 1 / 16) :
    ∃ η : ℝ, 0 < η ∧ ∀ ξ ∈ jSrc δ η j,
      ξ ∈ goodL negative ∧ ξ ∈ goodB j ∧ ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖ ≤ jε ∧
        ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖ ≤ jε ∧
        ‖(jOut negative j ξ - jLocal negative j ξ) - jLin negative j ξ‖ ≤ 2 * jε * ‖ξ.1 - (jTau j : ℂ)‖ := by
  obtain ⟨η, hη, hsoft⟩ := soft_estimates negative j hδ jε_pos
  refine ⟨η / 2, half_pos hη, fun ξ hξ => ?_⟩
  have h1 : ‖ξ.1 - (jTau j : ℂ)‖ < η := by have := jSrc_norm_lt hξ; linarith
  have h2 : ‖ξ.2‖ ≤ δ := hξ.2.2.le
  obtain ⟨g1, g2, g3, g4⟩ := hsoft ξ h1 h2
  exact ⟨g1, g2, g3.le, g4.le, taylor_est negative j hδ hsoft ξ h1 h2⟩


/-- The box hypothesis delivered by `exists_box`. -/
def JBox (negative j : Bool) (δ η : ℝ) : Prop :=
  ∀ ξ ∈ jSrc δ η j, ξ ∈ goodL negative ∧ ξ ∈ goodB j ∧ ‖fderiv ℝ (jLocal negative j) ξ - LA negative j‖ ≤ jε ∧
    ‖fderiv ℝ (jOut negative j) ξ - LB negative j‖ ≤ jε ∧
    ‖(jOut negative j ξ - jLocal negative j ξ) - jLin negative j ξ‖ ≤ 2 * jε * ‖ξ.1 - (jTau j : ℂ)‖

theorem cda_jWeight (j : Bool) {ξ : ℂ × ℂ} (him : ξ.1.im < 0) : ContDiffAt ℝ ∞ (jWeight j) ξ := by
  have hq : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => 2 * jSide j * (q.1.re - jTau j) / -q.1.im) ξ :=
    ((contDiffAt_const.mul (contDiff_re_fst.contDiffAt.sub contDiffAt_const)).div
      contDiff_im_fst.contDiffAt.neg (by linarith))
  unfold jWeight
  exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp ξ hq)

theorem cda_jPolar (negative j : Bool) {ξ : ℂ × ℂ} (him : ξ.1.im < 0) (hL : ξ ∈ goodL negative) (hB : ξ ∈ goodB j) :
    ContDiffAt ℝ ∞ (jPolar negative j) ξ := by
  have hA := cda_jLocal negative j hL
  have hO := cda_jOut negative j hB
  have hw := cda_jWeight j him
  unfold jPolar
  exact hA.add (hw.smul (hO.sub hA))

theorem line_deriv_at (negative j : Bool) {ξ' Δ : ℂ × ℂ} {t : ℝ} (him : (ξ' + t • Δ).1.im < 0)
    (hL : ξ' + t • Δ ∈ goodL negative) (hB : ξ' + t • Δ ∈ goodB j) :
    HasDerivAt (fun s : ℝ => jPair jp j (jPolar negative j (ξ' + s • Δ)) Δ)
      (jPair jp j (fderiv ℝ (jLocal negative j) (ξ' + t • Δ) Δ + (jWeight j (ξ' + t • Δ) •
        (fderiv ℝ (jOut negative j) (ξ' + t • Δ) Δ - fderiv ℝ (jLocal negative j) (ξ' + t • Δ) Δ) +
          jWD j (ξ' + t • Δ) Δ • (jOut negative j (ξ' + t • Δ) - jLocal negative j (ξ' + t • Δ)))) Δ) t := by
  have h := hasDerivAt_jPair (p₁ := jp) (j := j) (Δ := Δ) (hasDerivAt_jPolar_line negative j him hL hB Δ)
  have h' := h
  rw [show (0 : ℝ) = t - t from (sub_self t).symm] at h'
  have h2 := h'.comp_sub_const t t
  convert h2 using 1
  funext s
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- **Strong monotonicity of the cone-smoothed collar** on the open parent box. -/
theorem strong_mono (negative j : Bool) {δ η : ℝ} (hbox : JBox negative j δ η) {ξ ξ' : ℂ × ℂ}
    (hξ : ξ ∈ jPar δ η j) (hξ' : ξ' ∈ jPar δ η j) :
    jp / 8 * nsq (ξ - ξ') ≤ jPair jp j (jPolar negative j ξ - jPolar negative j ξ') (ξ - ξ') := by
  set Δ := ξ - ξ' with hΔ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ξ' + t • Δ ∈ jPar δ η j := by
    intro t ht
    have : ξ' + t • Δ = (1 - t) • ξ' + t • ξ := by rw [hΔ, smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact convex_jPar δ η j hξ' hξ (by linarith [ht.2]) ht.1 (by ring)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => jPair jp j (jPolar negative j (ξ' + s • Δ)) Δ)
      (jPair jp j (fderiv ℝ (jLocal negative j) (ξ' + t • Δ) Δ + (jWeight j (ξ' + t • Δ) •
        (fderiv ℝ (jOut negative j) (ξ' + t • Δ) Δ - fderiv ℝ (jLocal negative j) (ξ' + t • Δ) Δ) +
          jWD j (ξ' + t • Δ) Δ • (jOut negative j (ξ' + t • Δ) - jLocal negative j (ξ' + t • Δ)))) Δ) t := by
    intro t ht
    obtain ⟨g1, g2, -, -, -⟩ := hbox _ (hseg t ht).1
    exact line_deriv_at negative j (hseg t ht).2 g1 g2
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => jPair jp j (jPolar negative j (ξ' + s • Δ)) Δ)
    _ zero_lt_one (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  obtain ⟨g1, g2, g3, g4, g5⟩ := hbox _ (hseg c hcI).1
  have hpos := line_pos negative j (hseg c hcI).2 g3 g4 g5 Δ
  rw [hceq] at hpos
  simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at hpos
  rw [jPair_sub]
  have : ξ' + Δ = ξ := by rw [hΔ]; abel
  rw [this] at hpos
  exact hpos

theorem injOn_jPolar (negative j : Bool) {δ η : ℝ} (hbox : JBox negative j δ η) :
    InjOn (jPolar negative j) (jPar δ η j) := by
  intro ξ hξ ξ' hξ' he
  have h := strong_mono negative j hbox hξ hξ'
  rw [he, sub_self] at h
  have h0 : jPair jp j (0 : ℂ × ℂ) (ξ - ξ') = 0 := by unfold jPair; simp
  rw [h0] at h
  have hn : 0 ≤ nsq (ξ - ξ') := by unfold nsq; positivity
  have : nsq (ξ - ξ') = 0 := by nlinarith [jp_pos]
  exact sub_eq_zero.mp (nsq_eq_zero this)

theorem isInvertible_jPolar (negative j : Bool) {δ η : ℝ} (hbox : JBox negative j δ η) {ξ : ℂ × ℂ}
    (hξ : ξ ∈ jPar δ η j) : (fderiv ℝ (jPolar negative j) ξ).IsInvertible := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hbox ξ hξ.1
  have hd := (cda_jPolar negative j hξ.2 g1 g2).differentiableAt (by simp)
  have hker : ∀ Δ, fderiv ℝ (jPolar negative j) ξ Δ = 0 → Δ = 0 := by
    intro Δ hΔ
    have hl := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line ξ Δ) (by simp)
    have hl2 := hasDerivAt_jPolar_line negative j hξ.2 g1 g2 Δ
    have huniq := hl.unique hl2
    have hpos := line_pos negative j hξ.2 g3 g4 g5 Δ
    rw [← huniq] at hpos
    change jp / 8 * nsq Δ ≤ jPair jp j ((fderiv ℝ (jPolar negative j) ξ) Δ) Δ at hpos
    rw [show (fderiv ℝ (jPolar negative j) ξ) Δ = 0 from hΔ] at hpos
    have h0 : jPair jp j (0 : ℂ × ℂ) Δ = 0 := by unfold jPair; simp
    rw [h0] at hpos
    have hn : 0 ≤ nsq Δ := by unfold nsq; positivity
    exact nsq_eq_zero (by nlinarith [jp_pos])
  have hinj : Injective (fderiv ℝ (jPolar negative j) ξ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) := by
    intro a b hab
    have : fderiv ℝ (jPolar negative j) ξ (a - b) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp (hker _ this)
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (jPolar negative j) ξ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hinj).toContinuousLinearEquiv,
    by ext x <;> rfl⟩

end Poincare4D.ThreeStageSmoothAtlas
