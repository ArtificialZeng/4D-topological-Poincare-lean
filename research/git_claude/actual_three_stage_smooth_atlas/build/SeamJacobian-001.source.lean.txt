import SeamTarget

/-!
# Corrected seam, leaf: the outside base curve is a local diffeomorphism on the attaching strip

`gammaJacobian_holds : gammaJacobianTarget`.

The original outside base curve is
`gamma t u = (1 − 2t)(1 + 2h − pR(1 + 5h) sin(u/2)) + i(pR(1 + 3h) cos(u/2) − 4uh²)`, with `h = t(1 − t)`.

- **Partial derivatives.** The four partials are computed explicitly (`hasDerivAt_gammaX_t`, …).
- **Determinant.** It decomposes as
  `F₁·F₂ + T₂` (`jac_eq`), with
  - `F₁ = 12h + (3/4)S(1 − 10h)`;
  - `F₂ = (1 + 3h)S/8 + 4h²`;
  - `T₂ = (1 − 4h)(1 + 5h)C(3C/4 − 8uh)/8`.

  This identity was checked symbolically before the Lean proof.
- **Positivity on `t ∈ [0, 1]`, `|u| < 1/16` (`jac_pos`).** Here `|S| ≤ 1/32` and `C ≥ 31/32`.
  - For `h ≤ 1/24`, the remainder `T₂` dominates `|F₁F₂|`.
  - For `h > 1/24`, both factors are positive.
- **Invertibility.** The `fderiv` sends `(1, 0)` and `(0, 1)` to the partials, so its kernel is trivial. It is
  therefore a continuous linear equivalence `ℝ² ≃ ℂ`.

Every actual attaching radius is `< width ≤ gap/2 = 1/16` (`seamRadius_lt`), so the whole attaching strip
lies in the region where `gamma` is a local diffeomorphism.

The corridor bound `gamma_mem_corridor` and the outside-arc reading of the periodic family
(`periodicFamily_outside`) are also proved here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Function
open scoped ContDiff
open GlobalSelfPlumbing (portRadius)
open BoundaryPeriodicOutside (gamma gammaX gammaY hump)

/-- The two factors and the remainder of the Jacobian determinant (with `S = sin(u/2)`, `C = cos(u/2)`). -/
def jacF1 (t S : ℝ) : ℝ := 12 * (t * (1 - t)) + 3 / 4 * S * (1 - 10 * (t * (1 - t)))
def jacF2 (t S : ℝ) : ℝ := (1 + 3 * (t * (1 - t))) * S / 8 + 4 * (t * (1 - t)) ^ 2
def jacT2 (t C u : ℝ) : ℝ :=
  (1 - 4 * (t * (1 - t))) * (1 + 5 * (t * (1 - t))) * C * (3 / 4 * C - 8 * u * (t * (1 - t))) / 8

theorem jac_pos {t S C u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hS : |S| ≤ 1 / 32) (hC0 : 31 / 32 ≤ C)
    (hC1 : C ≤ 1) (hu : |u| ≤ 1 / 16) : 0 < jacF1 t S * jacF2 t S + jacT2 t C u := by
  set h := t * (1 - t) with hh
  have h0 : 0 ≤ h := mul_nonneg ht0 (by linarith)
  have h1 : h ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  obtain ⟨hS0, hS1⟩ := abs_le.mp hS
  obtain ⟨hu0, hu1⟩ := abs_le.mp hu
  have huh : |8 * u * h| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    norm_num
    nlinarith [abs_nonneg u]
  obtain ⟨huh0, huh1⟩ := abs_le.mp huh
  have hT2fac : 0 < 3 / 4 * C - 8 * u * h := by linarith
  have hT2 : 0 ≤ jacT2 t C u := by
    unfold jacT2
    rw [← hh]
    have : 0 ≤ (1 - 4 * h) * (1 + 5 * h) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg (mul_nonneg this (by linarith : (0:ℝ) ≤ C)) hT2fac.le
    linarith
  unfold jacF1 jacF2
  rw [← hh]
  by_cases hsm : h ≤ 1 / 24
  · -- the remainder dominates
    have hT2' : 5 / 6 * (31 / 32) * (3 / 4 * (31 / 32) - 1 / 48) / 8 ≤ jacT2 t C u := by
      unfold jacT2
      rw [← hh]
      have e1 : 5 / 6 ≤ (1 - 4 * h) * (1 + 5 * h) := by nlinarith
      have e2 : 3 / 4 * (31 / 32) - 1 / 48 ≤ 3 / 4 * C - 8 * u * h := by
        have : |8 * u * h| ≤ 1 / 48 := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0]
          norm_num
          nlinarith [abs_nonneg u]
        linarith [(abs_le.mp this).2]
      have e3 : (0:ℝ) ≤ 3 / 4 * (31 / 32) - 1 / 48 := by norm_num
      have := mul_le_mul (mul_le_mul e1 hC0 (by norm_num) (by linarith)) e2 e3 (by nlinarith)
      linarith
    have hF1 : |12 * h + 3 / 4 * S * (1 - 10 * h)| ≤ 1 / 2 + 3 / 128 := by
      rw [abs_le]; constructor <;> nlinarith [abs_le.mp hS]
    have hF2 : |(1 + 3 * h) * S / 8 + 4 * h ^ 2| ≤ 9 / 2048 + 1 / 144 := by
      rw [abs_le]; constructor <;> nlinarith [abs_le.mp hS]
    have hprod : |(12 * h + 3 / 4 * S * (1 - 10 * h)) * ((1 + 3 * h) * S / 8 + 4 * h ^ 2)| ≤
        (1 / 2 + 3 / 128) * (9 / 2048 + 1 / 144) := by
      rw [abs_mul]; exact mul_le_mul hF1 hF2 (abs_nonneg _) (by norm_num)
    have := (abs_le.mp hprod).1
    norm_num at hT2' this ⊢
    linarith
  · -- both factors are positive
    push Not at hsm
    have hF1 : 0 < 12 * h + 3 / 4 * S * (1 - 10 * h) := by nlinarith
    have hF2 : 0 < (1 + 3 * h) * S / 8 + 4 * h ^ 2 := by nlinarith
    have := mul_pos hF1 hF2
    linarith

/-! ### Partial derivatives of the actual outside base curve -/

/-- `∂ₜ gammaX`. -/
def dXt (t u : ℝ) : ℝ :=
  -2 * (1 + 2 * (t * (1 - t)) - (portRadius + 5 * portRadius * (t * (1 - t))) * Real.sin (u / 2)) +
    (1 - 2 * t) * (2 * (1 - 2 * t) - 5 * portRadius * (1 - 2 * t) * Real.sin (u / 2))
/-- `∂ₜ gammaY`. -/
def dYt (t u : ℝ) : ℝ :=
  3 * portRadius * (1 - 2 * t) * Real.cos (u / 2) - 8 * u * (t * (1 - t)) * (1 - 2 * t)
/-- `∂ᵤ gammaX`. -/
def dXu (t u : ℝ) : ℝ := (1 - 2 * t) * (-((portRadius + 5 * portRadius * (t * (1 - t))) * (Real.cos (u / 2) / 2)))
/-- `∂ᵤ gammaY`. -/
def dYu (t u : ℝ) : ℝ :=
  -((portRadius + 3 * portRadius * (t * (1 - t))) * (Real.sin (u / 2) / 2)) - 4 * (t * (1 - t)) ^ 2

theorem hasDerivAt_hump (t : ℝ) : HasDerivAt hump (1 - 2 * t) t := by
  have := (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
  unfold hump
  convert this using 1
  all_goals (simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, dXt, dYt, dXu, dYu, hump]; (try push_cast); ring)

theorem hasDerivAt_gammaX_t (t u : ℝ) : HasDerivAt (fun s => gammaX s u) (dXt t u) t := by
  have hh := hasDerivAt_hump t
  have := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul (2 : ℝ))).mul
    (((hasDerivAt_const t (1 : ℝ)).add (hh.const_mul (2 : ℝ))).sub
      (((hasDerivAt_const t portRadius).add (hh.const_mul (5 * portRadius))).mul_const (Real.sin (u / 2))))
  unfold gammaX
  convert this using 1
  all_goals (simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, dXt, dYt, dXu, dYu, hump]; (try push_cast); ring)

theorem hasDerivAt_gammaY_t (t u : ℝ) : HasDerivAt (fun s => gammaY s u) (dYt t u) t := by
  have hh := hasDerivAt_hump t
  have := (((hasDerivAt_const t portRadius).add (hh.const_mul (3 * portRadius))).mul_const (Real.cos (u / 2))).sub
    ((hh.pow 2).const_mul (4 * u))
  unfold gammaY
  convert this using 1
  all_goals (simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, dXt, dYt, dXu, dYu, hump]; (try push_cast); ring)

theorem hasDerivAt_gammaX_u (t u : ℝ) : HasDerivAt (fun v => gammaX t v) (dXu t u) u := by
  have hs := ((hasDerivAt_id' u).div_const (2 : ℝ)).sin
  have := ((hs.const_mul (portRadius + 5 * portRadius * hump t)).const_sub
    (1 + 2 * hump t)).const_mul (1 - 2 * t)
  unfold gammaX
  convert this using 1
  all_goals (simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, dXt, dYt, dXu, dYu, hump]; (try push_cast); ring)

theorem hasDerivAt_gammaY_u (t u : ℝ) : HasDerivAt (fun v => gammaY t v) (dYu t u) u := by
  have hc := ((hasDerivAt_id' u).div_const (2 : ℝ)).cos
  have := (hc.const_mul (portRadius + 3 * portRadius * hump t)).sub
    (((hasDerivAt_id' u).const_mul (4 : ℝ)).mul_const (hump t ^ 2))
  unfold gammaY
  convert this using 1
  all_goals (simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, dXt, dYt, dXu, dYu, hump]; (try push_cast); ring)

theorem jac_eq (t u : ℝ) :
    dXt t u * dYu t u - dYt t u * dXu t u =
      jacF1 t (Real.sin (u / 2)) * jacF2 t (Real.sin (u / 2)) + jacT2 t (Real.cos (u / 2)) u := by
  unfold dXt dYu dYt dXu jacF1 jacF2 jacT2
  norm_num [portRadius]
  ring

theorem det_pos {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : |u| < 1 / 16) :
    0 < dXt t u * dYu t u - dYt t u * dXu t u := by
  rw [jac_eq]
  have hu2 : |u / 2| ≤ 1 / 32 := by rw [abs_div, abs_two]; linarith
  have hS : |Real.sin (u / 2)| ≤ 1 / 32 := (Real.abs_sin_le_abs).trans hu2
  have hC0 : 31 / 32 ≤ Real.cos (u / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := u / 2)
    have hsq : (u / 2) ^ 2 ≤ 1 / 1024 := by
      have := sq_abs (u / 2)
      nlinarith [abs_nonneg (u / 2)]
    linarith
  exact jac_pos ht.1 ht.2 hS hC0 (Real.cos_le_one _) hu.le

/-- `∂ₜ gamma`. -/
def gT (t u : ℝ) : ℂ := (dXt t u : ℂ) + Complex.I * (dYt t u : ℂ)
/-- `∂ᵤ gamma`. -/
def gU (t u : ℝ) : ℂ := (dXu t u : ℂ) + Complex.I * (dYu t u : ℂ)

theorem hasDerivAt_gamma_t (t u : ℝ) : HasDerivAt (fun s => gamma s u) (gT t u) t :=
  (hasDerivAt_gammaX_t t u).ofReal_comp.add ((hasDerivAt_gammaY_t t u).ofReal_comp.const_mul Complex.I)

theorem hasDerivAt_gamma_u (t u : ℝ) : HasDerivAt (fun v => gamma t v) (gU t u) u :=
  (hasDerivAt_gammaX_u t u).ofReal_comp.add ((hasDerivAt_gammaY_u t u).ofReal_comp.const_mul Complex.I)

theorem fderiv_gamma_isInvertible {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : |u| < 1 / 16) :
    (fderiv ℝ (fun p : ℝ × ℝ => gamma p.1 p.2) (t, u)).IsInvertible := by
  set G : ℝ × ℝ → ℂ := fun p => gamma p.1 p.2 with hGdef
  have hG : HasFDerivAt G (fderiv ℝ G (t, u)) (t, u) :=
    ((BoundaryPeriodicOutside.contDiff_gamma.differentiable (by simp)) (t, u)).hasFDerivAt
  set L := fderiv ℝ G (t, u) with hLdef
  have h1 : L (1, 0) = gT t u := by
    have hc : HasDerivAt (fun s : ℝ => ((s, u) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t u)
    have hcomp : HasDerivAt (G ∘ fun s : ℝ => ((s, u) : ℝ × ℝ)) (L ((1 : ℝ), (0 : ℝ))) t :=
      hG.comp_hasDerivAt t hc
    exact hcomp.unique (hasDerivAt_gamma_t t u)
  have h2 : L (0, 1) = gU t u := by
    have hc : HasDerivAt (fun v : ℝ => ((t, v) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) u :=
      (hasDerivAt_const u t).prodMk (hasDerivAt_id' u)
    have hcomp : HasDerivAt (G ∘ fun v : ℝ => ((t, v) : ℝ × ℝ)) (L ((0 : ℝ), (1 : ℝ))) u :=
      hG.comp_hasDerivAt u hc
    exact hcomp.unique (hasDerivAt_gamma_u t u)
  have hL : ∀ a b : ℝ, L (a, b) = a • gT t u + b • gU t u := by
    intro a b
    have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, h1, h2]
  have hdet := det_pos ht hu
  have hinj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    obtain ⟨a, b⟩ := x
    rw [hL] at hx
    have hre := congrArg Complex.re hx
    have him := congrArg Complex.im hx
    simp only [gT, gU, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
    have ha : a * (dXt t u * dYu t u - dYt t u * dXu t u) = 0 := by
      linear_combination (dYu t u) * hre - (dXu t u) * him
    have hb : b * (dXt t u * dYu t u - dYt t u * dXu t u) = 0 := by
      linear_combination (dXt t u) * him - (dYt t u) * hre
    have ha0 := (mul_eq_zero.mp ha).resolve_right hdet.ne'
    have hb0 := (mul_eq_zero.mp hb).resolve_right hdet.ne'
    rw [ha0, hb0]; rfl
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  let e := LinearMap.linearEquivOfInjective (L : ℝ × ℝ →ₗ[ℝ] ℂ) hinj hdim
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext x <;> rfl

theorem seamRadius_lt (n : ℕ) (sign : Fin n → Bool) (k : Fin n) :
    ExplicitFiniteGeneratorTubes.radius sign k < 1 / 16 := by
  have h1 := ExplicitFiniteGeneratorTubes.radius_lt sign k
  have h2 := ExplicitProtectedTube.radius_lt_width (sign k)
  have h3 : BoundaryPeriodicFamily.width ≤ BoundaryPeriodicLocal.gap / 2 := min_le_left _ _
  have h4 : BoundaryPeriodicLocal.gap / 2 = 1 / 16 := by
    norm_num [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.normalRadius, GlobalSelfPlumbing.portRadius]
  linarith

/-- **Leaf, proved at its exact frozen type.** -/
theorem gammaJacobian_holds : gammaJacobianTarget :=
  ⟨fun _ ht _ hu => fderiv_gamma_isInvertible ht hu, seamRadius_lt⟩

open Metric unitInterval
open DifferentialGeometry.Topology (loopCircle)

/-- The outside base curve stays in the generator corridor on the strip `|u| ≤ 1/16`. -/
theorem gamma_mem_corridor {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ 1 / 16) :
    gamma t u ∈ TwoKinkGeneratorTubes.corridor := by
  obtain ⟨ht0, ht1⟩ := ht
  set h := t * (1 - t) with hh
  have h0 : 0 ≤ h := mul_nonneg ht0 (by linarith)
  have h1 : h ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hS : |Real.sin (u / 2)| ≤ 1 / 32 := (Real.abs_sin_le_abs).trans (by rw [abs_div, abs_two]; linarith)
  have hC : |Real.cos (u / 2)| ≤ 1 := Real.abs_cos_le_one _
  obtain ⟨hS0, hS1⟩ := abs_le.mp hS
  obtain ⟨hC0, hC1⟩ := abs_le.mp hC
  obtain ⟨hu0, hu1⟩ := abs_le.mp hu
  have hsq : (1 - 2 * t) ^ 2 = 1 - 4 * h := by rw [hh]; ring
  have hkey : |(1 - 2 * t) * (1 + 2 * h)| ≤ 1 := by
    rw [abs_le]
    have hsq2 : ((1 - 2 * t) * (1 + 2 * h)) ^ 2 ≤ 1 := by
      rw [mul_pow, hsq]; nlinarith [sq_nonneg h]
    constructor <;> nlinarith [sq_nonneg ((1 - 2 * t) * (1 + 2 * h) - 1), sq_nonneg ((1 - 2 * t) * (1 + 2 * h) + 1)]
  have h12 : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  constructor
  · rw [BoundaryPeriodicOutside.gamma_re]
    unfold gammaX hump
    rw [← hh]
    have e : (1 - 2 * t) * (1 + 2 * h - (portRadius + 5 * portRadius * h) * Real.sin (u / 2)) =
        (1 - 2 * t) * (1 + 2 * h) - (1 - 2 * t) * ((portRadius + 5 * portRadius * h) * Real.sin (u / 2)) := by ring
    rw [e]
    have hb : |(1 - 2 * t) * ((portRadius + 5 * portRadius * h) * Real.sin (u / 2))| ≤ 1 / 32 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num [portRadius]; positivity : (0:ℝ) ≤ portRadius + 5 * portRadius * h)]
      have : portRadius + 5 * portRadius * h ≤ 1 := by norm_num [portRadius]; linarith
      calc |1 - 2 * t| * ((portRadius + 5 * portRadius * h) * |Real.sin (u / 2)|) ≤ 1 * (1 * (1 / 32)) := by
            gcongr
        _ = 1 / 32 := by norm_num
    calc |(1 - 2 * t) * (1 + 2 * h) - (1 - 2 * t) * ((portRadius + 5 * portRadius * h) * Real.sin (u / 2))|
        ≤ |(1 - 2 * t) * (1 + 2 * h)| + |(1 - 2 * t) * ((portRadius + 5 * portRadius * h) * Real.sin (u / 2))| :=
          abs_sub _ _
      _ < 11 / 8 := by linarith
  · rw [BoundaryPeriodicOutside.gamma_im]
    unfold gammaY hump
    rw [← hh]
    rw [abs_lt]
    norm_num [portRadius]
    constructor <;> nlinarith [mul_nonneg h0 h0, abs_nonneg u]

theorem arcParam_mem {τ : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) : 2 - 2 * τ ∈ unitInterval :=
  ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

/-- On the outside arc the original periodic family is the reversed outside family. -/
theorem periodicFamily_outside (negative : Bool) {τ : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 1)
    (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((τ : loopCircle), q) =
      BoundaryPeriodicFamily.outsideFamily negative (⟨2 - 2 * τ, arcParam_mem hτ⟩, q) := by
  have hτI : τ ∈ unitInterval := ⟨by linarith [hτ.1], hτ.2⟩
  have := BoundaryPeriodicFamily.periodicFamily_interval negative ⟨τ, hτI⟩ q
  simp only at this
  rw [this]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply]
  split_ifs with h
  · have hτ2 : τ = 1 / 2 := le_antisymm h hτ.1
    rw [show (⟨2 - 2 * τ, arcParam_mem hτ⟩ : unitInterval) = 1 from Subtype.ext (by simp [hτ2]; norm_num),
      ← BoundaryPeriodicFamily.faces_one negative q]
    change BoundaryPeriodicFamily.localFamily negative _ = _
    congr 2
    apply Subtype.ext
    simp [hτ2]
  · unfold ParametricCirclePasting.returnPath
    rw [Path.cast_coe, Path.symm_apply]
    change BoundaryPeriodicFamily.outsideFamily negative (_, q) = _
    congr 2
    apply Subtype.ext
    simp only [unitInterval.coe_symm_eq]
    ring

end Poincare4D.ThreeStageSmoothAtlas

