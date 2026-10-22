import ActualQR

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy

def normalLinear (a s τ : ℝ) (r : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun w := r * (((a*w.re+s*w.im : ℝ) : ℂ) + ((τ*w.im : ℝ) : ℂ)*Complex.I)
  map_add' := by
    intro x y
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  map_smul' := by
    intro c x
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.real_smul] <;> ring

def normalInverse (a s τ : ℝ) (r z : ℂ) : ℂ :=
  ((((z/r).re-s*((z/r).im/τ))/a : ℝ) : ℂ) + (((z/r).im/τ : ℝ) : ℂ)*Complex.I

theorem normal_inverse_left (a s τ : ℝ) (r : ℂ)
    (ha : a ≠ 0) (hτ : τ ≠ 0) (hr : r ≠ 0) (w : ℂ) :
    normalInverse a s τ r (normalLinear a s τ r w) = w := by
  have hdiv : normalLinear a s τ r w / r =
      (((a*w.re+s*w.im : ℝ) : ℂ) + ((τ*w.im : ℝ) : ℂ)*Complex.I) := by
    change r * _ / r = _
    exact mul_div_cancel_left₀ _ hr
  unfold normalInverse
  rw [hdiv]
  apply Complex.ext <;> simp [ha,hτ] <;> field_simp <;> ring

theorem normal_inverse_right (a s τ : ℝ) (r : ℂ)
    (ha : a ≠ 0) (hτ : τ ≠ 0) (hr : r ≠ 0) (z : ℂ) :
    normalLinear a s τ r (normalInverse a s τ r z) = z := by
  change r * _ = z
  have he : (((a*(normalInverse a s τ r z).re+s*(normalInverse a s τ r z).im : ℝ) : ℂ) +
      ((τ*(normalInverse a s τ r z).im : ℝ) : ℂ)*Complex.I) = z/r := by
    apply Complex.ext <;> simp [normalInverse,ha,hτ] <;> field_simp <;> ring
  rw [he]
  exact mul_div_cancel₀ _ hr

def normalEquiv (a s τ : ℝ) (r : ℂ) (ha : a ≠ 0) (hτ : τ ≠ 0) (hr : r ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (show ℂ ≃ₗ[ℝ] ℂ from
    { normalLinear a s τ r with
      invFun := normalInverse a s τ r
      left_inv := normal_inverse_left a s τ r ha hτ hr
      right_inv := normal_inverse_right a s τ r ha hτ hr }).toContinuousLinearEquiv

theorem normalEquiv_apply (a s τ : ℝ) (r : ℂ) (ha : a ≠ 0) (hτ : τ ≠ 0) (hr : r ≠ 0) (w : ℂ) :
    normalEquiv a s τ r ha hτ hr w =
      r * (((a*w.re+s*w.im : ℝ) : ℂ) + ((τ*w.im : ℝ) : ℂ)*Complex.I) := rfl

theorem normalEquiv_symm_apply (a s τ : ℝ) (r : ℂ) (ha : a ≠ 0) (hτ : τ ≠ 0) (hr : r ≠ 0) (w : ℂ) :
    (normalEquiv a s τ r ha hτ hr).symm w = normalInverse a s τ r w := rfl

/-- Joint real smoothness of both actual directions, with explicitly proved
nonzero scalar coefficients, rather than an inverse-smoothness success input. -/
theorem normalEquiv_joint_smooth (a s τ : ℝ → ℝ) (r : ℝ → ℂ)
    (ha : ContDiff ℝ ∞ a) (hs : ContDiff ℝ ∞ s) (hτ : ContDiff ℝ ∞ τ) (hr : ContDiff ℝ ∞ r)
    (han : ∀ t, a t ≠ 0) (hτn : ∀ t, τ t ≠ 0) (hrn : ∀ t, r t ≠ 0) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => normalEquiv (a p.1) (s p.1) (τ p.1) (r p.1)
      (han p.1) (hτn p.1) (hrn p.1) p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => (normalEquiv (a p.1) (s p.1) (τ p.1) (r p.1)
      (han p.1) (hτn p.1) (hrn p.1)).symm p.2) := by
  constructor
  · simp_rw [normalEquiv_apply]
    have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
    have hx := ((ha.comp contDiff_fst).mul hre).add ((hs.comp contDiff_fst).mul him)
    have hy := (hτ.comp contDiff_fst).mul him
    exact (hr.comp contDiff_fst).mul ((Complex.ofRealCLM.contDiff.comp hx).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const))
  · simp_rw [normalEquiv_symm_apply]
    unfold normalInverse
    have hq : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2 / r p.1) :=
      by simpa only [div_eq_mul_inv] using!
        (show ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2) from contDiff_snd).mul
          ((hr.comp contDiff_fst).inv (fun p => hrn p.1))
    have hy : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.2 / r p.1).im / τ p.1) :=
      (Complex.imCLM.contDiff.comp hq).div (hτ.comp contDiff_fst) (fun p => hτn p.1)
    have hx : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
        ((p.2 / r p.1).re - s p.1 * ((p.2 / r p.1).im / τ p.1)) / a p.1) :=
      ((Complex.reCLM.contDiff.comp hq).sub ((hs.comp contDiff_fst).mul hy)).div
        (ha.comp contDiff_fst) (fun p => han p.1)
    exact (Complex.ofRealCLM.contDiff.comp hx).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)

end Poincare4D.ActualTriangularPlumbingIsotopy
