import SmoothInverseTarget

/-! # CL-RESUME-C3-SOURCE-SMOOTH-INVERSE: the proof

1. **Smoothness.** `originalBoundaryCurve m s r = R · exp ((π · radialLocalTime s r) I)` (root's `originalBoundaryCurve_exp`),
   and `radialLocalTime` is affine. So the collar `(1 + t) • curve r` is `C^∞`.
2. **Invertible derivative on `{-1 < t}`.** Root's `originalSourceCollar_det` gives
   `det (fderiv (1,0), fderiv (0,1)) = (1+t) · speed · R² > 0`, using `originalBoundarySpeed_pos` and `outerRadius_pos`.
   - A real `2×2` determinant `≠ 0` makes `fderiv : ℝ² → ℂ` injective (`fderiv_injective`).
   - With `finrank ℝ (ℝ × ℝ) = 2 = finrank ℝ ℂ` it is a continuous linear equivalence (`collarDerivEquiv`).
3. **Inverse function theorem** (pinned Mathlib). `ContDiffAt.toOpenPartialHomeomorph` gives a local
   homeomorphism `e₀ = originalSourceCollar` around `x`. It is restricted to the open set `{-1 < t}`, so the derivative is
   invertible at EVERY source point. Then `OpenPartialHomeomorph.contDiffAt_symm` makes `e.symm` smooth at every target
   point.

There is no diffeomorphism or rank hypothesis: the rank comes from root's computed determinant. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3SourceSmoothInverse
open Set Metric Function Topology
open scoped ContDiff
open ActualOriginalC3TransverseAssembly

/-- The original boundary curve is `C^∞`, by root's exp formula. -/
theorem originalBoundaryCurve_contDiff (m : ℕ) (sign : Bool) : ContDiff ℝ ∞ (originalBoundaryCurve m sign) := by
  rw [show originalBoundaryCurve m sign = fun r => (FiniteKinkPorts.outerRadius m : ℂ) *
      Complex.exp ((Real.pi * ActualThirdCoreTrack.radialLocalTime sign r : ℝ) * Complex.I) from
    funext (originalBoundaryCurve_exp m sign)]
  have hτ : ContDiff ℝ ∞ (fun r : ℝ => Real.pi * ActualThirdCoreTrack.radialLocalTime sign r) := by
    unfold ActualThirdCoreTrack.radialLocalTime ActualThirdCoreTrack.radialLongitudinal
    fun_prop
  exact contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hτ).mul contDiff_const))

/-- **The ORIGINAL source collar is `C^∞`.** -/
theorem originalSourceCollar_contDiff (m : ℕ) (sign : Bool) : ContDiff ℝ ∞ (originalSourceCollar m sign) :=
  (contDiff_const.add contDiff_fst).smul ((originalBoundaryCurve_contDiff m sign).comp contDiff_snd)

/-- A nonzero real determinant makes a linear map `ℝ² → ℂ` injective. -/
theorem injective_of_det_ne_zero (L : (ℝ × ℝ) →L[ℝ] ℂ) (h : sourcePlaneDet (L (1,0)) (L (0,1)) ≠ 0) :
    Injective L := by
  rw [← LinearMap.coe_toContinuousLinearMap' L] at *
  apply (injective_iff_map_eq_zero L).mpr
  intro v hv
  have hsplit : v = v.1 • ((1:ℝ),(0:ℝ)) + v.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul] at hv
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at hre him
  unfold sourcePlaneDet at h
  have h1 : v.1 * ((L (1,0)).re * (L (0,1)).im - (L (1,0)).im * (L (0,1)).re) = 0 := by
    linear_combination (L (0,1)).im * hre - (L (0,1)).re * him
  have h2 : v.2 * ((L (1,0)).re * (L (0,1)).im - (L (1,0)).im * (L (0,1)).re) = 0 := by
    linear_combination (L (1,0)).re * him - (L (1,0)).im * hre
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_right h) ((mul_eq_zero.mp h2).resolve_right h)

/-- On `{-1 < t}` the derivative of the ORIGINAL collar is injective (root's determinant). -/
theorem fderiv_injective (m : ℕ) (sign : Bool) {y : ℝ × ℝ} (hy : -1 < y.1) :
    Injective (fderiv ℝ (originalSourceCollar m sign) y) := by
  apply injective_of_det_ne_zero
  rw [originalSourceCollar_det]
  exact (mul_pos (mul_pos (by linarith) (originalBoundarySpeed_pos sign))
    (sq_pos_of_pos (FiniteKinkPorts.outerRadius_pos m))).ne'

theorem finrank_eq : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
  rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

/-- The derivative as a continuous linear equivalence. -/
def collarDerivEquiv (m : ℕ) (sign : Bool) {y : ℝ × ℝ} (hy : -1 < y.1) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  ((fderiv ℝ (originalSourceCollar m sign) y).toLinearMap.linearEquivOfInjective
    (fderiv_injective m sign hy) finrank_eq).toContinuousLinearEquiv

theorem collarDerivEquiv_coe (m : ℕ) (sign : Bool) {y : ℝ × ℝ} (hy : -1 < y.1) :
    ((collarDerivEquiv m sign hy : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ (originalSourceCollar m sign) y := by
  ext v <;> rfl

theorem hasFDerivAt_equiv (m : ℕ) (sign : Bool) {y : ℝ × ℝ} (hy : -1 < y.1) :
    HasFDerivAt (originalSourceCollar m sign)
      ((collarDerivEquiv m sign hy : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) y := by
  rw [collarDerivEquiv_coe]
  exact ((originalSourceCollar_contDiff m sign).differentiable (by simp) y).hasFDerivAt

/-- **The genuine local smooth inverse**, restricted to `{-1 < t}`. -/
def collarChart (m : ℕ) (sign : Bool) {x : ℝ × ℝ} (hx : -1 < x.1) : OpenPartialHomeomorph (ℝ × ℝ) ℂ :=
  ((originalSourceCollar_contDiff m sign).contDiffAt.toOpenPartialHomeomorph (originalSourceCollar m sign)
    (hasFDerivAt_equiv m sign hx) (by simp)).restrOpen {y | -1 < y.1} (isOpen_lt continuous_const continuous_fst)

theorem collarChart_source (m : ℕ) (sign : Bool) {x : ℝ × ℝ} (hx : -1 < x.1) :
    (collarChart m sign hx).source =
      ((originalSourceCollar_contDiff m sign).contDiffAt.toOpenPartialHomeomorph (originalSourceCollar m sign)
        (hasFDerivAt_equiv m sign hx) (by simp)).source ∩ {y | -1 < y.1} :=
  OpenPartialHomeomorph.restrOpen_source _ _ _

theorem collarChart_apply (m : ℕ) (sign : Bool) {x : ℝ × ℝ} (hx : -1 < x.1) (y : ℝ × ℝ) :
    collarChart m sign hx y = originalSourceCollar m sign y := rfl

/-- **The frozen target holds.** -/
theorem sourceSmoothInverseTarget_holds : sourceSmoothInverseTarget := by
  refine ⟨originalSourceCollar_contDiff, fun m sign x hx => ⟨collarChart m sign hx, ?_, ?_, ?_, ?_⟩⟩
  · rw [collarChart_source]
    exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hx⟩
  · intro y _
    rfl
  · exact (originalSourceCollar_contDiff m sign).contDiffOn.congr (fun y _ => rfl)
  · intro a ha
    have hs : (collarChart m sign hx).symm a ∈ (collarChart m sign hx).source :=
      (collarChart m sign hx).map_target ha
    have hpos : -1 < ((collarChart m sign hx).symm a).1 := by
      rw [collarChart_source] at hs
      exact hs.2
    exact ((collarChart m sign hx).contDiffAt_symm ha (hasFDerivAt_equiv m sign hpos)
      ((originalSourceCollar_contDiff m sign).contDiffAt)).contDiffWithinAt

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem sourceSmoothInverse_exact : sourceSmoothInverseTarget :=
  sourceSmoothInverseExactRaw sourceSmoothInverseTarget_holds

end Poincare4D.ActualC3SourceSmoothInverse
#print axioms Poincare4D.ActualC3SourceSmoothInverse.sourceSmoothInverseTarget_holds
