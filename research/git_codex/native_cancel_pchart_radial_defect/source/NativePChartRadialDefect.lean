import NativePChartRadialDefectTarget

/-! Actual scalar p-side consumer of the existing Fin5 L2 Morse differential
primitives. The origin is handled by the genuine quadratic bound
|axial e y * N(y)| <= N(e) * N(y)^2. No unit-axis hypothesis is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ModelField
open DifferentialGeometry.Topology.Morse.CellAttachment CancelModel

/-- The singular-looking written rate is actually zero at the origin. -/
theorem radialDefectRate_zero (e v : Fin 5 → ℝ) : radialDefectRate e 0 v = 0 := by
  simp [radialDefectRate,dot_zero_left,morseNorm_zero,axial_zero]

/-- At an actual curve zero, the axial-times-norm term has derivative zero.
This uses a quadratic estimate, never a false derivative of norm at zero. -/
private theorem hasDerivAt_axial_mul_norm_at_zero
    (e : Fin 5 → ℝ) {y : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {s : ℝ}
    (hy : HasDerivAt y v s) (h0 : y s = 0) :
    HasDerivAt (fun t => axial e (y t)*morseNorm 5 (y t)) 0 s := by
  have hq : HasDerivAt (fun t => morseNorm 5 (y t)^2) 0 s := by
    have h := (hasFDerivAt_morseNorm_sq (y s)).comp_hasDerivAt s hy
    refine h.congr_deriv ?_
    simp [dotL_apply,h0,dot_zero_left]
  have hq' := hasDerivAt_iff_tendsto.1 hq
  rw [hasDerivAt_iff_tendsto]
  have hbound : ∀ᶠ t in 𝓝 s,
      ‖t-s‖⁻¹*‖axial e (y t)*morseNorm 5 (y t)-
        axial e (y s)*morseNorm 5 (y s)-(t-s) • (0:ℝ)‖ ≤
      morseNorm 5 e*(‖t-s‖⁻¹*‖morseNorm 5 (y t)^2-
        morseNorm 5 (y s)^2-(t-s) • (0:ℝ)‖) := by
    refine Eventually.of_forall fun t => ?_
    rw [h0,axial_zero,morseNorm_zero]
    simp only [mul_zero,sub_zero,smul_zero,zero_pow two_ne_zero]
    have hcs : |axial e (y t)| ≤ morseNorm 5 (y t)*morseNorm 5 e :=
      abs_dot_le (y t) e
    have hp : ‖axial e (y t)*morseNorm 5 (y t)‖ ≤
        morseNorm 5 e*‖morseNorm 5 (y t)^2‖ := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (morseNorm_nonneg (y t)),abs_of_nonneg (sq_nonneg (morseNorm 5 (y t)))]
      calc
        _ ≤ (morseNorm 5 (y t)*morseNorm 5 e)*morseNorm 5 (y t) :=
          mul_le_mul_of_nonneg_right hcs (morseNorm_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ ‖t-s‖⁻¹*(morseNorm 5 e*‖morseNorm 5 (y t)^2‖) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hlim : Tendsto (fun t => morseNorm 5 e*(‖t-s‖⁻¹*
      ‖morseNorm 5 (y t)^2-morseNorm 5 (y s)^2-(t-s) • (0:ℝ)‖))
      (𝓝 s) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hq'
  exact squeeze_zero' (Eventually.of_forall fun t => by positivity) hbound hlim

/-- Full actual radial-defect derivative on ANY true curve, including zero.
Only the existing Morse norm-square/axial/norm differential APIs are used. -/
theorem hasDerivAt_radialDefect (e : Fin 5 → ℝ)
    {y : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {s : ℝ}
    (hy : HasDerivAt y v s) :
    HasDerivAt (fun t => radialDefect e (y t)) (radialDefectRate e (y s) v) s := by
  have h1 : HasDerivAt (fun t => morseNorm 5 (y t)^2) (2*dot (y s) v) s := by
    have h := (hasFDerivAt_morseNorm_sq (y s)).comp_hasDerivAt s hy
    refine h.congr_deriv ?_
    simp [dotL_apply]
  by_cases h0 : y s = 0
  · have h3 := hasDerivAt_axial_mul_norm_at_zero e hy h0
    have h := h1.sub h3
    refine h.congr_deriv ?_
    simp [radialDefectRate,h0,dot_zero_left,morseNorm_zero,axial_zero]
  · have h2 : HasDerivAt (fun t => axial e (y t)) (axial e v) s := by
      have h := (hasFDerivAt_axial e (y s)).comp_hasDerivAt s hy
      refine h.congr_deriv ?_
      rw [dotL_apply,axial,dot_comm]
    have h3 : HasDerivAt (fun t => morseNorm 5 (y t))
        (dot (y s) v/morseNorm 5 (y s)) s := by
      have h := (hasFDerivAt_morseNorm h0).comp_hasDerivAt s hy
      refine h.congr_deriv ?_
      simp [dotL_apply,div_eq_inv_mul]
    have h := h1.sub (h2.mul h3)
    refine h.congr_deriv ?_
    unfold radialDefectRate
    ring

/-- The checked exact all-points target. -/
theorem radialDefectTarget_holds : radialDefectTarget := by
  intro e y v s hy
  exact hasDerivAt_radialDefect e hy

/-- In particular the full defect has actual derivative zero at a curve zero. -/
theorem hasDerivAt_radialDefect_at_zero (e : Fin 5 → ℝ)
    {y : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {s : ℝ}
    (hy : HasDerivAt y v s) (h0 : y s = 0) :
    HasDerivAt (fun t => radialDefect e (y t)) 0 s := by
  simpa only [h0,radialDefectRate_zero] using hasDerivAt_radialDefect e hy

end Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect
