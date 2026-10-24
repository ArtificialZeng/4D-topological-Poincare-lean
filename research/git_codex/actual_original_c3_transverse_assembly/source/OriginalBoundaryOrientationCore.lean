import OriginalBoundaryOrientationTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology unitInterval
open ActualThirdCoreTrack GlobalSelfPlumbing

lemma originalBoundaryCurve_exp (m : ℕ) (negative : Bool) (r : ℝ) :
    originalBoundaryCurve m negative r =
      (FiniteKinkPorts.outerRadius m : ℂ) *
        Complex.exp ((Real.pi * radialLocalTime negative r : ℝ) * Complex.I) := by
  unfold originalBoundaryCurve radialSource
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [div_one, Complex.real_smul]
  congr 2
  push_cast
  ring

lemma originalBoundarySpeed_pos (negative : Bool) : 0 < originalBoundarySpeed negative :=
  div_pos Real.pi_pos (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative))

lemma originalBoundaryCurve_derivative (m : ℕ) (negative : Bool) (r : ℝ) :
    HasDerivAt (originalBoundaryCurve m negative)
      ((originalBoundarySpeed negative : ℂ) * Complex.I * originalBoundaryCurve m negative r) r := by
  have ha : HasDerivAt (fun x : ℝ => Real.pi * radialLocalTime negative x)
      (originalBoundarySpeed negative) r := by
    convert ((((hasDerivAt_id r).const_add
      (if negative then 3 * Real.pi / 2 else 0)).sub_const (1/8)).sub_const
      (BoundaryPeriodicLocal.leftParameter negative)).div_const
      (BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative)
      |>.const_mul Real.pi using 1 <;>
      simp [radialLocalTime, radialLongitudinal, originalBoundarySpeed, div_eq_mul_inv]
  have he := (ha.ofReal_comp.mul_const Complex.I).cexp.const_mul
    (FiniteKinkPorts.outerRadius m : ℂ)
  convert he using 1
  · funext x
    exact originalBoundaryCurve_exp m negative x
  · rw [originalBoundaryCurve_exp]
    ring

lemma sourcePlaneDet_I (u : ℂ) (a : ℝ) :
    sourcePlaneDet u ((a : ℂ) * Complex.I * u) = a * Complex.normSq u := by
  simp only [sourcePlaneDet, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
  ring

lemma originalBoundaryCurve_norm (m : ℕ) (negative : Bool) (r : ℝ) :
    ‖originalBoundaryCurve m negative r‖ = FiniteKinkPorts.outerRadius m :=
  mem_sphere_zero_iff_norm.mp (radialSource m negative r).property

lemma originalBoundaryCurve_det (m : ℕ) (negative : Bool) (r : ℝ) :
    sourcePlaneDet (originalBoundaryCurve m negative r)
      (deriv (originalBoundaryCurve m negative) r) =
      originalBoundarySpeed negative * (FiniteKinkPorts.outerRadius m)^2 := by
  rw [(originalBoundaryCurve_derivative m negative r).deriv, sourcePlaneDet_I,
    Complex.normSq_eq_norm_sq, originalBoundaryCurve_norm]

lemma originalBoundaryCurve_det_pos (m : ℕ) (negative : Bool) (r : ℝ) :
    0 < sourcePlaneDet (originalBoundaryCurve m negative r)
      (deriv (originalBoundaryCurve m negative) r) := by
  rw [originalBoundaryCurve_det]
  exact mul_pos (originalBoundarySpeed_pos negative)
    (sq_pos_of_pos (FiniteKinkPorts.outerRadius_pos m))

end Poincare4D.ActualOriginalC3TransverseAssembly
