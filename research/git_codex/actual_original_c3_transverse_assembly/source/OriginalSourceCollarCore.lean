import OriginalSourceCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology

lemma originalSourceCollar_derivative (m : ℕ) (negative : Bool) (x v : ℝ × ℝ) :
    fderiv ℝ (originalSourceCollar m negative) x v =
      v.1 • originalBoundaryCurve m negative x.2 +
      (1+x.1) • (v.2 • ((originalBoundarySpeed negative : ℂ) * Complex.I *
        originalBoundaryCurve m negative x.2)) := by
  have hf : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  have h := (hf.const_add 1).smul
    ((originalBoundaryCurve_derivative m negative x.2).hasFDerivAt.comp x hs)
  change HasFDerivAt (originalSourceCollar m negative) _ x at h
  rw [h.fderiv]
  simp [add_comm]

lemma originalSourceCollar_differentiable (m : ℕ) (negative : Bool) (x : ℝ × ℝ) :
    DifferentiableAt ℝ (originalSourceCollar m negative) x := by
  exact (differentiableAt_const (c := (1 : ℝ)) |>.add differentiableAt_fst).smul
    ((originalBoundaryCurve_derivative m negative x.2).differentiableAt.comp x differentiableAt_snd)

lemma originalSourceCollar_det (m : ℕ) (negative : Bool) (x : ℝ × ℝ) :
    sourcePlaneDet (fderiv ℝ (originalSourceCollar m negative) x (1,0))
      (fderiv ℝ (originalSourceCollar m negative) x (0,1)) =
      (1+x.1)*originalBoundarySpeed negative*(FiniteKinkPorts.outerRadius m)^2 := by
  rw [originalSourceCollar_derivative, originalSourceCollar_derivative]
  simp only [one_smul, zero_smul, smul_zero, add_zero, zero_add]
  have h : ∀ (u v : ℂ) (a : ℝ), sourcePlaneDet u (a • v) = a * sourcePlaneDet u v := by
    intro u v a
    simp only [sourcePlaneDet, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [h, sourcePlaneDet_I, Complex.normSq_eq_norm_sq, originalBoundaryCurve_norm]
  ring

lemma originalSourceCollar_norm (m : ℕ) (negative : Bool) (x : ℝ × ℝ) (hx : -1 < x.1) :
    ‖originalSourceCollar m negative x‖ = (1+x.1)*FiniteKinkPorts.outerRadius m := by
  have hp : 0 < 1+x.1 := by linarith
  rw [originalSourceCollar, norm_smul, Real.norm_eq_abs, abs_of_pos hp, originalBoundaryCurve_norm]

lemma originalSourceCollar_zero (m : ℕ) (negative : Bool) (r : ℝ) :
    originalSourceCollar m negative (0,r) = originalBoundaryCurve m negative r := by
  simp [originalSourceCollar]

end Poincare4D.ActualOriginalC3TransverseAssembly
