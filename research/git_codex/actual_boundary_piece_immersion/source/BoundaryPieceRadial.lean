import BoundaryPieceImmersionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBoundaryPieceImmersion
open ActualPeriodicBoundarySmoothPieces
open GlobalSelfPlumbing
open scoped ContDiff

theorem phase_fderiv_apply {b : Coordinates → ℝ} {p : Coordinates}
    (hb : DifferentiableAt ℝ b p) (v : Coordinates) :
    fderiv ℝ (fun x => (Circle.exp (b x) : Plane)) p v =
      (Circle.exp (b p) : Plane) * ((fderiv ℝ b p v : ℂ) * Complex.I) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p hb.hasFDerivAt).mul_const Complex.I).cexp
  simp only [Circle.coe_exp]
  have hh := congrArg (fun L : Coordinates →L[ℝ] ℂ => L v) h.fderiv
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hh

theorem radial_phase_derivative {a b : Coordinates → ℝ} {p : Coordinates}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (v : Coordinates) :
    fderiv ℝ (fun x => a x • (Circle.exp (b x) : Plane)) p v =
      (Circle.exp (b p) : Plane) *
        ((fderiv ℝ a p v : ℂ) + ((a p * fderiv ℝ b p v : ℝ) : ℂ) * Complex.I) := by
  have hphase : DifferentiableAt ℝ (fun x => (Circle.exp (b x) : Plane)) p := by
    simpa [Circle.coe_exp, Function.comp_def] using
      ((Complex.ofRealCLM.differentiableAt.comp p hb).mul_const Complex.I).cexp
  rw [fderiv_fun_smul ha hphase]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, phase_fderiv_apply hb]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Nonzero radial coordinate lets the derivative recover BOTH real parameters. -/
theorem radial_phase_kernel {a b : Coordinates → ℝ} {p v : Coordinates}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hap : a p ≠ 0)
    (hz : fderiv ℝ (fun x => a x • (Circle.exp (b x) : Plane)) p v = 0) :
    fderiv ℝ a p v = 0 ∧ fderiv ℝ b p v = 0 := by
  rw [radial_phase_derivative ha hb] at hz
  have he : (Circle.exp (b p) : Plane) ≠ 0 := by
    intro h
    have hh := Circle.norm_coe (Circle.exp (b p))
    rw [h,norm_zero] at hh
    norm_num at hh
  have hv := (mul_eq_zero.mp hz).resolve_left he
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp at hre him
  exact ⟨hre,him.resolve_left hap⟩

end Poincare4D.ActualBoundaryPieceImmersion
