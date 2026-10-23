import FiniteOuterCornerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteOuterCornerPS
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
open GlobalSelfPlumbing
open scoped ContDiff

theorem phase_fderiv_apply {b : X → ℝ} {p : X}
    (hb : DifferentiableAt ℝ b p) (v : X) :
    fderiv ℝ (fun x => (Circle.exp (b x) : Plane)) p v =
      (Circle.exp (b p) : Plane) * ((fderiv ℝ b p v : ℂ) * Complex.I) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p hb.hasFDerivAt).mul_const Complex.I).cexp
  simp only [Circle.coe_exp]
  have hh := congrArg (fun L : X →L[ℝ] ℂ => L v) h.fderiv
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hh

theorem radial_phase_derivative {a b : X → ℝ} {p : X}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (v : X) :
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
theorem radial_phase_kernel {a b : X → ℝ} {p v : X}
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


theorem phase_contDiff {b : X → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => (Circle.exp (b x) : ℂ)) := by
  simpa [Circle.coe_exp,Function.comp_def] using ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const).cexp

def polar (p : E) : ℂ × ℂ :=
  (p.1.1 • (Circle.exp p.2.1 : ℂ),p.1.2 • (Circle.exp p.2.2 : ℂ))

theorem polar_contDiff : ContDiff ℝ ∞ polar :=
  (contDiff_fst.fst.smul (phase_contDiff contDiff_snd.fst)).prodMk
    (contDiff_fst.snd.smul (phase_contDiff contDiff_snd.snd))

theorem polar_derivative_kernel (p v : E) (h1 : p.1.1 ≠ 0) (h2 : p.1.2 ≠ 0)
    (hv : fderiv ℝ polar p v = 0) : v = 0 := by
  have ha : DifferentiableAt ℝ (fun x : E => x.1.1) p := by fun_prop
  have hb : DifferentiableAt ℝ (fun x : E => x.1.2) p := by fun_prop
  have hc : DifferentiableAt ℝ (fun x : E => x.2.1) p := by fun_prop
  have hd : DifferentiableAt ℝ (fun x : E => x.2.2) p := by fun_prop
  have hf : DifferentiableAt ℝ (fun x : E => x.1.1 • (Circle.exp x.2.1 : ℂ)) p :=
    (polar_contDiff.differentiable (by simp) p).fst
  have hg : DifferentiableAt ℝ (fun x : E => x.1.2 • (Circle.exp x.2.2 : ℂ)) p :=
    (polar_contDiff.differentiable (by simp) p).snd
  change (fderiv ℝ (fun x : E =>
    (x.1.1 • (Circle.exp x.2.1 : ℂ),x.1.2 • (Circle.exp x.2.2 : ℂ))) p) v = 0 at hv
  rw [hf.fderiv_prodMk hg] at hv
  have hker1 := radial_phase_kernel ha hc h1 (congrArg Prod.fst hv)
  have hker2 := radial_phase_kernel hb hd h2 (congrArg Prod.snd hv)
  have he : fderiv ℝ (fun x : E => ((x.1.1,x.1.2),(x.2.1,x.2.2))) p v = 0 := by
    rw [(ha.prodMk hb).fderiv_prodMk (hc.prodMk hd),ha.fderiv_prodMk hb,hc.fderiv_prodMk hd]
    simp only [ContinuousLinearMap.prod_apply,hker1.1,hker1.2,hker2.1,hker2.2]
    rfl
  change fderiv ℝ id p v = 0 at he
  simpa only [fderiv_id,ContinuousLinearMap.id_apply] using he

theorem polar_derivative_injective (p : E) (h1 : p.1.1 ≠ 0) (h2 : p.1.2 ≠ 0) :
    Function.Injective (fderiv ℝ polar p) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply polar_derivative_kernel p (x-y) h1 h2
  rw [map_sub,hxy,sub_self]

end Poincare4D.ActualFiniteOuterCornerPS
