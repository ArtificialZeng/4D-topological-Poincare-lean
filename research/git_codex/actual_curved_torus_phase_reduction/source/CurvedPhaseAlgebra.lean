import CurvedPhaseTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedTorusPhaseReduction
open Set Function Filter Metric Topology
open scoped ContDiff
open ClosedBoundaryTwistPatch ActualIntegerFrequencyTwistPatch
open ActualUnitCapCurvedTorusIncidence

theorem phase_exp_re (t : ℝ) : (Circle.exp t : ℂ).re=Real.cos t := by
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
theorem phase_exp_im (t : ℝ) : (Circle.exp t : ℂ).im=Real.sin t := by
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

theorem phaseLift_exp (beta : ℂ) (epsilon t v : ℝ) :
    phaseLift beta epsilon (t,v)=phaseReduced beta epsilon (Circle.exp t) v := by
  simp only [phaseLift,phaseReduced,phaseA,phaseB,phase_exp_re,phase_exp_im]

theorem patch_first_factor (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) :
    multiPatch m q 2=q.2*(phaseReduced beta epsilon (Circle.exp (angle_m m q.1)) q.2).1 := by
  simp [multiPatch,phaseReduced,amplitude]
  ring

theorem patch_normal_factors (m : ℤ) (q : Plane) :
    multiPatch m q 1=q.2*phaseA (Circle.exp (angle_m m q.1)) q.2 ∧
    multiPatch m q 3=q.2*phaseB (Circle.exp (angle_m m q.1)) q.2 := by
  constructor
  · simp [multiPatch,phaseA,amplitude]
    ring
  · simp [multiPatch,phaseB,amplitude]
    ring

theorem normal_expression_factor (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) :
    2*(beta.re*multiPatch m q 1+beta.im*multiPatch m q 3)+
      epsilon*((multiPatch m q 1)^2+(multiPatch m q 3)^2)=
        q.2*(phaseReduced beta epsilon (Circle.exp (angle_m m q.1)) q.2).2 := by
  rw [(patch_normal_factors m q).1,(patch_normal_factors m q).2]
  simp only [phaseReduced]
  ring

/-- Whole phase classification, including the true uncancelled v=0 factor. -/
theorem curved_equation_phase (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) :
    curvedTorusEquation beta epsilon m q ↔
      q.2=0 ∨ phaseReduced beta epsilon (Circle.exp (angle_m m q.1)) q.2=(0,0) := by
  change (multiPatch m q 2=0 ∧
    2*(beta.re*multiPatch m q 1+beta.im*multiPatch m q 3)+
      epsilon*((multiPatch m q 1)^2+(multiPatch m q 3)^2)=0) ↔ _
  rw [patch_first_factor beta epsilon,normal_expression_factor]
  by_cases hv : q.2=0
  · simp [hv]
  · simp only [mul_eq_zero,hv,false_or]
    exact ⟨fun h=>Prod.ext h.1 h.2,fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem circle_squares (z : Circle) : (z : ℂ).re^2+(z : ℂ).im^2=1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  simpa [Complex.normSq_apply,pow_two] using h.symm

theorem beta_im_ne_zero (beta : ℂ) (hn : ‖beta‖=1) (hr : beta.re=0) : beta.im≠0 := by
  intro hi
  have hz : beta=0 := Complex.ext hr hi
  rw [hz,norm_zero] at hn
  norm_num at hn
end Poincare4D.ActualCurvedTorusPhaseReduction
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curved_equation_phase
