import CurvedPhaseZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCurvedTorusPhaseReduction
open Set Function Filter Metric Topology
open scoped ContDiff
open ClosedBoundaryTwistPatch
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

theorem phaseLift_smooth (beta : ℂ) (epsilon : ℝ) : ContDiff ℝ ∞ (phaseLift beta epsilon) := by
  unfold phaseLift
  fun_prop

theorem phaseLift_joint_smooth (beta : ℂ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane=>phaseLift beta p.1 p.2) := by
  unfold phaseLift
  fun_prop

/-- The cutoff derivative at the CLOSED low endpoint follows from the
actual amplitude derivative; no false open plateau through 1/2 is assumed. -/
theorem cutoff_half_deriv : deriv cutoff (1/2 : ℝ)=0 := by
  have hd := amplitude_deriv (1/2 : ℝ)
  rw [amplitude_deriv_low_closed (le_refl (1/2 : ℝ)),cutoff_one (le_refl (1/2 : ℝ))] at hd
  linarith

theorem phaseLift_zero (beta : ℂ) (hr : beta.re=0) : phaseLift beta 0 phaseBase=(0,0) := by
  simp only [phaseLift,phaseBase,Real.cos_pi_div_two,Real.sin_pi_div_two,
    cutoff_one (le_refl (1/2 : ℝ)),hr]
  norm_num

/-- A true chain-rule derivative of the smooth real phase equations. -/
theorem phaseLift_derivative (beta : ℂ) :
    HasFDerivAt (phaseLift beta 0) (phaseJacobian beta) phaseBase := by
  have hu : HasFDerivAt (fun p : Plane=>p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) phaseBase :=
    hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : Plane=>p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) phaseBase :=
    hasFDerivAt_snd
  have hk : HasFDerivAt (fun p : Plane=>cutoff p.2) (0 : Plane →L[ℝ] ℝ) phaseBase := by
    have h := ((cutoff_smooth.differentiable (by norm_num) (1/2 : ℝ)).hasDerivAt).comp_hasFDerivAt phaseBase hv
    rw [cutoff_half_deriv] at h
    convert! h using 1; simp
  have hs : HasFDerivAt (fun p : Plane=>Real.sin p.1) (0 : Plane →L[ℝ] ℝ) phaseBase := by
    have h := (Real.hasDerivAt_sin (Real.pi/2)).comp_hasFDerivAt phaseBase hu
    convert! h using 1; simp
  have hc : HasFDerivAt (fun p : Plane=>Real.cos p.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) phaseBase := by
    have h := (Real.hasDerivAt_cos (Real.pi/2)).comp_hasFDerivAt phaseBase hu
    convert! h using 1; simp
  have hA := hk.mul hs
  have hB := hk.mul ((hs.const_mul (-1/2 : ℝ)).add (hv.mul (hc.const_sub 1)))
  have hF := (hk.mul (hc.sub_const 1)).const_add 1
  have hG := ((hA.const_mul beta.re).add (hB.const_mul beta.im)).const_mul 2
  have hJet := hF.prodMk hG
  have hcv : cutoff phaseBase.2=1 := cutoff_one (le_refl (1/2 : ℝ))
  have hsv : Real.sin phaseBase.1=1 := Real.sin_pi_div_two
  have hcc : Real.cos phaseBase.1=0 := Real.cos_pi_div_two
  simp only [hcv,hsv,hcc,one_smul,add_zero,zero_add,smul_zero,sub_zero,neg_neg] at hJet
  convert! hJet using 1
  · funext p
    apply Prod.ext <;> dsimp [phaseLift]; ring
  · apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext <;>
      simp [phaseJacobian,phaseBase]; ring

def phaseBasis : Module.Basis (Fin 2) ℝ Plane :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

theorem phaseJacobian_matrix (beta : ℂ) :
    LinearMap.toMatrix phaseBasis phaseBasis (phaseJacobian beta).toLinearMap=
      !![-1,0;beta.im,2*beta.im] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply,phaseBasis,phaseJacobian,LinearEquiv.finTwoArrow]

theorem phaseJacobian_det (beta : ℂ) : (phaseJacobian beta).toLinearMap.det= -2*beta.im := by
  rw [←LinearMap.det_toMatrix phaseBasis,phaseJacobian_matrix,Matrix.det_fin_two]
  simp

theorem curvedPhaseJetTarget_holds : curvedPhaseJetTarget := by
  intro beta hn hr
  refine ⟨phaseLift_smooth beta,phaseLift_exp beta,phaseLift_zero beta hr,
    phaseLift_derivative beta,phaseJacobian_det beta,?_⟩
  rw [phaseJacobian_det]
  exact mul_ne_zero (by norm_num) (beta_im_ne_zero beta hn hr)
end Poincare4D.ActualCurvedTorusPhaseReduction
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseJetTarget_holds
