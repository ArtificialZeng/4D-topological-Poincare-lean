import IntegerFrequencyQuotientTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch

@[simp] theorem u_zero (m : ℤ) (q : Plane) : uColumn m q 0=1 := by simp [uColumn,multi_fderiv]
@[simp] theorem v_zero (m : ℤ) (q : Plane) : vColumn m q 0=0 := by simp [vColumn,multi_fderiv]
theorem a_formula (m : ℤ) (q : Plane) : aCoeff m q=deriv amplitude q.2*Real.sin (angle_m m q.1) := by simp [aCoeff,vColumn,multi_fderiv]
theorem b_formula (m : ℤ) (q : Plane) : bCoeff m q=1+deriv amplitude q.2*(Real.cos (angle_m m q.1)-1) := by simp [bCoeff,vColumn,multi_fderiv]
theorem d_formula (m : ℤ) (q : Plane) : dCoeff m q=
    -deriv amplitude q.2*Real.sin (angle_m m q.1)/2+
      (amplitude q.2+q.2*deriv amplitude q.2)*(1-Real.cos (angle_m m q.1)) := by
  simp [dCoeff,vColumn,multi_fderiv]
theorem v_vector (m : ℤ) (q : Plane) : vColumn m q=![0,aCoeff m q,bCoeff m q,dCoeff m q] := by
  ext i;fin_cases i <;> simp [aCoeff,bCoeff,dCoeff]
theorem column_decomposition (m : ℤ) (q w : Plane) :
    fderiv ℝ (multiPatch m) q w=w.1 • uColumn m q+w.2 • vColumn m q := by
  ext i;fin_cases i <;> simp [uColumn,vColumn,multi_fderiv] <;> ring
@[fun_prop] theorem uColumn_smooth (m : ℤ) : ContDiff ℝ ∞ (uColumn m) := by
  have hd := (contDiff_infty_iff_fderiv.mp (multi_smooth m)).2
  unfold uColumn
  fun_prop
@[fun_prop] theorem vColumn_smooth (m : ℤ) : ContDiff ℝ ∞ (vColumn m) := by
  have hd := (contDiff_infty_iff_fderiv.mp (multi_smooth m)).2
  unfold vColumn
  fun_prop
@[fun_prop] theorem a_smooth (m : ℤ) : ContDiff ℝ ∞ (aCoeff m) := by unfold aCoeff;fun_prop
@[fun_prop] theorem b_smooth (m : ℤ) : ContDiff ℝ ∞ (bCoeff m) := by unfold bCoeff;fun_prop
@[fun_prop] theorem d_smooth (m : ℤ) : ContDiff ℝ ∞ (dCoeff m) := by unfold dCoeff;fun_prop
theorem vertical_coeff_nonzero (m : ℤ) (q : Plane) : ¬(aCoeff m q=0 ∧ bCoeff m q=0 ∧ dCoeff m q=0) := by
  intro h
  apply multi_vertical_column_nonzero m q.1 q.2
  exact ⟨(a_formula m q).symm.trans h.1,(b_formula m q).symm.trans h.2.1,(d_formula m q).symm.trans h.2.2⟩

theorem lengthV_pos (m : ℤ) (q : Plane) : 0<lengthV m q := by
  apply Real.sqrt_pos.mpr
  by_contra hn
  have hsum : aCoeff m q^2+bCoeff m q^2+dCoeff m q^2=0 := by nlinarith [sq_nonneg (aCoeff m q),sq_nonneg (bCoeff m q),sq_nonneg (dCoeff m q)]
  exact vertical_coeff_nonzero m q ⟨by nlinarith [sq_nonneg (bCoeff m q),sq_nonneg (dCoeff m q)],
    by nlinarith [sq_nonneg (aCoeff m q),sq_nonneg (dCoeff m q)],
    by nlinarith [sq_nonneg (aCoeff m q),sq_nonneg (bCoeff m q)]⟩

theorem lengthV_sq (m : ℤ) (q : Plane) : lengthV m q^2=aCoeff m q^2+bCoeff m q^2+dCoeff m q^2 :=
  Real.sq_sqrt (by positivity)

theorem pole_clearance (m : ℤ) (q : Plane) (hv : 0≤q.2) : 0<lengthV m q+dCoeff m q := by
  have hn := lengthV_pos m q
  have hs := lengthV_sq m q
  by_contra hp
  have hd : dCoeff m q≤ -lengthV m q := by linarith
  have hz : aCoeff m q=0 ∧ bCoeff m q=0 := by
    constructor <;> nlinarith [sq_nonneg (aCoeff m q),sq_nonneg (bCoeff m q)]
  have ha := hz.1
  have hb := hz.2
  rw [a_formula] at ha
  rw [b_formula] at hb
  have hk : deriv amplitude q.2≠0 := by intro hk; rw [hk] at hb; norm_num at hb
  have hs0 : Real.sin (angle_m m q.1)=0 := (mul_eq_zero.mp ha).resolve_left hk
  have ht := Real.sin_sq_add_cos_sq (angle_m m q.1)
  have hc : Real.cos (angle_m m q.1)= -1 := by
    have hc1 : Real.cos (angle_m m q.1)≠1 := by intro he; rw [he] at hb; norm_num at hb
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show Real.cos (angle_m m q.1)^2=(1:ℝ)^2 by nlinarith) with he|he
    · exact False.elim (hc1 he)
    · exact he
  have hkval : deriv amplitude q.2=1/2 := by rw [hc] at hb; linarith
  have hdp : 0≤dCoeff m q := by
    rw [d_formula,hs0,hc,hkval]
    have := amplitude_nonneg hv
    nlinarith
  linarith
@[fun_prop] theorem lengthV_continuous (m : ℤ) : Continuous (lengthV m) := by unfold lengthV;fun_prop
end Poincare4D.ActualIntegerFrequencyQuotient
