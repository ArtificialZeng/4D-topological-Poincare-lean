import WholePatchTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

def lengthV (q : Plane) : ℝ := Real.sqrt (aCoeff q^2+bCoeff q^2+dCoeff q^2)

theorem vertical_coeff_nonzero (q : Plane) : ¬(aCoeff q=0 ∧ bCoeff q=0 ∧ dCoeff q=0) := by
  intro h
  apply vertical_column_nonzero q.1 q.2
  exact ⟨(a_formula q).symm.trans h.1,(b_formula q).symm.trans h.2.1,(d_formula q).symm.trans h.2.2⟩

theorem lengthV_pos (q : Plane) : 0<lengthV q := by
  apply Real.sqrt_pos.mpr
  by_contra hn
  have hsum : aCoeff q^2+bCoeff q^2+dCoeff q^2=0 := by nlinarith [sq_nonneg (aCoeff q),sq_nonneg (bCoeff q),sq_nonneg (dCoeff q)]
  exact vertical_coeff_nonzero q ⟨by nlinarith [sq_nonneg (bCoeff q),sq_nonneg (dCoeff q)],
    by nlinarith [sq_nonneg (aCoeff q),sq_nonneg (dCoeff q)],
    by nlinarith [sq_nonneg (aCoeff q),sq_nonneg (bCoeff q)]⟩

theorem lengthV_sq (q : Plane) : lengthV q^2=aCoeff q^2+bCoeff q^2+dCoeff q^2 :=
  Real.sq_sqrt (by positivity)

theorem pole_clearance (q : Plane) (hv : 0≤q.2) : 0<lengthV q+dCoeff q := by
  have hn := lengthV_pos q
  have hs := lengthV_sq q
  by_contra hp
  have hd : dCoeff q≤ -lengthV q := by linarith
  have hz : aCoeff q=0 ∧ bCoeff q=0 := by
    constructor <;> nlinarith [sq_nonneg (aCoeff q),sq_nonneg (bCoeff q)]
  have ha := hz.1
  have hb := hz.2
  rw [a_formula] at ha
  rw [b_formula] at hb
  have hk : deriv amplitude q.2≠0 := by intro hk; rw [hk] at hb; norm_num at hb
  have hs0 : Real.sin (angle q.1)=0 := (mul_eq_zero.mp ha).resolve_left hk
  have ht := Real.sin_sq_add_cos_sq (angle q.1)
  have hc : Real.cos (angle q.1)= -1 := by
    have hc1 : Real.cos (angle q.1)≠1 := by intro he; rw [he] at hb; norm_num at hb
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show Real.cos (angle q.1)^2=(1:ℝ)^2 by nlinarith) with he|he
    · exact False.elim (hc1 he)
    · exact he
  have hkval : deriv amplitude q.2=1/2 := by rw [hc] at hb; linarith
  have hdp : 0≤dCoeff q := by
    rw [d_formula,hs0,hc,hkval]
    have := amplitude_nonneg hv
    nlinarith
  linarith
end Poincare4D.ActualWholePatchQuotient
