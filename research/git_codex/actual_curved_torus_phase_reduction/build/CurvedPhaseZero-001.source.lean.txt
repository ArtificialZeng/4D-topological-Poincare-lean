import CurvedPhaseAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedTorusPhaseReduction
open Set Function Filter Metric Topology
open scoped ContDiff
open ClosedBoundaryTwistPatch

/-- The rescaled zero classification does NOT assume v>0. At v=0 the
first and second equations have no common unit phase. -/
theorem curvedPhaseUniqueZeroTarget_holds : curvedPhaseUniqueZeroTarget := by
  intro beta hn hr z v hv
  constructor
  · intro hzero
    have hfirst := congrArg Prod.fst hzero
    change 1+cutoff v*((z : ℂ).re-1)=0 at hfirst
    have hk : cutoff v*(1-(z : ℂ).re)=1 := by nlinarith [hfirst]
    have hre1 : (z : ℂ).re≤1 := by simpa only [Circle.norm_coe] using Complex.re_le_norm (z : ℂ)
    have him1 : (z : ℂ).im≤1 := by simpa only [Circle.norm_coe] using Complex.im_le_norm (z : ℂ)
    have hkpos : 0<cutoff v := by
      by_contra h
      have hz : cutoff v=0 := le_antisymm (le_of_not_gt h) (cutoff_bounds v).1
      rw [hz,zero_mul] at hk
      norm_num at hk
    have hre : (z : ℂ).re≤0 := by
      have hh := mul_le_mul_of_nonneg_right (cutoff_bounds v).2 (sub_nonneg.mpr hre1)
      rw [hk] at hh
      linarith
    have hsecond := congrArg Prod.snd hzero
    change 2*(beta.re*phaseA z v+beta.im*phaseB z v)+0*v*((phaseA z v)^2+(phaseB z v)^2)=0 at hsecond
    rw [hr] at hsecond
    have hbprod : beta.im*phaseB z v=0 := by nlinarith [hsecond]
    have hb : phaseB z v=0 := (mul_eq_zero.mp hbprod).resolve_left (beta_im_ne_zero beta hn hr)
    change cutoff v*(-(z : ℂ).im/2+v*(1-(z : ℂ).re))=0 at hb
    have hin : -(z : ℂ).im/2+v*(1-(z : ℂ).re)=0 :=
      (mul_eq_zero.mp hb).resolve_left hkpos.ne'
    have him : (z : ℂ).im=2*v*(1-(z : ℂ).re) := by linarith
    have hvre : 0≤v*(-(z : ℂ).re) := mul_nonneg hv.1 (neg_nonneg.mpr hre)
    have htwo : 2*v≤(z : ℂ).im := by nlinarith [him,hvre]
    have hvhalf : v≤1/2 := by linarith
    have hcut := cutoff_one hvhalf
    rw [hcut,one_mul] at hk
    have hzr : (z : ℂ).re=0 := by linarith
    have hzi : (z : ℂ).im=1 := by
      have hs := circle_squares z
      have hnonneg : 0≤(z : ℂ).im := le_trans (by linarith [hv.1]) htwo
      nlinarith [hs]
    have hve : v=1/2 := by rw [hzr,hzi] at him; linarith
    refine ⟨?_,hve⟩
    apply Subtype.ext
    apply Complex.ext
    · rw [phase_exp_re,hzr,Real.cos_pi_div_two]
    · rw [phase_exp_im,hzi,Real.sin_pi_div_two]
  · rintro ⟨rfl,rfl⟩
    simp only [phaseReduced,phaseA,phaseB,phase_exp_re,phase_exp_im,
      Real.cos_pi_div_two,Real.sin_pi_div_two,cutoff_one (le_refl (1/2 : ℝ)),hr]
    norm_num
end Poincare4D.ActualCurvedTorusPhaseReduction
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseUniqueZeroTarget_holds
