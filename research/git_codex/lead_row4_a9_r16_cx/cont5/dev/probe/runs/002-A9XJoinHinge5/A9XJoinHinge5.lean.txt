import A9XBendProfile4

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped ContDiff
namespace Poincare4D.A9X

def joinStep (x : ℝ) : ℝ := Real.smoothTransition ((x+1)/2)

theorem joinStep_smooth : ContDiff ℝ ∞ joinStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

theorem joinStep_zero {x : ℝ} (hx : x ≤ -1) : joinStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem joinStep_one {x : ℝ} (hx : 1 ≤ x) : joinStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem joinStep_bounds (x : ℝ) : 0 ≤ joinStep x ∧ joinStep x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem joinStep_add_neg (x : ℝ) : joinStep x + joinStep (-x) = 1 := by
  let a := (x+1)/2
  have ha : (-x+1)/2 = 1-a := by dsimp [a]; ring
  unfold joinStep
  change Real.smoothTransition a + Real.smoothTransition ((-x+1)/2) = 1
  rw [ha]
  unfold Real.smoothTransition
  rw [show 1-(1-a) = a by ring,add_comm (expNegInvGlue (1-a)) (expNegInvGlue a),← add_div]
  exact div_self (Real.smoothTransition.pos_denom a).ne'

/-- Integrating the transition gives a smooth positive part whose slope
stays between zero and one, including throughout the two cutoff regions. -/
def joinHingeUnit (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, joinStep t

theorem joinHingeUnit_deriv (x : ℝ) : HasDerivAt joinHingeUnit (joinStep x) x :=
  intervalIntegral.integral_hasDerivAt_right (joinStep_smooth.continuous.intervalIntegrable _ _)
    (joinStep_smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter)
    joinStep_smooth.continuous.continuousAt

theorem joinHingeUnit_smooth : ContDiff ℝ ∞ joinHingeUnit := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (joinHingeUnit_deriv x).differentiableAt,?_⟩
  have he : deriv joinHingeUnit = joinStep := funext fun x => (joinHingeUnit_deriv x).deriv
  rw [he]
  exact joinStep_smooth

theorem joinHingeUnit_zero {x : ℝ} (hx : x ≤ -1) : joinHingeUnit x = 0 := by
  unfold joinHingeUnit
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro y hy
  have hyy : y ≤ -1 := by
    rw [uIcc_of_ge hx] at hy
    exact hy.2
  exact joinStep_zero hyy

private theorem hingeUnit_reflect (x : ℝ) : joinHingeUnit x - joinHingeUnit (-x) - x = 0 := by
  let f := fun t : ℝ => joinHingeUnit t - joinHingeUnit (-t) - t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h := ((joinHingeUnit_deriv t).sub ((joinHingeUnit_deriv (-t)).comp t
      ((hasDerivAt_id t).neg))).sub (hasDerivAt_id t)
    have he : joinStep t - joinStep (-t) * (-1) - 1 = 0 := by
      linarith [joinStep_add_neg t]
    rw [he] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 x
  have h0 : f 0 = 0 := by simp [f]
  exact he.symm.trans h0

theorem joinHingeUnit_right {x : ℝ} (hx : 1 ≤ x) : joinHingeUnit x = x := by
  have he := hingeUnit_reflect x
  rw [joinHingeUnit_zero (by linarith : -x ≤ -1)] at he
  linarith

theorem joinHingeUnit_monotone : Monotone joinHingeUnit :=
  monotone_of_deriv_nonneg (fun x => (joinHingeUnit_deriv x).differentiableAt) fun x => by
    rw [(joinHingeUnit_deriv x).deriv]
    exact (joinStep_bounds x).1

theorem joinHingeUnit_middle {x : ℝ} (hx : |x| ≤ 1) :
    max x 0 ≤ joinHingeUnit x ∧ joinHingeUnit x ≤ 1 := by
  obtain ⟨hL,hR⟩ := abs_le.mp hx
  have h := joinHingeUnit_monotone hL
  rw [joinHingeUnit_zero le_rfl] at h
  have hn := joinHingeUnit_monotone (show -1 ≤ -x by linarith)
  rw [joinHingeUnit_zero le_rfl] at hn
  have h' := joinHingeUnit_monotone hR
  rw [joinHingeUnit_right le_rfl] at h'
  exact ⟨max_le (by linarith [hingeUnit_reflect x]) h,h'⟩

end Poincare4D.A9X
