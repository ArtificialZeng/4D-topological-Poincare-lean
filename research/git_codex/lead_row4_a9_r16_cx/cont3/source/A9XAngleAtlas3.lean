import R3CInwardWitness

noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace Poincare4D.A9X
open Thm51Rows34

def torusAngleInterval : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)

private def rightArc : Set Circle := {u | 0 < (u : ℂ).re}

private def zeroAngleChart : OpenPartialHomeomorph ℝ Circle where
  toFun := Circle.exp
  invFun := fun u => Complex.arg (u : ℂ)
  source := torusAngleInterval
  target := rightArc
  map_source' := by
    intro θ hθ
    change 0 < (Circle.exp θ : ℂ).re
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact Real.cos_pos_of_mem_Ioo hθ
  map_target' := fun _ h => abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  left_inv' := by
    intro θ hθ
    exact Circle.arg_exp (by linarith [hθ.1,Real.pi_pos]) (by linarith [hθ.2,Real.pi_pos])
  right_inv' u _ := Circle.exp_arg u
  open_source := isOpen_Ioo
  open_target := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  continuousOn_toFun := Circle.exp.continuous.continuousOn
  continuousOn_invFun := by
    intro u hu
    exact ((Complex.continuousAt_arg (Or.inl hu)).comp continuous_subtype_val.continuousAt).continuousWithinAt

/-- Angles centered at the specified parameter of the actual circle. -/
def torusAngle (u : Circle) : OpenPartialHomeomorph ℝ Circle :=
  zeroAngleChart.transHomeomorph (Homeomorph.mulLeft u)

theorem torusAngle_source (u : Circle) : (torusAngle u).source = torusAngleInterval := rfl

theorem torusAngle_apply (u : Circle) (t : ℝ) : torusAngle u t = u * Circle.exp t := rfl

theorem torusAngle_zero (u : Circle) : torusAngle u 0 = u := by
  rw [torusAngle_apply,Circle.exp_zero,mul_one]

theorem torusAngle_center (u : Circle) : u ∈ (torusAngle u).target := by
  have h : 0 ∈ (torusAngle u).source := by
    rw [torusAngle_source]
    exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  simpa only [torusAngle_zero] using (torusAngle u).map_source h

/-- The angle-coordinate change is a translation throughout its overlap.
The two source intervals bound the difference in the injective range of exp. -/
theorem torusAngle_transition (u v : Circle) {s t : ℝ}
    (hs : s ∈ torusAngleInterval) (ht : t ∈ torusAngleInterval)
    (hvs : torusAngle u s ∈ (torusAngle v).target)
    (hvt : torusAngle u t ∈ (torusAngle v).target) :
    (torusAngle v).symm (torusAngle u s) - s =
      (torusAngle v).symm (torusAngle u t) - t := by
  let F := (torusAngle v).symm ∘ torusAngle u
  have hmem (x : ℝ) (hx : torusAngle u x ∈ (torusAngle v).target) :
      F x ∈ torusAngleInterval :=
    (torusAngle_source v) ▸ (torusAngle v).map_target hx
  have hphase (x : ℝ) (hx : torusAngle u x ∈ (torusAngle v).target) :
      Circle.exp (F x - x) = v⁻¹ * u := by
    have he := (torusAngle v).right_inv hx
    change torusAngle v (F x) = torusAngle u x at he
    rw [torusAngle_apply,torusAngle_apply] at he
    have he' : Circle.exp (F x) = v⁻¹ * (u * Circle.exp x) := by
      simpa [← mul_assoc] using congrArg (fun z : Circle => v⁻¹ * z) he
    rw [sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,he']
    simp [mul_assoc]
  have hi (x : ℝ) (hx : x ∈ torusAngleInterval) (hfx : F x ∈ torusAngleInterval) :
      F x - x ∈ Ico (-Real.pi) Real.pi :=
    ⟨by linarith [hx.2,hfx.1],by linarith [hx.1,hfx.2]⟩
  exact (Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith))
    (hi s hs (hmem s hvs)) (hi t ht (hmem t hvt))
    ((hphase s hvs).trans (hphase t hvt).symm)

end Poincare4D.A9X
