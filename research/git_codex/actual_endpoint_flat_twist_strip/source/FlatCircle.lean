import FlatCircleTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology unitInterval
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip ActualIntegerFramingObstruction

theorem circleValue_nonzero (z : Circle) : circleValue z≠0 := by
  intro hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [circleValue,pow_two] at hr hi
  have him : (z:ℂ).im=0 := by nlinarith
  exact z.coe_ne_zero (Complex.ext hr him)

def diskLoop : C(Circle,Punctured) where
  toFun z := ⟨circleValue z,circleValue_nonzero z⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold circleValue; fun_prop

theorem diskLoop_parameter (u : ℝ) : (diskLoop (circleParameter (flatTime u : Turns))).val=
    ((bottomClass u).1 : ℂ)+Complex.I*((bottomClass u).2 : ℂ) := by
  have hr : (circleParameter (flatTime u : Turns):ℂ).re=Real.cos (angle u) := by
    rw [circleParameter_coe,Circle.coe_exp]; simp [Complex.exp_re,angle]
  have hi : (circleParameter (flatTime u : Turns):ℂ).im=Real.sin (angle u) := by
    rw [circleParameter_coe,Circle.coe_exp]; simp [Complex.exp_im,angle]
  change circleValue _=_
  rw [circleValue,hr,hi,bottom_coordinates]

def circleHomotopyValue (t : I) (z : Circle) : ℂ :=
  (((1-(t:ℝ))*(z:ℂ).re : ℝ):ℂ)+Complex.I*(((1-(t:ℝ))*(z:ℂ).im^2/2+(t:ℝ) : ℝ):ℂ)

theorem circleHomotopyValue_nonzero (t : I) (z : Circle) : circleHomotopyValue t z≠0 := by
  by_cases ht : (t:ℝ)=0
  · have he : circleHomotopyValue t z=circleValue z := by simp [circleHomotopyValue,circleValue,ht]
    rw [he]; exact circleValue_nonzero z
  · intro hz
    have hi := congrArg Complex.im hz
    simp [circleHomotopyValue,pow_two] at hi
    have ht0 : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have ht1 : 0≤1-(t:ℝ) := sub_nonneg.mpr t.property.2
    have hh : 0≤(1-(t:ℝ))*(z:ℂ).im^2/2 := by positivity
    linarith

def diskLoopHomotopy : diskLoop.Homotopy (ContinuousMap.const Circle positiveI) where
  toFun p := ⟨circleHomotopyValue p.1 p.2,circleHomotopyValue_nonzero p.1 p.2⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold circleHomotopyValue; fun_prop
  map_zero_left := by intro z; apply Subtype.ext; simp [circleHomotopyValue,diskLoop,circleValue]
  map_one_left := by intro z; apply Subtype.ext; simp [circleHomotopyValue,positiveI]

theorem diskLoop_winding_zero : integerWinding diskLoop=0 :=
  (integerWinding_null_iff diskLoop).mp ⟨positiveI,⟨diskLoopHomotopy⟩⟩

theorem circleNullTarget_holds : circleNullTarget :=
  ⟨diskLoop,(fun _=>rfl),diskLoop_parameter,diskLoopHomotopy,(fun _ _=>rfl),diskLoop_winding_zero⟩
end Poincare4D.EndpointFlatTwistStrip
