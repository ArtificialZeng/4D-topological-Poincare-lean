import ClockTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualRectangleBoundaryClock
open ActualIntegerFramingObstruction RectangleRadialExcision EndpointFlatTwistStrip
open ActualOriginalBoundaryRatioExcision ActualIntervalArgumentLift

@[simp] theorem flatTime_zero : flatTime 0=0 := flatTime_left (by norm_num)
@[simp] theorem flatTime_one : flatTime 1=1 := flatTime_right (by norm_num)

theorem clock_bottom (q : frontier rectangle) (hq : q.val.im=0) :
    clockValue q=Circle.exp (2*Real.pi*flatTime q.val.re) := by simp [clockValue,hq]

theorem clock_sides (q : frontier rectangle)
    (hq : q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2) : clockValue q=1 := by
  by_cases hi : q.val.im=0
  · rw [clock_bottom q hi]
    rcases hq with hr|hr|hv
    · simp [hr]
    · simp [hr,Circle.exp_two_pi]
    · linarith
  · simp [clockValue,hi]

theorem clock_continuous : Continuous clockValue := by
  let B : Set (frontier rectangle) := {q | q.val.im=0}
  let S : Set (frontier rectangle) := {q | q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2}
  have hB : IsClosed B := isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hS : IsClosed S :=
    (isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
      ((isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
        (isClosed_eq (Complex.continuous_im.comp continuous_subtype_val) continuous_const))
  have hc : Continuous (fun q : frontier rectangle => Circle.exp (2*Real.pi*flatTime q.val.re)) := by
    exact Circle.exp.continuous.comp (continuous_const.mul
      (flatTime_smooth.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)))
  have hcB : ContinuousOn clockValue B := hc.continuousOn.congr (fun q hq => clock_bottom q hq)
  have hcS : ContinuousOn clockValue S := continuousOn_const.congr (fun q hq => clock_sides q hq)
  have hu : B∪S=univ := by
    apply eq_univ_of_forall
    intro q
    rcases frontier_rectangle_sides q with hr|hr|hi|hi
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Or.inr hi))
  apply continuousOn_univ.mp
  rw [←hu]
  exact hcB.union_of_isClosed hcS hB hS

def rectangleClock : C(frontier rectangle,Circle) := ⟨clockValue,clock_continuous⟩
def bottomClock : C(I,Circle) :=
  ⟨fun u => Circle.exp (2*Real.pi*flatTime (u:ℝ)),
    Circle.exp.continuous.comp (continuous_const.mul
      (flatTime_smooth.continuous.comp continuous_subtype_val))⟩

@[simp] theorem bottomClock_zero : bottomClock 0=1 := by simp [bottomClock]
@[simp] theorem bottomClock_one : bottomClock 1=1 := by simp [bottomClock,Circle.exp_two_pi]

end Poincare4D.ActualRectangleBoundaryClock
