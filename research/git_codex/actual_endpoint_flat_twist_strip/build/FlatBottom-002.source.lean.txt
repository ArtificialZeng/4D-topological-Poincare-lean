import FlatScalar
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

theorem angle_endpoints : angle 0=0 ∧ angle 1=2*Real.pi := by
  constructor
  · rw [angle,flatTime_left (by norm_num : (0:ℝ)≤1/4)]; ring
  · rw [angle,flatTime_right (by norm_num : (3/4:ℝ)≤1)]; ring

theorem bottom_coordinates (u : ℝ) : bottomClass u=(Real.cos (angle u),Real.sin (angle u)^2/2) := by
  simp [bottomClass,reading,e1]
  ring

theorem bottom_nonzero (u : ℝ) : bottomClass u≠0 := by
  rw [bottom_coordinates]
  intro h
  have hc := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  have ht := Real.sin_sq_add_cos_sq (angle u)
  dsimp at hc hs
  nlinarith

theorem null_continuous : Continuous nullHomotopy := by unfold nullHomotopy; fun_prop

theorem null_nonzero (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (u : ℝ) : nullHomotopy (t,u)≠0 := by
  by_cases ht0 : t=0
  · subst t
    have heq : nullHomotopy (0,u)=bottomClass u := by rw [bottom_coordinates]; simp [nullHomotopy]
    rw [heq]; exact bottom_nonzero u
  · intro hz
    have hs := congrArg Prod.snd hz
    have hp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have ht1 : 0≤1-t := sub_nonneg.mpr ht.2
    have ha : 0≤(1-t)*Real.sin (angle u)^2/2 := by positivity
    dsimp [nullHomotopy] at hs
    linarith

theorem null_start (u : ℝ) : nullHomotopy (0,u)=bottomClass u := by
  rw [bottom_coordinates]; simp [nullHomotopy]
theorem null_finish (u : ℝ) : nullHomotopy (1,u)=(0,1) := by simp [nullHomotopy]
theorem null_endpoint_coherent (t : ℝ) (_ht : t∈Icc (0:ℝ) 1) :
    nullHomotopy (t,0)=nullHomotopy (t,1) := by
  simp [nullHomotopy,angle_endpoints.1,angle_endpoints.2]
end Poincare4D.EndpointFlatTwistStrip
