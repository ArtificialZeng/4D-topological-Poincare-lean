import GeneralPhaseAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibers
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

/-- Actual interval IVT plus the existing strict clock; no fibre point is an input. -/
theorem clock_solution (s : ℝ) (hs : 0<s) (hs1 : s<1) :
    ∃ u : ℝ,(1/4 : ℝ)<u ∧ u<3/4 ∧ flatTime u=s ∧
      ∀ v : ℝ,flatTime v=s → v=u := by
  have hl := flatTime_left (u:=1/4) le_rfl
  have hr := flatTime_right (u:=3/4) le_rfl
  have hin : s∈Icc (flatTime (1/4)) (flatTime (3/4)) := by
    rw [hl,hr]
    exact ⟨hs.le,hs1.le⟩
  obtain ⟨u,hu,hval⟩ := intermediate_value_Icc (by norm_num : (1/4 : ℝ)≤3/4)
    flatTime_smooth.continuous.continuousOn hin
  have hu0 : (1/4 : ℝ)<u := by
    by_contra hn
    have h := flatTime_left (le_of_not_gt hn)
    linarith
  have hu1 : u<(3/4 : ℝ) := by
    by_contra hn
    have h := flatTime_right (le_of_not_gt hn)
    linarith
  refine ⟨u,hu0,hu1,hval,?_⟩
  intro v hv
  have hv0 : (1/4 : ℝ)≤v := by
    by_contra hn
    have h := flatTime_left (le_of_lt (lt_of_not_ge hn))
    linarith
  have hv1 : v≤(3/4 : ℝ) := by
    by_contra hn
    have h := flatTime_right (le_of_lt (lt_of_not_ge hn))
    linarith
  exact flatTime_strict.injOn ⟨hv0,hv1⟩ hu (hv.trans hval.symm)

def clockInverse (s : Ioo (0 : ℝ) 1) : ℝ :=
  Classical.choose (clock_solution s.val s.property.1 s.property.2)

theorem clockInverse_spec (s : Ioo (0 : ℝ) 1) :
    (1/4 : ℝ)<clockInverse s ∧ clockInverse s<3/4 ∧ flatTime (clockInverse s)=s.val ∧
      ∀ v : ℝ,flatTime v=s.val → v=clockInverse s :=
  Classical.choose_spec (clock_solution s.val s.property.1 s.property.2)
end Poincare4D.ActualIntegerGeneralPhaseFibers
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.clock_solution
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.clockInverse_spec
