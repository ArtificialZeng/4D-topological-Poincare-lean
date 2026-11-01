import GeneralPhaseTarget
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibers
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

theorem phase_fraction_bounds {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi) :
    0<phi/(2*Real.pi) ∧ phi/(2*Real.pi)<1 := by
  have ht : 0<2*Real.pi := by positivity
  exact ⟨div_pos hp ht,(div_lt_one ht).mpr hpt⟩

/-- The genuine periodic equality, with its actual integer level. -/
theorem circle_phase_level (m : ℤ) (phi u : ℝ) :
    Circle.exp (angle_m m u)=Circle.exp phi ↔
      ∃ k : ℤ,(m : ℝ)*flatTime u=(k : ℝ)+phi/(2*Real.pi) := by
  have ht : 2*Real.pi≠0 := by positivity
  have hcancel : (2*Real.pi)*(phi/(2*Real.pi))=phi := by
    field_simp
  constructor
  · intro he
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ ht
    calc
      (2*Real.pi)*((m : ℝ)*flatTime u)=angle_m m u := by dsimp [angle_m]; ring
      _=phi+(k : ℝ)*(2*Real.pi) := hk
      _=(2*Real.pi)*((k : ℝ)+phi/(2*Real.pi)) := by rw [mul_add,hcancel]; ring
  · rintro ⟨k,hk⟩
    apply Circle.exp_eq_exp.mpr
    refine ⟨k,?_⟩
    calc
      angle_m m u=(2*Real.pi)*((m : ℝ)*flatTime u) := by dsimp [angle_m]; ring
      _=(2*Real.pi)*((k : ℝ)+phi/(2*Real.pi)) := congrArg ((2*Real.pi)*·) hk
      _=phi+(k : ℝ)*(2*Real.pi) := by rw [mul_add,hcancel]; ring

theorem interior_phase_ne_one {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi) :
    Circle.exp phi≠1 := by
  intro he
  have hi := Circle.exp_injOn_Ico (a:=0) (b:=2*Real.pi) (by simp)
  have hz : phi=0 := hi ⟨hp.le,hpt⟩ ⟨le_rfl,by positivity⟩ (by simpa using he)
  linarith

theorem general_phase_inner (m : ℤ) {phi u : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (he : Circle.exp (angle_m m u)=Circle.exp phi) :
    m≠0 ∧ (1/4 : ℝ)<u ∧ u<3/4 ∧ 0<deriv flatTime u := by
  have hne := interior_phase_ne_one hp hpt
  have hm : m≠0 := by
    intro hm
    subst m
    have h : Circle.exp phi=1 := by simpa [angle_m] using he.symm
    exact hne h
  have hu : (1/4 : ℝ)<u := by
    by_contra hn
    have hf := flatTime_left (le_of_not_gt hn)
    have h : Circle.exp phi=1 := by simpa [angle_m,hf] using he.symm
    exact hne h
  have hu1 : u<(3/4 : ℝ) := by
    by_contra hn
    have hf := flatTime_right (le_of_not_gt hn)
    have h : Circle.exp (angle_m m u)=1 := by
      rw [angle_m,hf,mul_one]
      exact Circle.exp_two_pi_mul_int m
    exact hne (he.symm.trans h)
  exact ⟨hm,hu,hu1,flatTime_deriv_pos hu hu1⟩

theorem phase_fibre_zero {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi) :
    phaseClockFibre 0 phi=∅ := by
  ext u
  constructor
  · intro hu
    exact (general_phase_inner 0 hp hpt hu.2).1 rfl
  · intro hu
    cases hu

theorem fibre_floor_level (m : ℤ) {phi u : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (he : Circle.exp (angle_m m u)=Circle.exp phi) :
    (m : ℝ)*flatTime u=(⌊(m : ℝ)*flatTime u⌋ : ℤ)+phi/(2*Real.pi) := by
  obtain ⟨k,hk⟩ := (circle_phase_level m phi u).mp he
  have hf := phase_fraction_bounds hp hpt
  have hfloor : ⌊(m : ℝ)*flatTime u⌋=k :=
    Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [hfloor]
  exact hk
end Poincare4D.ActualIntegerGeneralPhaseFibers
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.circle_phase_level
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.general_phase_inner
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.fibre_floor_level
