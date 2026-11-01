import UnitCircleAngularTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCircleAngularClock
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitCapNativeBottomCoordinates ActualIntegerFramingObstruction ActualUnitPolarTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

/-- Literal source formula, retaining the original theta0 and actual epsilon. -/
theorem bottom_formula (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    bottomTheta L u=theta0*Circle.exp (L.P.epsilon*((u : ℝ)-1/2)) := by
  apply Subtype.ext
  change unitSource theta0 L.P.epsilon ((u : ℝ),0)=_
  simp only [unitSource,mul_zero,Complex.ofReal_zero,sub_zero,mul_one,
    Circle.coe_mul,Circle.coe_exp]
  congr 2
  ring

theorem bottom_zero (L : UnitCapIntegerInsertionData E m caller) :
    bottomTheta L 0=theta0*Circle.exp (-L.P.epsilon/2) := by
  rw [bottom_formula]
  congr 2
  change L.P.epsilon*((0 : ℝ)-1/2) = -L.P.epsilon/2
  ring

theorem bottom_one (L : UnitCapIntegerInsertionData E m caller) :
    bottomTheta L 1=theta0*Circle.exp (L.P.epsilon/2) := by
  rw [bottom_formula]
  congr 2
  change L.P.epsilon*((1 : ℝ)-1/2) = L.P.epsilon/2
  ring

/-- Actual bottom phase is measured from its true start, not theta0. -/
theorem bottom_from_start (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    bottomTheta L u=bottomTheta L 0*Circle.exp (L.P.epsilon*(u : ℝ)) := by
  rw [bottom_formula,bottom_zero,mul_assoc,←Circle.exp_add]
  congr 2
  ring

/-- Actual quotient circle parameter, with its positive 2*pi angular clock. -/
theorem clock_phase (L : UnitCapIntegerInsertionData E m caller) (t : Arc) :
    angularClock L t=bottomTheta L 0*Circle.exp (2*Real.pi*(t : ℝ)) := by
  rw [angularClock,circleParameter_coe]

theorem clock_zero (L : UnitCapIntegerInsertionData E m caller) :
    angularClock L 0=bottomTheta L 0 := by
  rw [clock_phase]
  change bottomTheta L 0*Circle.exp (2*Real.pi*(0 : ℝ))=bottomTheta L 0
  simp only [mul_zero,Circle.exp_zero,mul_one]

/-- The late endpoint wraps to the START, not the bottom's distinct end. -/
theorem clock_one (L : UnitCapIntegerInsertionData E m caller) :
    angularClock L 1=bottomTheta L 0 := by
  rw [clock_phase]
  change bottomTheta L 0*Circle.exp (2*Real.pi*(1 : ℝ))=bottomTheta L 0
  rw [mul_one,Circle.exp_two_pi,mul_one]

theorem clock_scaled (L : UnitCapIntegerInsertionData E m caller) (t : Arc) :
    L.P.epsilon*(clockRate L*(t : ℝ))=2*Real.pi*(t : ℝ) := by
  unfold clockRate
  field_simp [L.P.positive.ne']

theorem clock_early (L : UnitCapIntegerInsertionData E m caller) (t : Arc)
    (ht : clockRate L*(t : ℝ)≤1) :
    angularClock L t=bottomTheta L (Set.projIcc 0 1 zero_le_one (clockRate L*(t : ℝ))) := by
  have hk : 0<clockRate L := div_pos (by positivity) L.P.positive
  have hn : 0≤clockRate L*(t : ℝ) := mul_nonneg hk.le t.property.1
  have hp : ((Set.projIcc 0 1 zero_le_one (clockRate L*(t : ℝ)) : Arc) : ℝ)=
      clockRate L*(t : ℝ) := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hn,ht⟩]
  rw [clock_phase,bottom_from_start L (Set.projIcc 0 1 zero_le_one (clockRate L*(t : ℝ))),hp,clock_scaled]

/-- Both positive angles lie in (0,2*pi], including t=1. Thus the real
Mathlib angular injection covers the wrap without a global logarithm. -/
theorem clock_late (L : UnitCapIntegerInsertionData E m caller) (t : Arc)
    (ht : 1≤clockRate L*(t : ℝ)) :
    ¬∃ u : Arc,0<(u : ℝ) ∧ (u : ℝ)<1 ∧ bottomTheta L u=angularClock L t := by
  rintro ⟨u,hu0,hu1,heq⟩
  have hangle : L.P.epsilon≤2*Real.pi*(t : ℝ) := by
    have hs := mul_le_mul_of_nonneg_left ht L.P.positive.le
    rw [mul_one,clock_scaled] at hs
    exact hs
  have htangle : 2*Real.pi*(t : ℝ)∈Ioc (0 : ℝ) (2*Real.pi) :=
    ⟨L.P.positive.trans_le hangle,
      (mul_le_mul_of_nonneg_left t.property.2 (by positivity)).trans_eq (mul_one _)⟩
  have hueps : L.P.epsilon*(u : ℝ)<L.P.epsilon := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hu1 L.P.positive
  have huangle : L.P.epsilon*(u : ℝ)∈Ioc (0 : ℝ) (2*Real.pi) := by
    refine ⟨mul_pos L.P.positive hu0,?_⟩
    exact (hueps.trans (L.P.below_quarter.trans (by nlinarith [Real.two_le_pi]))).le
  rw [bottom_from_start,clock_phase] at heq
  have hexp := mul_left_cancel heq
  have hsame := Circle.exp_injOn_Ioc (a := (0 : ℝ)) (b := 2*Real.pi)
    (by simp only [sub_zero,le_refl]) huangle htangle hexp
  linarith
end Poincare4D.ActualUnitCircleAngularClock
#print axioms Poincare4D.ActualUnitCircleAngularClock.clock_early
#print axioms Poincare4D.ActualUnitCircleAngularClock.clock_late
