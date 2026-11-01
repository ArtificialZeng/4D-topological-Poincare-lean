import UnitCapBottomTarget
import IntegerTraceTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCircleAngularClock
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitCapNativeBottomCoordinates ActualIntegerFramingObstruction

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def clockRate (L : UnitCapIntegerInsertionData E m caller) : ℝ := 2*Real.pi/L.P.epsilon
def angularClock (L : UnitCapIntegerInsertionData E m caller) (t : Arc) : Circle :=
  bottomTheta L 0 * circleParameter ((t : ℝ) : Turns)

/-- SAME actual L/epsilon, whole positive circle and real endpoint wrap.
No global inverse/log or successful angular-coverage input is accepted. -/
structure UnitCircleAngularClockData (L : UnitCapIntegerInsertionData E m caller) where
  bottom_formula : ∀ u : Arc,bottomTheta L u=theta0*Circle.exp (L.P.epsilon*((u : ℝ)-1/2))
  bottom_zero : bottomTheta L 0=theta0*Circle.exp (-L.P.epsilon/2)
  bottom_one : bottomTheta L 1=theta0*Circle.exp (L.P.epsilon/2)
  clock_zero : angularClock L 0=bottomTheta L 0
  clock_one : angularClock L 1=bottomTheta L 0
  early : ∀ t : Arc,clockRate L*(t : ℝ)≤1 →
    angularClock L t=bottomTheta L (Set.projIcc 0 1 zero_le_one (clockRate L*(t : ℝ)))
  late : ∀ t : Arc,1≤clockRate L*(t : ℝ) →
    ¬∃ u : Arc,0<(u : ℝ) ∧ (u : ℝ)<1 ∧ bottomTheta L u=angularClock L t

def unitCircleAngularClockTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),Nonempty (UnitCircleAngularClockData L)
end Poincare4D.ActualUnitCircleAngularClock
#print axioms Poincare4D.ActualUnitCircleAngularClock.unitCircleAngularClockTarget
