import UnitCurvedTorusTarget
import PatchCutoff
import FrequencyIncidence

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedTorusPhaseReduction
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualIntegerFrequencyTwistPatch
open ActualUnitCapCurvedTorusIncidence
abbrev Plane := ℝ × ℝ

def phaseA (z : Circle) (v : ℝ) : ℝ := ClosedBoundaryTwistPatch.cutoff v*(z : ℂ).im
def phaseB (z : Circle) (v : ℝ) : ℝ :=
  ClosedBoundaryTwistPatch.cutoff v*(-(z : ℂ).im/2+v*(1-(z : ℂ).re))
def phaseReduced (beta : ℂ) (epsilon : ℝ) (z : Circle) (v : ℝ) : Plane :=
  (1+ClosedBoundaryTwistPatch.cutoff v*((z : ℂ).re-1),
    2*(beta.re*phaseA z v+beta.im*phaseB z v)+epsilon*v*((phaseA z v)^2+(phaseB z v)^2))

/-- Literal real phase variables, independent of any integer frequency. -/
def phaseLift (beta : ℂ) (epsilon : ℝ) (p : Plane) : Plane :=
  let chi := ClosedBoundaryTwistPatch.cutoff p.2
  let A := chi*Real.sin p.1
  let B := chi*(-Real.sin p.1/2+p.2*(1-Real.cos p.1))
  (1+chi*(Real.cos p.1-1),2*(beta.re*A+beta.im*B)+epsilon*p.2*(A^2+B^2))

def phaseBase : Plane := (Real.pi/2,1/2)
def phaseJacobian (beta : ℂ) : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (beta.im • ContinuousLinearMap.fst ℝ ℝ ℝ+
      (2*beta.im) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- True physical torus on the WHOLE rectangle, explicitly retaining v=0. -/
def curvedPhasePhysicalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
    ∀ q∈ClosedBoundaryTwistPatch.rectangle,
      L.capNew (unitSource theta0 L.P.epsilon q)∈chartUnitTorus c ↔
        q.2=0 ∨ phaseReduced beta L.P.epsilon (Circle.exp (angle_m m q.1)) q.2=(0,0)

/-- Rescaling has REMOVED the trivial boundary root: even v=0 is included
in the actual unique independent-phase root classification. -/
def curvedPhaseUniqueZeroTarget : Prop :=
  ∀ beta : ℂ,‖beta‖=1 → beta.re=0 →
    ∀ (z : Circle) (v : ℝ),v∈Icc (0 : ℝ) 2 →
      (phaseReduced beta 0 z v=(0,0) ↔ z=Circle.exp (Real.pi/2) ∧ v=1/2)

/-- Actual real smoothness, actual zero, actual derivative and determinant.
No regularity, matrix identity or successful implicit-function data is input. -/
def curvedPhaseJetTarget : Prop :=
  ∀ beta : ℂ,‖beta‖=1 → beta.re=0 →
    (∀ epsilon : ℝ,ContDiff ℝ ∞ (phaseLift beta epsilon)) ∧
    (∀ epsilon t v : ℝ,phaseLift beta epsilon (t,v)=phaseReduced beta epsilon (Circle.exp t) v) ∧
    phaseLift beta 0 phaseBase=(0,0) ∧
    HasFDerivAt (phaseLift beta 0) (phaseJacobian beta) phaseBase ∧
    (phaseJacobian beta).toLinearMap.det= -2*beta.im ∧
    (phaseJacobian beta).toLinearMap.det≠0
end Poincare4D.ActualCurvedTorusPhaseReduction
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhasePhysicalTarget
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseUniqueZeroTarget
#print axioms Poincare4D.ActualCurvedTorusPhaseReduction.curvedPhaseJetTarget
