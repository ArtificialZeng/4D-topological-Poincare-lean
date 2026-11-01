import UnitGClearRepairMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCurvedTorusIncidence
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualIntegerFrequencyTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual image of the unit torus through the genuine partial chart source. -/
def chartUnitTorus (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) : Set X :=
  c '' {p : ℂ × ℂ | p∈c.source ∧ ‖p.1‖=1 ∧ ‖p.2‖=1}

def curvedTorusEquation (beta : ℂ) (epsilon : ℝ) (m : ℤ)
    (q : ActualBoundaryTwistStrip.Plane) : Prop :=
  multiPatch m q 2=0 ∧
    2*(beta.re*multiPatch m q 1+beta.im*multiPatch m q 3)+
      epsilon*((multiPatch m q 1)^2+(multiPatch m q 3)^2)=0

/-- Actual physical curved-torus incidence. No linear-sheet identification
or successful incidence/avoidance premise is accepted. -/
def unitCapCurvedTorusIncidenceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
    ∀ q∈ClosedBoundaryTwistPatch.rectangle,
      L.capNew (unitSource theta0 L.P.epsilon q)∈chartUnitTorus c ↔
        curvedTorusEquation beta L.P.epsilon m q

/-- The existing flat-sheet added points are not literal curved-torus hits
when beta is purely imaginary. No conclusion about nearby hits is claimed. -/
def unitCapFlatAddedNotTorusTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 → beta.re=0 →
    ∀ q∈addedSource m,L.capNew (unitSource theta0 L.P.epsilon q)∉chartUnitTorus c

end Poincare4D.ActualUnitCapCurvedTorusIncidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.unitCapCurvedTorusIncidenceTarget
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.unitCapFlatAddedNotTorusTarget
