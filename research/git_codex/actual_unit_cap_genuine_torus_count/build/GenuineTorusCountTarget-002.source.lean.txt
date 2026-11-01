import GeneralPhaseMain
import CurvedPhaseMain
import UnitCurvedTorusMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualIntegerFrequencyTwistPatch ActualUnitCapCurvedTorusIncidence
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit ActualCurvedPhaseGlobalRoot
open ActualIntegerGeneralPhaseFibers

abbrev Plane := ℝ × ℝ

/-- Literal two true normal defining equations of the curved torus. -/
def torusReading (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) : Plane :=
  let p := multiPatch m q
  (p 2, 2*(beta.re*p 1+beta.im*p 3)+epsilon*((p 1)^2+(p 3)^2))

def modelTorusHits (beta : ℂ) (epsilon : ℝ) (m : ℤ) : Set Plane :=
  {q | q∈ClosedBoundaryTwistPatch.rectangle ∧ 0<q.2 ∧ torusReading beta epsilon m q=(0,0)}

def genuineTorusModelCountTarget : Prop :=
  ∀ beta : ℂ, ‖beta‖=1 → beta.re=0 →
  ∃ delta : ℝ, 0<delta ∧
    ∀ epsilon : ℝ, |epsilon|<delta → ∀ m : ℤ,
      (modelTorusHits beta epsilon m).Finite ∧
      Nat.card (modelTorusHits beta epsilon m)=m.natAbs ∧
      ∀ q∈modelTorusHits beta epsilon m,
        1/4<q.1 ∧ q.1<3/4 ∧ 1/4<q.2 ∧ q.2<3/4 ∧
        (fderiv ℝ (torusReading beta epsilon m) q).IsInvertible

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def physicalTorusSources (L : UnitCapIntegerInsertionData E m caller) : Set Plane :=
  {q | q∈ClosedBoundaryTwistPatch.rectangle ∧ 0<q.2 ∧
    L.capNew (unitSource theta0 L.P.epsilon q)∈chartUnitTorus c}

def physicalTorusImages (L : UnitCapIntegerInsertionData E m caller) : Set X :=
  (fun q : Plane => L.capNew (unitSource theta0 L.P.epsilon q)) '' physicalTorusSources L

def genuineTorusPhysicalCountTarget : Prop :=
  ∀ beta : ℂ, ‖beta‖=1 → beta.re=0 →
  ∃ delta : ℝ, 0<delta ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (a : ℝ) (U : Set X)
      (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
      (L : UnitCapIntegerInsertionData E m caller), L.P.epsilon<delta →
      physicalTorusSources L=modelTorusHits beta L.P.epsilon m ∧
      (physicalTorusSources L).Finite ∧ Nat.card (physicalTorusSources L)=m.natAbs ∧
      (physicalTorusImages L).Finite ∧ Nat.card (physicalTorusImages L)=m.natAbs ∧
      ∀ q∈physicalTorusSources L,
        (fderiv ℝ (torusReading beta L.P.epsilon m) q).IsInvertible

end Poincare4D.ActualUnitCapGenuineTorusCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusModelCountTarget
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusPhysicalCountTarget
