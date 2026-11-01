import UnitCapInsertionMain
import UniformCompactCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitUniformIntegerInsertion
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom
open ActualUnitPolarTwistPatch ActualUnitCapIntegerInsertion ActualUnitSourcePolarCoordinates
/-- One actual physical scale chosen BEFORE every integer frequency. -/
def unitUniformPhysicalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (bound : ℝ),0<bound →
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<bound ∧ epsilon<1/4 ∧
      ∀ m : ℤ,∃ P : UnitPolarTwistData E m bound,P.epsilon=epsilon
/-- The genuine global cap family has SAME E/D/commonBound/epsilon for all m;
only the auxiliary negative cutoff width and open domains may depend on m. -/
def unitUniformInsertionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ),0<caller →
    ∃ (D : SourcePolarData theta0 a) (b epsilon : ℝ),
      0<b ∧ b≤1/4 ∧ 0<epsilon ∧ epsilon<min caller b ∧
      ∀ m : ℤ,∃ L : UnitCapIntegerInsertionData E m caller,
        L.D=D ∧ L.commonBound=b ∧ L.P.epsilon=epsilon
end Poincare4D.ActualUnitUniformIntegerInsertion
#print axioms Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformPhysicalTarget
#print axioms Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformInsertionTarget
