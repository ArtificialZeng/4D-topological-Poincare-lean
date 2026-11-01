import GenuineTorusCountTarget
import UnitCurvedTorusMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapTorusSourceTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualUnitCapCurvedTorusIncidence ActualUnitCapGenuineTorusCount
abbrev Plane := ℝ × ℝ

def unitTorusSourceGeometryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
      physicalTorusSources L=modelTorusHits beta L.P.epsilon m ∧
      Injective (fun q : ClosedBoundaryTwistPatch.rectangle =>
        L.capNew (unitSource theta0 L.P.epsilon q.val))

def unitTorusSourceImageTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
      (∃ e : physicalTorusSources L ≃ modelTorusHits beta L.P.epsilon m,
        ∀ q,(e q).val=q.val) ∧
      (∃ e : modelTorusHits beta L.P.epsilon m ≃ physicalTorusImages L,
        ∀ q,(e q).val=L.capNew (unitSource theta0 L.P.epsilon q.val)) ∧
      ((physicalTorusSources L).Finite ↔ (modelTorusHits beta L.P.epsilon m).Finite) ∧
      ((physicalTorusImages L).Finite ↔ (modelTorusHits beta L.P.epsilon m).Finite) ∧
      Nat.card (physicalTorusSources L)=Nat.card (modelTorusHits beta L.P.epsilon m) ∧
      Nat.card (physicalTorusImages L)=Nat.card (modelTorusHits beta L.P.epsilon m)
end Poincare4D.ActualUnitCapTorusSourceTransfer
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceGeometryTarget
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceImageTarget
