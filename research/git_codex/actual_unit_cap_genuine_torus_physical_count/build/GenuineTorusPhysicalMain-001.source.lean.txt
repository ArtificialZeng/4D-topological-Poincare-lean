import GenuineTorusPhysicalCore
import GenuineTorusModelMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGenuineTorusPhysicalCount
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualUnitCapCurvedTorusIncidence ActualUnitCapGenuineTorusCount
open ActualUnitCapTorusSourceTransfer

theorem actual_unit_cap_genuine_torus_physical_count : genuineTorusPhysicalCountTarget :=
  genuineTorusPhysicalCountTarget_holds

theorem actual_unit_cap_genuine_torus_physical_count_literal :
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
        (fderiv ℝ (torusReading beta L.P.epsilon m) q).IsInvertible := actual_unit_cap_genuine_torus_physical_count

end Poincare4D.ActualUnitCapGenuineTorusPhysicalCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusPhysicalCount.actual_unit_cap_genuine_torus_physical_count
