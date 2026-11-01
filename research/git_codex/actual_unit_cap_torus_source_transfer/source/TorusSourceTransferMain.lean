import TorusSourceImage

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapTorusSourceTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualUnitCapCurvedTorusIncidence ActualUnitCapGenuineTorusCount

theorem actual_unit_cap_torus_source_geometry : unitTorusSourceGeometryTarget :=
  unitTorusSourceGeometryTarget_holds
theorem actual_unit_cap_torus_source_image : unitTorusSourceImageTarget :=
  unitTorusSourceImageTarget_holds

theorem actual_unit_cap_torus_source_geometry_literal :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
      (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
      (L : UnitCapIntegerInsertionData E m caller),‖beta‖=1 →
        physicalTorusSources L=modelTorusHits beta L.P.epsilon m ∧
        Injective (fun q : ClosedBoundaryTwistPatch.rectangle =>
          L.capNew (unitSource theta0 L.P.epsilon q.val)) :=
  actual_unit_cap_torus_source_geometry

theorem actual_unit_cap_torus_source_image_literal :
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
        Nat.card (physicalTorusImages L)=Nat.card (modelTorusHits beta L.P.epsilon m) :=
  actual_unit_cap_torus_source_image
end Poincare4D.ActualUnitCapTorusSourceTransfer
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_geometry
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_image
