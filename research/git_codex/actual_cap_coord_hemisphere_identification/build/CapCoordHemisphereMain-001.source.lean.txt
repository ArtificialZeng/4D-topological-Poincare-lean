import CapCoordHemisphereCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCapCoordHemisphereIdentification
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCompressionCapPairing (capReflect)

theorem actual_cap_coord_hemisphere_identification : capCoordHemisphereTarget :=
  capCoordHemisphereTarget_holds

/-- Complete literal original-source homeomorphisms and all frozen outputs. -/
theorem actual_cap_coord_hemisphere_identification_literal :
  ∃ L : lowerCap ≃ₜ disk, ∃ U : upperCap ≃ₜ disk,
    (∀ p : lowerCap,(L p).val=CompressionSphere.capCoord p.val) ∧
    (∀ p : upperCap,(U p).val=CompressionSphere.capCoord p.val) ∧
    (∀ z : disk,capReflect (L.symm z).val=(U.symm z).val) ∧
    (∀ z : disk,z.val∈interior disk →
      CompressionSphere.sh (L.symm z).val < -(1/2 : ℝ) ∧
      (1/2 : ℝ) < CompressionSphere.sh (U.symm z).val) ∧
    (∀ z : disk,
      Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (L.symm z).val) ∧
      Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (U.symm z).val)) :=
  actual_cap_coord_hemisphere_identification

end Poincare4D.ActualCapCoordHemisphereIdentification
#print axioms Poincare4D.ActualCapCoordHemisphereIdentification.actual_cap_coord_hemisphere_identification
#print axioms Poincare4D.ActualCapCoordHemisphereIdentification.actual_cap_coord_hemisphere_identification_literal
