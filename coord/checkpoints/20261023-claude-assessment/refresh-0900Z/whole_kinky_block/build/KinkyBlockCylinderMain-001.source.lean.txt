import KinkyBlockCylinderInjection
import KinkyBlockCylinderNegative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract
variable {n : ℕ}

/-- Actual presentation of the original signed finite kinky block. The
positive-time bijection is proved on its literal quotient and complete ports. -/
def blockPresentation (sign : Fin n → Bool) : BlockMappingCylinderPresentation sign where
  projection := blockProjection sign
  realization := blockHomeomorphOfPositive sign (positiveRay_injective sign)
    (positiveRay_away sign) (positiveRay_cover sign)
  on_core := fun c => by
    rw [blockHomeomorphOfPositive_apply,blockRealization_core]
  on_positive_boundary := fun a => by
    rw [blockHomeomorphOfPositive_apply,blockRealization_freeEnd]
  corner_eq := ActualKinkyBlockCorner.actualKinkyCornerTarget_holds n sign
  projection_edge := blockProjection_edge sign
  relative_negative_face := by
    change blockRealization sign '' negativeCylinder sign (blockProjection sign) = negativeFace sign
    exact blockRealization_negative sign

/-- The unchanged p.379 topological mapping-cylinder target. No geometric
presentation, successful extension, or fiber-preserving retraction is assumed. -/
theorem kinkyBlockMappingCylinderTarget_holds : kinkyBlockMappingCylinderTarget := by
  intro n sign
  exact ⟨blockPresentation sign⟩

/-- Exact consumer originally frozen in c14ad62aa. -/
theorem actualBlockMappingCylinderTarget_holds : actualBlockMappingCylinderTarget :=
  kinkyBlockMappingCylinderTarget_holds

end Poincare4D.ActualKinkyBlockMappingCylinder

#print axioms Poincare4D.ActualKinkyBlockMappingCylinder.kinkyBlockMappingCylinderTarget_holds
#print axioms Poincare4D.ActualKinkyBlockMappingCylinder.actualBlockMappingCylinderTarget_holds
