import KinkyBlockCylinderMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveRayOpenNext
open Set Topology unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract
open ActualPlumbingMappingCylinder (PositiveTime unitTime)

/-- **UNPROVED specification (CL-ACTUAL-POSITIVE-RAY-OPEN).** The existing positive ray is an open embedding, with
range exactly the core complement. It is the positive chart of the actual mapping-cylinder presentation.

NOT claimed: framing, Casson moves, 4.3, DET. -/
def positiveRayOpenTarget : Prop :=
  -- (1) the existing positive ray is an OPEN embedding into the original block
  (∀ (n : ℕ) (sign : Fin n → Bool), IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)) ∧
  -- (2) its range is EXACTLY the complement of the original core
  (∀ (n : ℕ) (sign : Fin n → Bool),
    range (ActualKinkyBlockMappingCylinder.positiveRay sign) = (range (FiniteKinkCore.coreDisk sign))ᶜ) ∧
  -- (3) it is the positive product chart of the ACTUAL mapping-cylinder presentation
  (∀ (n : ℕ) (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime),
    ActualKinkyBlockMappingCylinder.positiveRay sign p =
      (ActualKinkyBlockMappingCylinder.blockPresentation sign).realization
        (mappingCylinderProduct (ActualKinkyBlockMappingCylinder.blockProjection sign) (p.1, unitTime p.2))) ∧
  -- (4) the positive product part of the ordinary mapping cylinder is an open embedding
  (∀ (n : ℕ) (sign : Fin n → Bool),
    IsOpenEmbedding (fun p : PositiveBoundary sign × PositiveTime =>
      mappingCylinderProduct (ActualKinkyBlockMappingCylinder.blockProjection sign) (p.1, unitTime p.2)))

end Poincare4D.ActualPositiveRayOpenNext

#print axioms Poincare4D.ActualPositiveRayOpenNext.positiveRayOpenTarget
