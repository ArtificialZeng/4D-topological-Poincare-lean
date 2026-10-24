import KinkyBlockCylinderMain
/-! Scratch (no receipt): is the presentation identity of clause (3) definitional? -/
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Poincare4D Poincare4D.ActualReembeddingContract DifferentialGeometry.Topology
open Poincare4D.ActualPlumbingMappingCylinder (PositiveTime unitTime)
example {n : ℕ} (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime) :
    ActualKinkyBlockMappingCylinder.positiveRay sign p =
      (ActualKinkyBlockMappingCylinder.blockPresentation sign).realization
        (mappingCylinderProduct (ActualKinkyBlockMappingCylinder.blockProjection sign) (p.1, unitTime p.2)) := rfl
