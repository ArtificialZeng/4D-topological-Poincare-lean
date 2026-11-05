import CompactDiskSphereCoverCore
import CapPairingCore
import CompressionHemisphereRankTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCapCoordHemisphereIdentification
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCompressionCapPairing (capReflect)

def lowerCap : Set (CellBoundary 3) :=
  {p | CompressionSphere.sh p ≤ -(1/2 : ℝ)}

def upperCap : Set (CellBoundary 3) :=
  {p | (1/2 : ℝ) ≤ CompressionSphere.sh p}

def disk : Set ℂ := closedBall (0:ℂ) 1

/-- Exact source identification for the two ORIGINAL closed hemispherical
caps. Reflection compares the SAME disk coordinate, never distinct perturbed
physical endpoints. Native rank is the old canonical-sphere derivative. -/
def capCoordHemisphereTarget : Prop :=
  ∃ L : lowerCap ≃ₜ disk, ∃ U : upperCap ≃ₜ disk,
    (∀ p : lowerCap,(L p).val=CompressionSphere.capCoord p.val) ∧
    (∀ p : upperCap,(U p).val=CompressionSphere.capCoord p.val) ∧
    (∀ z : disk,capReflect (L.symm z).val=(U.symm z).val) ∧
    (∀ z : disk,z.val∈interior disk →
      CompressionSphere.sh (L.symm z).val < -(1/2 : ℝ) ∧
      (1/2 : ℝ) < CompressionSphere.sh (U.symm z).val) ∧
    (∀ z : disk,
      Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (L.symm z).val) ∧
      Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (U.symm z).val))

end Poincare4D.ActualCapCoordHemisphereIdentification
#print axioms Poincare4D.ActualCapCoordHemisphereIdentification.capCoordHemisphereTarget
