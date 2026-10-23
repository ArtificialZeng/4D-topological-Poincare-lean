import KinkyBlockCylinderMain
import RelativeCylinderTarget
import DifferentialGeometry.Topology.Homotopy.DeformationRetract

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockNegativeFaceCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder RelativeMappingCylinderCollapse
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
variable {n : ℕ}

/-- The original core together with the ENTIRE original corrected attaching face. -/
def coreAndNegative (sign : Fin n → Bool) : Set (Block sign) :=
  range (FiniteKinkCore.coreDisk sign) ∪ negativeFace sign

/-- All original data are produced from `n/sign`; the edge NDR is not a premise.
This is a one-block statement, not a compatible Stage-wide collapse. -/
def actualBlockNegativeFaceCollapseTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (D : NDRData (PositiveBoundary sign) (edge sign))
      (H : C(I × Block sign,Block sign))
      (R : StrongDeformationRetract (coreAndNegative sign)),
      (∀ x, H (0,x) = x) ∧
      (∀ (s : I) x, x ∈ coreAndNegative sign → H (s,x) = x) ∧
      (∀ x, H (1,x) ∈ coreAndNegative sign) ∧
      (∀ (s : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n))
        (w : GlobalPlumbingPushOff.NormalDisk),
        H (s,FiniteCorrectedOuterMark.correctedMark sign (z,w)) =
          FiniteCorrectedOuterMark.correctedMark sign (z,w)) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) ∧
      R.homotopy.toHomotopy.toContinuousMap = H ∧
      (∀ x, (R.retraction x).val = H (1,x))

end Poincare4D.ActualBlockNegativeFaceCollapse
