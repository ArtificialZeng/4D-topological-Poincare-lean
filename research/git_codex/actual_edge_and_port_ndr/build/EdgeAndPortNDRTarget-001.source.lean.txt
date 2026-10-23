import CornerEdgeNDRConsumer
import MultiportNDRMain
import MultiportBlockTarget
import BlockNegativeCollapseCore
import RelativeCylinderRetract

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder ActualMultiportCoreNDR
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)

/-- Both incoming whole-edge and outgoing original port-core boundary data. -/
def edgeAndPorts {n : ℕ} (sign : Fin n → Bool) : Set (PositiveBoundary sign) :=
  edge sign ∪ allOriginalCores sign

/-- The original core, entire incoming negative face, and every outgoing original port ray. -/
def edgeAndPortSpine {n : ℕ} (sign : Fin n → Bool) : Set (Block sign) :=
  (range (FiniteKinkCore.coreDisk sign) ∪ negativeFace sign) ∪
    {x | ∃ (k : Fin n) (z : loopCircle) (t : I),
      blockRay sign (originalPositiveTube sign k
        (z,ExplicitFiniteGeneratorTubes.center sign k),t)=x}

def actualEdgeAndPortNDRTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    Nonempty (NDRData (PositiveBoundary sign) (edgeAndPorts sign))

/-- All witnesses are constructed on the SAME original finite signed block. -/
def actualEdgeAndPortBlockTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (D : NDRData (PositiveBoundary sign) (edgeAndPorts sign))
      (H : C(I × Block sign,Block sign))
      (R : StrongDeformationRetract (edgeAndPortSpine sign)),
      (∀ x,H (0,x)=x) ∧
      (∀ (s : I) x,x∈edgeAndPortSpine sign → H (s,x)=x) ∧
      (∀ x,H (1,x)∈edgeAndPortSpine sign) ∧
      (∀ (s : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n))
        (w : GlobalPlumbingPushOff.NormalDisk),
        H (s,FiniteCorrectedOuterMark.correctedMark sign (z,w))=
          FiniteCorrectedOuterMark.correctedMark sign (z,w)) ∧
      (∀ (k : Fin n) (s : I) (z : loopCircle) (t : I),
        H (s,blockRay sign (originalPositiveTube sign k
          (z,ExplicitFiniteGeneratorTubes.center sign k),t))=
          blockRay sign (originalPositiveTube sign k
            (z,ExplicitFiniteGeneratorTubes.center sign k),t)) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        H (s,blockRay sign (b,t))=blockRay sign (cylinderMotion D (s,(b,t)))) ∧
      R.homotopy.toHomotopy.toContinuousMap=H ∧
      (∀ x,(R.retraction x).val=H (1,x))

end Poincare4D.ActualEdgeAndPortNDR
