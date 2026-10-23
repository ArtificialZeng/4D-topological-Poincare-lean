import EdgeAndPortBlockMain
import EdgeAndPortRawType

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder ActualMultiportCoreNDR
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)

theorem raw_actualEdgeAndPortNDRTarget :
  ∀ (n : ℕ) (sign : Fin n → Bool),
    Nonempty (NDRData (PositiveBoundary sign) ((edge sign ∪ {b | ∃ k, b∈originalCore sign k}))) :=
  actualEdgeAndPortNDRTarget_holds

theorem raw_actualEdgeAndPortBlockTarget :
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (D : NDRData (PositiveBoundary sign) ((edge sign ∪ {b | ∃ k, b∈originalCore sign k})))
      (H : C(I × Block sign,Block sign))
      (R : StrongDeformationRetract (((range (FiniteKinkCore.coreDisk sign) ∪ negativeFace sign) ∪ {x | ∃ (k : Fin n) (z : loopCircle) (t : I), blockRay sign (originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k),t)=x}))),
      (∀ x,H (0,x)=x) ∧
      (∀ (s : I) x,x∈((range (FiniteKinkCore.coreDisk sign) ∪ negativeFace sign) ∪ {x | ∃ (k : Fin n) (z : loopCircle) (t : I), blockRay sign (originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k),t)=x}) → H (s,x)=x) ∧
      (∀ x,H (1,x)∈((range (FiniteKinkCore.coreDisk sign) ∪ negativeFace sign) ∪ {x | ∃ (k : Fin n) (z : loopCircle) (t : I), blockRay sign (originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k),t)=x})) ∧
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
      (∀ x,(R.retraction x).val=H (1,x)) :=
  actualEdgeAndPortBlockTarget_holds

example : rawEdgeAndPortNDR=actualEdgeAndPortNDRTarget := rfl
example : rawEdgeAndPortBlock=actualEdgeAndPortBlockTarget := rfl
#print axioms raw_actualEdgeAndPortNDRTarget
#print axioms raw_actualEdgeAndPortBlockTarget
end Poincare4D.ActualEdgeAndPortNDR
