import MultiportBlockCore
import MultiportNDRResidents

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder

theorem raw_actualMultiportCoreNDRTarget :
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ D : NDRData (PositiveBoundary sign) (allOriginalCores sign),
      (∀ (k : Fin n) (t : I) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        D.motion (t,originalPositiveTube sign k (z,w)) =
          originalPositiveTube sign k
            (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) t w)) ∧
      (∀ (k : Fin n) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        (D.distance (originalPositiveTube sign k (z,w)) : ℝ) =
          min (‖(w : Plane)‖ / ExplicitFiniteGeneratorTubes.radius sign k) 1) ∧
      ∃ K : Set (PositiveBoundary sign), IsCompact K ∧
        Disjoint K {b | b.val ∈ range (FiniteChildOuterCollar.collar sign)} ∧
        (∀ (t : I) b, b ∉ K → D.motion (t,b) = b) := by
  exact actualMultiportCoreNDRTarget_holds

#print axioms raw_actualMultiportCoreNDRTarget

theorem raw_actualMultiportBlockCollapseTarget :
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (D : NDRData (PositiveBoundary sign) (allOriginalCores sign)),
      (∀ (k : Fin n) (s : I) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        D.motion (s,originalPositiveTube sign k (z,w)) =
          originalPositiveTube sign k
            (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) s w)) ∧
      (∀ (k : Fin n) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        (D.distance (originalPositiveTube sign k (z,w)) : ℝ) =
          min (‖(w : Plane)‖ / ExplicitFiniteGeneratorTubes.radius sign k) 1) ∧
      (∃ K : Set (PositiveBoundary sign), IsCompact K ∧
        Disjoint K {b | b.val ∈ range (FiniteChildOuterCollar.collar sign)} ∧
        (∀ (s : I) b, b ∉ K → D.motion (s,b) = b)) ∧
      ∃ H : C(I × Block sign,Block sign),
        (∀ x, H (0,x) = x) ∧
        (∀ (s : I) (c : ActualCore sign), H (s,c.val) = c.val) ∧
        (∀ (s : I) x, x ∈ allPortSpine sign → H (s,x) = x) ∧
        (∀ x, H (1,x) ∈ allPortSpine sign) ∧
        (∀ (s : I) (b : PositiveBoundary sign) (t : I),
          H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) ∧
        (∀ (k : Fin n) (s : I) (z : loopCircle)
          (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) (t : I),
          H (s,blockRay sign (originalPositiveTube sign k (z,w),t)) =
            blockRay sign
              (originalPositiveTube sign k
                (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k)
                  (motionTime s t (D.distance (originalPositiveTube sign k (z,w)))) w),
               cylinderHeight s t (D.distance (originalPositiveTube sign k (z,w))))) := by
  exact actualMultiportBlockCollapseTarget_holds

#print axioms raw_actualMultiportBlockCollapseTarget

end Poincare4D.ActualMultiportCoreNDR
