import BlockPortCollapseMain
import BlockPortCollapseRaw

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockPortRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR
open RelativeMappingCylinderCollapse

/-- The actual producer applied to the complete expanded original target. -/
theorem actual_original_port_collapse :
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    ∃ (D : NDRData (PositiveBoundary sign) (originalCore sign k)),
      (∀ (s : I) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        D.motion (s,originalPositiveTube sign k (z,w)) =
          originalPositiveTube sign k (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) s w)) ∧
      (∀ (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        (D.distance (originalPositiveTube sign k (z,w)) : ℝ) =
          min (‖(w : Plane)‖ / ExplicitFiniteGeneratorTubes.radius sign k) 1) ∧
      (∃ K : Set (PositiveBoundary sign), IsCompact K ∧
        Disjoint K {b | b.val ∈ range (FiniteChildOuterCollar.collar sign)} ∧
        (∀ (s : I) b, b ∉ K → D.motion (s,b) = b)) ∧
      ∃ H : C(I × Block sign,Block sign),
        (∀ x, H (0,x) = x) ∧
        (∀ (s : I) (c : ActualCore sign), H (s,c.val) = c.val) ∧
        (∀ (s : I) (z : loopCircle) (t : I),
          H (s,blockRay sign (originalPositiveTube sign k
            (z,ExplicitFiniteGeneratorTubes.center sign k),t)) =
            blockRay sign (originalPositiveTube sign k
              (z,ExplicitFiniteGeneratorTubes.center sign k),t)) ∧
        (∀ (s : I) x, x ∈ portSpine sign k → H (s,x) = x) ∧
        (∀ x, H (1,x) ∈ portSpine sign k) ∧
        (∀ (s : I) (b : PositiveBoundary sign) (t : I),
          H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) ∧
        (∀ (s : I) (z : loopCircle)
          (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) (t : I),
          H (s,blockRay sign (originalPositiveTube sign k (z,w),t)) =
            blockRay sign
              (originalPositiveTube sign k (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k)
                (motionTime s t (D.distance (originalPositiveTube sign k (z,w)))) w),
               cylinderHeight s t (D.distance (originalPositiveTube sign k (z,w))))) := exactRaw actualBlockPortRelativeCollapseTarget_holds

end Poincare4D.ActualBlockPortRelativeCollapse
