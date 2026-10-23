import AttachingCoreNDRMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockCorner RelativeMappingCylinderCollapse
variable {n : ℕ}

theorem raw_actualAttachingCoreNDRTarget :
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    ∃ D : NDRData (PositiveBoundary sign) (originalCore sign k),
      (∀ (t : I) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        D.motion (t,originalPositiveTube sign k (z,w)) =
          originalPositiveTube sign k (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) t w)) ∧
      (∀ (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        (D.distance (originalPositiveTube sign k (z,w)) : ℝ) =
          min (‖(w : Plane)‖ / ExplicitFiniteGeneratorTubes.radius sign k) 1) ∧
      ∃ K : Set (PositiveBoundary sign), IsCompact K ∧
        Disjoint K {b | b.val ∈ range (FiniteChildOuterCollar.collar sign)} ∧
        (∀ (t : I) b, b ∉ K → D.motion (t,b) = b) := by
  exact actualAttachingCoreNDRTarget_holds

#print axioms raw_actualAttachingCoreNDRTarget
end Poincare4D.ActualAttachingCoreNDR
