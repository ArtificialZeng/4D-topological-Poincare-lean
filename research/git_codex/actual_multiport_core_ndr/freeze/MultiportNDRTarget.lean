import AttachingCoreNDRMain
import AttachingCoreNDRConsumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse

def allOriginalCores {n : ℕ} (sign : Fin n → Bool) : Set (PositiveBoundary sign) :=
  {b | ∃ k, b ∈ originalCore sign k}

/-- All original ports, with their unchanged full closed-tube parameters. -/
def actualMultiportCoreNDRTarget : Prop :=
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
        (∀ (t : I) b, b ∉ K → D.motion (t,b) = b)

end Poincare4D.ActualMultiportCoreNDR
