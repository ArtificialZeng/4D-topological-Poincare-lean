import HomotopyZeroExtensionTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualHomotopyZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualSmoothZeroExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {e : Lens ≃ₜ ClosedDisk}

/-- The genuine native germ boundary section. Its total-space continuity is
DERIVED from the supplied ACTUAL same-base homotopy endpoint, at circleFrontier.
Its value is literally mk(u), not a favorable coordinate replacement. -/
def nativeGermBoundarySection (he : BoundaryComparison e)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (H : ∀ t : unitInterval,∀ p : Frontier,DiskNormalQuotient d (frontierBase p))
    (hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal d complexLens)))
    (hHn : ∀ t p,H t p≠0)
    (h1 : ∀ p : Frontier,H 1 p=Submodule.Quotient.mk (u (frontierBase p))) :
    ActualBoundarySection d complexLens (sameSourceDiskHomeo e) where
  value w := Submodule.Quotient.mk (u (boundaryBase (sameSourceDiskHomeo e) w))
  continuous_value := by
    have hc := hH.comp
      ((continuous_const : Continuous (fun _ : Circle => (1 : unitInterval))).prodMk
        (circleFrontier_continuous e he))
    convert hc using 1
    funext w
    change (⟨frontierBase (circleFrontier e he w),
      Submodule.Quotient.mk (u (frontierBase (circleFrontier e he w)))⟩ : NormalTotal d complexLens)=
        ⟨frontierBase (circleFrontier e he w),H 1 (circleFrontier e he w)⟩
    rw [h1]
  nonzero w := by
    change (Submodule.Quotient.mk (u (frontierBase (circleFrontier e he w))) :
      DiskNormalQuotient d (frontierBase (circleFrontier e he w)))≠0
    rw [←h1]
    exact hHn 1 _

@[simp] theorem nativeGermBoundarySection_value (he : BoundaryComparison e)
    (u : ∀ z : ℂ,TangentSpace JFour (d z))
    (H : ∀ t : unitInterval,∀ p : Frontier,DiskNormalQuotient d (frontierBase p))
    (hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal d complexLens)))
    (hHn : ∀ t p,H t p≠0)
    (h1 : ∀ p : Frontier,H 1 p=Submodule.Quotient.mk (u (frontierBase p))) (w : Circle) :
    (nativeGermBoundarySection he u H hH hHn h1).value w=
      Submodule.Quotient.mk (u (boundaryBase (sameSourceDiskHomeo e) w)) := rfl

end Poincare4D.ActualHomotopyZeroExtension
