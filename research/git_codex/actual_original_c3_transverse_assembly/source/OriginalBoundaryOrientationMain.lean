import OriginalBoundaryOrientationCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology unitInterval
open ActualThirdCoreTrack GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

theorem originalBoundaryOrientationTarget_holds : originalBoundaryOrientationTarget := by
  constructor
  · intro m negative r
    exact ⟨originalBoundaryCurve_derivative m negative r,
      originalBoundaryCurve_det m negative r, originalBoundaryCurve_det_pos m negative r⟩
  · intro T w r
    exact ActualTruncatedThirdCoreIncidence.track_zero_seam T w _

/-- Exact literal frozen consumer. The direction is computed from the original
source, and the seam equality is in the original quotient. -/
theorem originalBoundaryOrientation_exact_consumer :
  (∀ (m : ℕ) (negative : Bool) (r : ℝ),
    HasDerivAt (originalBoundaryCurve m negative)
      ((originalBoundarySpeed negative : ℂ) * Complex.I * originalBoundaryCurve m negative r) r ∧
    sourcePlaneDet (originalBoundaryCurve m negative r)
      (deriv (originalBoundaryCurve m negative) r) =
      originalBoundarySpeed negative * (FiniteKinkPorts.outerRadius m)^2 ∧
    0 < sourcePlaneDet (originalBoundaryCurve m negative r)
      (deriv (originalBoundaryCurve m negative) r)) ∧
  (∀ (T : LevelTree) (w : Vertex T 2) (r : ℝ),
    let z := radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r
    thirdCoreTrack T w 0 z =
      blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w)
        ⟨z, sphere_subset_closedBall z.2⟩)) := originalBoundaryOrientationTarget_holds

end Poincare4D.ActualOriginalC3TransverseAssembly
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientationTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientation_exact_consumer
