import NormalizedMarkedComparisonTarget
import MarkedChartSplittingCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualNormalTransition

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- The marked first vector really has coefficient 1 in the actual marked quotient basis. -/
theorem markedSigma_coordinate_one (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (M : MarkedBoundaryFrame cap c β) (u : Circle) :
    trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from M.split u)
      (M.horizontal u) (M.sigma.value u) = 1 := by
  have hcol : markedColumn cap c β M.boundary_eq u 0 = M.split u (0,1) := by
    simpa [markedColumn] using (M.split_actual u (0,1)).symm
  rw [M.sigma_value u,hcol]
  change ((M.split u).symm (M.split u (0,1))).2=1
  rw [(M.split u).symm_apply_apply]

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedSigma_coordinate_one
