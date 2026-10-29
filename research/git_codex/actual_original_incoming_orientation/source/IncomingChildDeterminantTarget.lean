import OriginalIncomingOrientationTarget
import SeamCoords

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Metric

/-- Actual real 4D child-coordinate sign on its literal seam source, from
primitive source bounds. No successful determinant/orientation premise. -/
def childCoordinateSeamOrientationTarget : Prop :=
  ∀ (nC : ℕ) (m : ℤ) (δ ε : ℝ),
    0 < δ → ε ≤ FiniteKinkPorts.outerRadius nC →
    ∀ q : ℂ × ℂ,q ∈ ThreeStageSmoothAtlas.seamSrc δ ε →
      0 < LinearMap.det (fderiv ℝ (ThreeStageSmoothAtlas.childCoord nC m δ) q).toLinearMap

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.childCoordinateSeamOrientationTarget
