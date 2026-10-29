import LocalArcCrossingTarget
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCrossParentPositiveDeterminant
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius)

/-- Exact scalar-parent target on the actual inward strip, with the literal
regularized collar map. No inverse/coherence/frame success hypothesis. -/
def crossParentCoordinateOrientationTarget : Prop :=
  ∀ (negative : Bool) (q : ℂ × ℂ), q.1.im < 0 → -q.1.im < normalRadius →
    0 < LinearMap.det (fderiv ℝ (crossParent negative) q).toLinearMap

end Poincare4D.ActualCrossParentPositiveDeterminant
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget
