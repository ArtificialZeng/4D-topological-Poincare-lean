import LowerWhitneyRepresentativeTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O) (a : NormalBall r)

/-- Continuity is in the REAL varying native tangent bundle, obtained
from the actual old sphere-slice tangent map, not coordinatewise E2 values. -/
theorem actual_lower_native_lift_continuous (γ : ℝ → CellBoundary 3)
    (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t))
    (hν : Continuous (fun t : ℝ =>
      (⟨γ t,ν t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3)))) :
    Continuous (fun t : ℝ =>
      (⟨normalSlice O T a (γ t),lowerNativeLift O T a γ ν t⟩ : TangentBundle (𝓡∂ 4) X)) := by
  exact ((normalSlice_smooth O T a).continuous_tangentMap (by simp)).comp hν

/-- Literal SAME original sphere derivative, retaining the original normal
point a and whole tube; not a selected trivialization of unrelated fibers. -/
theorem lower_native_lift_whole_tube (γ : ℝ → CellBoundary 3)
    (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t)) (t : ℝ) :
    lowerNativeLift O T a γ ν t = wholeTubeDerivativeAt O T (a,γ t) (0,ν t) := by
  rw [lowerNativeLift,normalSlice_derivative]
  rfl

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actual_lower_native_lift_continuous
