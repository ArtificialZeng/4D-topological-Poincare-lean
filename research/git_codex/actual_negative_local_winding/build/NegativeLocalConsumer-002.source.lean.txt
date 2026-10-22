import NegativeLocalCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
/-- Expanded exact generic target, with no local degree or desired homotopy premise. -/
theorem negative_local_raw_consumer :
  ∀ (f : ℂ → ℂ) (p : ℂ) (R : ℝ) (A : ℂ ≃L[ℝ] ℂ),
    0 < R → ContinuousOn f (Metric.ball p R) → f p = 0 →
    HasFDerivAt f (A : ℂ →L[ℝ] ℂ) p →
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0 →
    ∃ ε : ℝ, 0 < ε ∧ ε < R ∧
      ∀ r : ℝ, 0 < r → r < ε →
        ∃ c : C(Circle, Punctured),
          (∀ z : Circle, (c z).val = f (p + (r : ℂ) * (z : ℂ))) ∧
          c.Homotopic (linearLoop A (standardTwist 1)) ∧
          integerWinding c = -1 := negativeLocalCircleTarget_holds
end Poincare4D.ActualNegativeLocalWinding
