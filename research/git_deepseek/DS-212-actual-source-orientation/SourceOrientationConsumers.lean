import SourceOrientationCore
import Mathlib.LinearAlgebra.Basis.Fin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualSourceOrientation
open ActualBoundaryTwistStrip ActualMatchedWhitneyCollar ActualNativeTwistFitting
open ActualGlobalBoundaryTwistInsertion

/-- Literal actual source-coordinate orientation consumer. -/
theorem actualSourceOrientationTarget_expanded :
  ∀ (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane),
    (∀ w : ActualBoundaryTwistStrip.Plane,
      fderiv ℝ (oldSource τ ε) q w =
        (ε*w.1,ε^2*q.2*deriv edgeScale (time τ ε q)*w.1+
          ε*edgeScale (time τ ε q)*w.2)) ∧
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (fderiv ℝ (oldSource τ ε) q : ActualBoundaryTwistStrip.Plane→ₗ[ℝ]ActualBoundaryTwistStrip.Plane)=
      (!![ε,0;ε^2*q.2*deriv edgeScale (time τ ε q),ε*edgeScale (time τ ε q)] :
        Matrix (Fin 2) (Fin 2) ℝ) ∧
    LinearMap.det
      (fderiv ℝ (oldSource τ ε) q : ActualBoundaryTwistStrip.Plane→ₗ[ℝ]ActualBoundaryTwistStrip.Plane)=
      ε^2*edgeScale (time τ ε q) ∧
    (0<ε → 0<LinearMap.det
      (fderiv ℝ (oldSource τ ε) q : ActualBoundaryTwistStrip.Plane→ₗ[ℝ]ActualBoundaryTwistStrip.Plane))
 := actualSourceOrientationTarget_holds

#print axioms actualSourceOrientationTarget_expanded
end Poincare4D.ActualSourceOrientation
