import SourceCore
import Mathlib.LinearAlgebra.Basis.Fin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualSourceOrientation
open ActualBoundaryTwistStrip ActualMatchedWhitneyCollar ActualNativeTwistFitting
open ActualGlobalBoundaryTwistInsertion

/-- Actual original function, actual fderiv, actual standard-product matrix,
and actual linear-endomorphism determinant. There is no assumed derivative. -/
def actualSourceOrientationTarget : Prop :=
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

#print axioms actualSourceOrientationTarget
#check @ActualMatchedWhitneyCollar.edge_scale_smooth
#check @ActualMatchedWhitneyCollar.edge_scale_pos
#check @ActualGlobalBoundaryTwistInsertion.sourceMap_smooth
#check @ActualGlobalBoundaryTwistInsertion.sourceMap_rank
#check @LinearMap.det_toMatrix
#check @LinearMap.toMatrix_apply
#check @Matrix.det_fin_two
#check @Module.Basis.finTwoProd
#check @Module.Basis.finTwoProd_zero
#check @Module.Basis.finTwoProd_one
#check @Module.Basis.coe_finTwoProd_repr
#check @HasFDerivAt.prodMk
#check @HasDerivAt.hasFDerivAt
#check @DifferentiableAt.hasDerivAt
end Poincare4D.ActualSourceOrientation
