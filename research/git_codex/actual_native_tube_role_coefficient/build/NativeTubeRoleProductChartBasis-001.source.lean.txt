import NativeTubeRoleProductBasis
import NativeTubeRoleCanonicalCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison TransverseSphereIntersections

/-- The genuine own-point product chart sends the actual two inverse-chart
factor bases to their SAME ordered native product basis. This preserves both
factor maps and the literal normal-first/source-second product order. -/
theorem actual_product_own_chart_basis (s : ℝ) (b : NormalBall s) (u : CellBoundary 3)
    (BN BC : Basis (Fin (Module.finrank ℝ NativeTwo)) ℝ NativeTwo) :
    (DifferentialGeometry.productTangentBasis 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo)
      (BN.map (chartTangentEquiv 𝓘(ℝ,NativeTwo) b).symm.toLinearEquiv)
      (BC.map (chartTangentEquiv 𝓘(ℝ,NativeTwo) u).symm.toLinearEquiv)).map
        (chartTangentEquiv NormalProductModel (b,u)).toLinearEquiv =
      ((BN.prod BC).reindex finSumFinEquiv) := by
  ext i
  all_goals
    rw [chartTangentEquiv_eq_model NormalProductModel (b,u),
      chartTangentEquiv_eq_model 𝓘(ℝ,NativeTwo) b,chartTangentEquiv_eq_model 𝓘(ℝ,NativeTwo) u]
    rfl

#print axioms actual_product_own_chart_basis
end Poincare4D.ActualNativeTubeRoleCoefficient
