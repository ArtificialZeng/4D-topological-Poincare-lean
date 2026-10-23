import NativeChartColumnsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeColumnChartTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open CleanArcRealization WhitneyBoundaryRealization

theorem actual_native_chart_boundary_columns :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Phi : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (f g : ℂ → X) (t : ℝ),
    f (t:ℂ) ∈ Phi.target →
    ContMDiffAt IPlane JFour ∞ f (t:ℂ) →
    ContMDiffAt IPlane JFour ∞ g (t:ℂ) →
    f (t:ℂ) = g (t:ℂ) →
    LinearIndependent ℝ
      (![mfderiv IPlane JFour f (t:ℂ) (1:ℂ),
         mfderiv IPlane JFour f (t:ℂ) Complex.I,
         mfderiv IPlane JFour g (t:ℂ) Complex.I] :
          Fin 3 → TangentSpace JFour (f (t:ℂ))) →
    LinearIndependent ℝ (boundaryColumns (Phi.symm ∘ f) (Phi.symm ∘ g) t) :=
  nativeColumnChartTransportTarget_holds

end Poincare4D.ActualNativeColumnChartTransport
#print axioms Poincare4D.ActualNativeColumnChartTransport.actual_native_chart_boundary_columns
