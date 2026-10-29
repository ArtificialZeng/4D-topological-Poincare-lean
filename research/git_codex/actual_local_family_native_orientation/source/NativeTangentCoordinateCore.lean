import LocalFamilyNativeOrientationTarget
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLocalFamilyNativeOrientation
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open InteriorHalfSpace (E4)

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]

/-- The SAME native tangent trivialization, expressed through the actual
preferred-chart derivative, without choosing a different atlas or frame. -/
theorem tangent_chart_linear_eq (p x : M)
    (hx : x∈(trivializationAt E4 (TangentSpace (𝓡∂ 4)) p).baseSet) :
    (DifferentialGeometry.tangentChartEquiv (𝓡∂ 4) M p x hx).toLinearMap =
      ((tangentBundleCore (𝓡∂ 4) M).coordChange
        (achart (EuclideanHalfSpace 4) x) (achart (EuclideanHalfSpace 4) p) x).toLinearMap := by
  have hxChart : x∈(chartAt (EuclideanHalfSpace 4) p).source := by
    exact Eq.mp (congrArg (fun U : Set M => x∈U)
      (TangentBundle.trivializationAt_baseSet (I := 𝓡∂ 4) p)) hx
  have hcore := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (I := 𝓡∂ 4) hxChart
  apply LinearMap.ext
  intro v
  have hval := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E4 (TangentSpace (𝓡∂ 4)) p) hx v
  exact hval.symm.trans (congrArg (fun L : E4 →L[ℝ] E4 => L v) hcore)

theorem tangent_chart_det_eq_fderivWithin (p x : M)
    (hx : x∈(trivializationAt E4 (TangentSpace (𝓡∂ 4)) p).baseSet) :
    LinearMap.det (DifferentialGeometry.tangentChartEquiv (𝓡∂ 4) M p x hx).toLinearMap =
      LinearMap.det (fderivWithin ℝ
        ((extChartAt (𝓡∂ 4) p) ∘ (extChartAt (𝓡∂ 4) x).symm)
        (range (𝓡∂ 4)) ((extChartAt (𝓡∂ 4) x) x)).toLinearMap := by
  rw [tangent_chart_linear_eq]
  rfl

end Poincare4D.ActualLocalFamilyNativeOrientation
#print axioms Poincare4D.ActualLocalFamilyNativeOrientation.tangent_chart_det_eq_fderivWithin
