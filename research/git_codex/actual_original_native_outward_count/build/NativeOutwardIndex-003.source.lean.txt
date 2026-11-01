import NativeOutwardFrame
import NativeOutwardDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalNativeOutwardCount
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
open CanonicalSphereArcNormal ActualSphereCoorientationIndex ActualEndpointIntersectionCoefficients
open ActualWhitneyMeetingEndpointSignComparison ActualSphereHomologyOutwardComparison
open TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The identity-model expression is justified by the actual own-chart derivative theorem. -/
theorem nativeChartColumns_eq_sourcePair (γ : ℝ → CellBoundary 3) (t : ℝ) :
    nativeChartColumns γ t=sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t) := by
  unfold nativeChartColumns
  rw [chartTangentEquiv_eq_model]
  ext z
  rfl

/-- Genuine same-parameter geometric dictionary, including singular normal
readings: source regularity fixes the orientation, no favorable sign is assumed. -/
theorem nativeOutwardIndexTarget_holds : nativeOutwardIndexTarget := by
  intro X _ _ _ r s O T Q S a b γ t hγ hr hmem
  have hsign := (nativeOutwardFrameTarget_holds γ t hγ hr).2
  rw [nativeChartColumns_eq_sourcePair] at hsign
  unfold outwardNormalIndex
  dsimp only
  rw [metric_native_normal_derivative O T Q S a b (γ t) hmem]
  change outwardChartSign (sourceSphere (γ t)) (sourceSphere (γ t)) (mem_chart_source V2 _) *
      ActualEndpointIntersectionCoefficients.integerSign (LinearMap.det (actualNormalReading O T Q S a (γ t)).toLinearMap)=
    ActualEndpointIntersectionCoefficients.integerSign (arcReadingDet (actualNormalReading O T Q S a (γ t)) γ t)
  rw [←hsign,native_reading_determinant,ActualEndpointIntersectionCoefficients.integerSign_mul]
  exact mul_comm _ _

end Poincare4D.ActualOriginalNativeOutwardCount
