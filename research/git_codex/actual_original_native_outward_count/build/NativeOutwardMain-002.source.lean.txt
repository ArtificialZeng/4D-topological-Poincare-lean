import NativeOutwardIndex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualOriginalNativeOutwardCount
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
open CanonicalSphereArcNormal ActualSphereCoorientationIndex
open ActualEndpointIntersectionCoefficients ActualWhitneyMeetingEndpointSignComparison
open ActualSphereHomologyOutwardComparison TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actual_native_outward_frame : nativeOutwardFrameTarget := nativeOutwardFrameTarget_holds

theorem actual_native_outward_frame_literal :
  ∀ (γ : ℝ → CellBoundary 3) (t : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t) →
    LinearMap.det (nativeChartColumns γ t).toLinearMap ≠ 0 ∧
    (SignType.sign (LinearMap.det (nativeChartColumns γ t).toLinearMap) : ℤ)=
      outwardChartSign (sourceSphere (γ t)) (sourceSphere (γ t)) (mem_chart_source V2 _) := nativeOutwardFrameTarget_holds

theorem actual_native_outward_index : nativeOutwardIndexTarget := nativeOutwardIndexTarget_holds

theorem actual_native_outward_index_literal :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (γ : ℝ → CellBoundary 3) (t : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t) → normalSlice O T a (γ t)∈Q →
    outwardNormalIndex Q S (sliceMap O T a) b (sourceSphere (γ t))=
      actualCoorientedArcIndex O T Q S a γ t := nativeOutwardIndexTarget_holds

end Poincare4D.ActualOriginalNativeOutwardCount
