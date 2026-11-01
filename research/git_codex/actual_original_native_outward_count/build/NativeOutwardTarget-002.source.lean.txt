import OriginalBandOutwardCountMain
import ActualSphereCoorientation
import NativeMeetingFrameCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualOriginalNativeOutwardCount
abbrev V2 := EuclideanSpace ℝ (Fin 2)
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
open CanonicalSphereArcNormal ActualSphereCoorientationIndex
open ActualEndpointIntersectionCoefficients ActualWhitneyMeetingEndpointSignComparison
open ActualSphereHomologyOutwardComparison TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Literal native ordered velocity/cross-normal pair in its SAME actual chart. -/
def nativeChartColumns (γ : ℝ → CellBoundary 3) (t : ℝ) : V2 →L[ℝ] V2 :=
  (chartTangentEquiv 𝓘(ℝ,V2) (γ t)).toContinuousLinearMap.comp
    (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t))

/-- Actual regular native pair, with no successful outward orientation input. -/
def nativeOutwardFrameTarget : Prop :=
  ∀ (γ : ℝ → CellBoundary 3) (t : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t) →
    LinearMap.det (nativeChartColumns γ t).toLinearMap ≠ 0 ∧
    (SignType.sign (LinearMap.det (nativeChartColumns γ t).toLinearMap) : ℤ)=
      outwardChartSign (sourceSphere (γ t)) (sourceSphere (γ t)) (mem_chart_source V2 _)

/-- SAME tube map and actual marked source curve: true homological-outward
index equals the existing independently defined native cooriented index.
Only actual source regularity and real second-tube membership are inputs. -/
def nativeOutwardIndexTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (γ : ℝ → CellBoundary 3) (t : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t) → normalSlice O T a (γ t)∈Q →
    outwardNormalIndex Q S (sliceMap O T a) b (sourceSphere (γ t))=
      actualCoorientedArcIndex O T Q S a γ t

end Poincare4D.ActualOriginalNativeOutwardCount
#print axioms Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardFrameTarget
#print axioms Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardIndexTarget
