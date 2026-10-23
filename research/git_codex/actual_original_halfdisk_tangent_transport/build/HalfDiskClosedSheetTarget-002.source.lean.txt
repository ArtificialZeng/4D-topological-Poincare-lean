import HalfDiskTangentCore
import ClosedStationaryLineConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHalfDiskTangentTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
open ActualOriginalCollarSheetIsolation ActualTransverseSphereCornerChart
open ActualHalfDiskSmoothDomainExtension
open ManifoldRelativeImmersion ActualCollarImmersionBridge
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The same original lower disk/sheet tangent intersection on the CLOSED
interval. The endpoint conclusions are not hypotheses. -/
def actualHalfDiskClosedSheetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W → ∀ t ∈ Icc (-1:ℝ) 1,
      (mfderiv IPlane (𝓡∂ 4) (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ)).range ⊓
        originalSheetTangent O T a (gammaL ((t+1)/2)) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension ((t+1)/2) 1)

end Poincare4D.ActualOriginalHalfDiskTangentTransport
