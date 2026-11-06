import RetainedCornerPairTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualRetainedWhitneyCorners
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualImmersionSelfPairs (tangentTransport)
open ActualOriginalMatchedWhitneyCircle (matchedCircleForPairProperty)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualOriginalCleanBoundaryArcs (cleanArcPairProperty)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers)
open WhiskeredWhitney

theorem retainedCornerFromMixed_exact : retainedCornerFromMixedTarget ↔
(
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    NativeMixedSurjectiveOn g S ({((E i).val.2.val, (E i).val.1)} : Set MixedSpace) →
    NativeMixedSurjectiveOn g S ({((E j).val.2.val, (E j).val.1)} : Set MixedSpace) →
    matchedCircleForPairProperty S g R E i j →
    matchedCircleWithCornersForPairProperty S g R E i j) := Iff.rfl

theorem retainedCornerForget_exact : retainedCornerForgetTarget ↔
(
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    matchedCircleWithCornersForPairProperty S g R E i j →
    matchedCircleForPairProperty S g R E i j) := Iff.rfl

end Poincare4D.ActualRetainedWhitneyCorners
#print axioms Poincare4D.ActualRetainedWhitneyCorners.retainedCornerFromMixed_exact
#print axioms Poincare4D.ActualRetainedWhitneyCorners.retainedCornerForget_exact
