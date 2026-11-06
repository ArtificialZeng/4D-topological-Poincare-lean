import NativeWhitneyCornerAxisAnchorTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCornerAxisAnchor
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualOriginalPairCornerThickening (originalNativeThickenedCornerAtProperty)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)

theorem nativeWhitneyCornerAxisAnchor_literal : nativeWhitneyCornerAxisAnchorTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    originalNativeThickenedCornerAtProperty S g R E i
      (Γ ∘ seamTime rev) (Δ ∘ seamTime rev) →
    ∃ G : OriginalPairCornerData S g R Γ Δ rev,
      OriginalCornerAxisAnchor S g R E i G.chart) := Iff.rfl

end Poincare4D.ActualNativeWhitneyCornerAxisAnchor
#print axioms Poincare4D.ActualNativeWhitneyCornerAxisAnchor.nativeWhitneyCornerAxisAnchor_literal
