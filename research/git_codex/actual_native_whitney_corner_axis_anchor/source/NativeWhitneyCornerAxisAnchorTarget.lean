import NativeWhitneyOriginalPairCollarGeometry
import OriginalPairCornerThickeningTarget
import NativeStartTarget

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

/-- The literal restricted corner chart keeps both native source coordinates.
Its inverse derivative at the original intersection is anchored to the two
original sheet derivatives in those coordinates. -/
def OriginalCornerAxisAnchor {X ι : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) : Prop :=
  let p := (E i).val.1
  let y : ℂ := (E i).val.2
  let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
  ∃ (c₀ : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (r : ℝ),
    S p ∈ c.source ∧ c (S p) = 0 ∧
    c.source ⊆ c₀.source ∧ c.target ⊆ c₀.target ∧
    (c : X → E2 × E2) = c₀ ∧ (c.symm : E2 × E2 → X) = c₀.symm ∧
    0 < r ∧ c.target = ball (0 : E2) r ×ˢ ball (0 : E2) r ∧
    (∀ u ∈ ball (0 : E2) r,
      y + sphereComplexCoordinates u ∈ closedBall (0 : ℂ) R ∧
      g (y + sphereComplexCoordinates u) ∈ c.source ∧
      c (g (y + sphereComplexCoordinates u)) = (u,0) ∧
      (u,0) ∈ c.target ∧ c.symm (u,0) = g (y + sphereComplexCoordinates u)) ∧
    (∀ v ∈ ball (0 : E2) r,
      κ p + v ∈ κ.target ∧ S (κ.symm (κ p + v)) ∈ c.source ∧
      c (S (κ.symm (κ p + v))) = (0,v) ∧
      (0,v) ∈ c.target ∧ c.symm (0,v) = S (κ.symm (κ p + v))) ∧
    c.symm 0 = S p ∧
    κ.symm (κ p) = p ∧ κ p ∈ κ.target ∧
    (∀ w : E2, mfderiv CornerModel JFour c.symm (0 : E2 × E2) (w,0) =
      mfderiv IPlane JFour g y (sphereComplexCoordinates w)) ∧
    (∀ w : E2, mfderiv CornerModel JFour c.symm (0 : E2 × E2) (0,w) =
      mfderiv SphereModel JFour S p
        (mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p) w))

def nativeWhitneyCornerAxisAnchorTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    originalNativeThickenedCornerAtProperty S g R E i
      (Γ ∘ seamTime rev) (Δ ∘ seamTime rev) →
    ∃ G : OriginalPairCornerData S g R Γ Δ rev,
      OriginalCornerAxisAnchor S g R E i G.chart
end Poincare4D.ActualNativeWhitneyCornerAxisAnchor
#print axioms Poincare4D.ActualNativeWhitneyCornerAxisAnchor.nativeWhitneyCornerAxisAnchorTarget
