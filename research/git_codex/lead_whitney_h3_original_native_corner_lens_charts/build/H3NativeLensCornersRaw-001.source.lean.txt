import H3MiddleTubeReadouts
import NativeWhitneyOriginalPairCollarJetsEdge

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open Poincare4D.H3.OriginalCorner (IFour Four)

namespace Poincare4D.H3.OriginalNativeLens

abbrev realPlaneCoordinates : ℂ ≃L[ℝ] E2 :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

def swappedCoordinates : Four ≃L[ℝ] E2 × E2 :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans
    (realPlaneCoordinates.prodCongr realPlaneCoordinates)

def polydisk (r : ℝ) : Set Four := ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r

/-- The actual chart restriction, with the two old sheet coordinates swapped.
The native supplier uses ascending in its first slot and descending in its second. -/
structure NativeCorner {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (old : PartialDiffeomorph IFour JFour Four X ∞) (oldRadius : ℝ)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool) where
  data : OriginalPairCornerData S g R Γ Δ rev
  radius_le : data.radius ≤ oldRadius
  source_eq : data.chart.source = old '' polydisk data.radius
  target_eq : data.chart.target = swappedCoordinates '' polydisk data.radius
  forward_eq : ∀ x, data.chart x = swappedCoordinates (old.symm x)
  inverse_eq : ∀ z, data.chart.symm z = old (swappedCoordinates.symm z)
  map_eq : EqOn (originalPairCornerMap S g Γ Δ rev data.chart)
    (fun p => old ((p.1 : ℂ), (p.2 : ℂ)))
    (ball (0 : ℝ) data.radius ×ˢ ball (0 : ℝ) data.radius)

end Poincare4D.H3.OriginalNativeLens
