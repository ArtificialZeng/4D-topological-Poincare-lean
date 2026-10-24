import FullC3CoverTarget
import C3OutsideTimeZeroReadout
import CompactChartPiece
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFullC3ImageCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- Actual OUTSIDE open arc, with time zero included. The two endpoints are
handled by the separate original junction neighborhood producers. -/
def outsideZeroCoverTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2), ∀ τ₀ ∈ Ioo (1/2 : ℝ) 1,
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ-τ₀| ≤ δ → ∀ ht : (t : ℝ) ≤ t₁,
          truncC3Map T w (Sum.inr ⟨(t,
            (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) ∈
            ⋃ i, e i '' K i
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.outsideZeroCoverTarget
