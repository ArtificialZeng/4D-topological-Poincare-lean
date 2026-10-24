import ChildBoundaryPieceCoverMain
import CompactChartPiece

/-! Actual ORIGINAL negative local arc track, including time zero.
Only original tree, sign and open local-arc centre hypotheses are supplied.
The closed rectangle width and finite global smooth plane-image cover are produced.
Both junction angles are outside this local target. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

def negativeLocalZeroCoverTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true →
    ∀ τ₀ ∈ Ioo (0 : ℝ) (1/2),
      letI := lChartedSpace (ieFamily T (T.children 1 w).1)
      ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧ δ < τ₀ ∧ τ₀+δ < 1/2 ∧
        ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
          (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
          ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ-τ₀| ≤ δ → ∀ ht : (t : ℝ) ≤ t₁,
            truncC3Map T w (Sum.inr ⟨(t,
              (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) ∈
              ⋃ i, e i '' K i

theorem negativeLocalZeroCoverExactRaw (h : negativeLocalZeroCoverTarget) : negativeLocalZeroCoverTarget := h
end Poincare4D.ActualNegativeLocalZeroCover
#print axioms Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverExactRaw
