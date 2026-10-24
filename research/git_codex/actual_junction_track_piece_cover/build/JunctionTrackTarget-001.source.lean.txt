import LocalCompactMain
import CompactChartPiece

/-! Original time-zero junction-neighborhood cover. The full frozen target remains
open until both sides, both junctions, and the complete compact rectangle are proved.
The endpoint result is a separate partial target and cannot close this target. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (jTau lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

def junctionIndex (T : LevelTree) (w : Vertex T 2) (j : Bool) : FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inr (⟨w,rfl⟩,j))

def endpointCoord (j : Bool) (t : ℝ) : ℂ × ℂ := (⟨jTau j,-t/8⟩,0)

/-- Full original junction neighborhood: actual circle lift, closed time interval,
compact plane parameters, no readout, containment, IFT or cover assumption. -/
def junctionTrackPieceCoverTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) (j : Bool),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧ δ < 1/8 ∧
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ-jTau j| ≤ δ → ∀ ht : (t : ℝ) ≤ t₁,
          truncC3Map T w (Sum.inr ⟨(t,
            (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) ∈
            ⋃ i, e i '' K i

/-- Partial stage one: only the exact endpoint ray, including t=0. -/
def junctionEndpointPieceCoverTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (j : Bool),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧ δ < 1/8 ∧
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ (t : I), (t : ℝ) ≤ δ → ∀ ht : (t : ℝ) ≤ t₁,
          truncC3Map T w (Sum.inr ⟨(t,
            (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((jTau j : ℝ) : loopCircle)), ht⟩) ∈
            ⋃ i, e i '' K i

theorem junctionTrackPieceCoverExactRaw (h : junctionTrackPieceCoverTarget) : junctionTrackPieceCoverTarget := h
end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCoverExactRaw
