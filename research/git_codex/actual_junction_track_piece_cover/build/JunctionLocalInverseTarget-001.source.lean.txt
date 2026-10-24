import JunctionTrackTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The actual native chart inverse of the literal original track value.
Only the eventual proved target-membership region is consumed. -/
def junctionReadout (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : I)
    (τ : ℝ) (ht : (t : ℝ) ≤ t₁) : ℂ × ℂ :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  (lChartDiffeo (ieFamily T (T.children 1 w).1) (junctionIndex T w j)).symm
    (truncC3Map T w (Sum.inr ⟨(t,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)),ht⟩))

/-- Exact local-half inverse leaf, with arbitrarily small chart-coordinate
control for the later finite angular cover. No successful chart/readout premise. -/
def junctionLocalInverseTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (j : Bool) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧ δ < 1/8 ∧
      ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ-jTau j| ≤ δ →
        0 ≤ jSide j*(τ-jTau j) → ∀ ht : (t : ℝ) ≤ t₁,
          let q := junctionReadout T w j t τ ht
          ∃ hq : q ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j),
            fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨q,hq⟩ =
              truncC3Map T w (Sum.inr ⟨(t,
                (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)),ht⟩) ∧
            q.1.im ≤ 0 ∧ (jPolarC (jNeg T w) j q).2 = (Real.pi/2 : ℂ) ∧
            dist q (endpointCoord j 0) < ε

theorem junctionLocalInverseExactRaw (h : junctionLocalInverseTarget) : junctionLocalInverseTarget := h
end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseExactRaw
