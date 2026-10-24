import WholeChildImageCoverMain
import PositiveCylinderTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualFullC3ImageCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The literal WHOLE original truncated C3 image, child and entire cylinder.
No supplied image cover, regularity or parameterization premise. -/
def fullC3ImageCoverTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
      range (truncC3Map T w) ⊆ ⋃ i, e i '' K i

/-- Intermediate geometric input. Every original circle angle has a genuine
closed time-zero neighborhood cover. This is NOT an accepted theorem yet. -/
def zeroAngleCoverInput : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    ∀ τ₀ ∈ Icc (0 : ℝ) 1,
      letI := lChartedSpace (ieFamily T (T.children 1 w).1)
      ∃ δ : ℝ, 0 < δ ∧
        ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
          (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
          ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ-τ₀| ≤ δ → ∀ ht : (t : ℝ) ≤ t₁,
            truncC3Map T w (Sum.inr ⟨(t,
              (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) ∈
              ⋃ i, e i '' K i
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.fullC3ImageCoverTarget
#print axioms Poincare4D.ActualFullC3ImageCover.zeroAngleCoverInput
