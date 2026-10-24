import ControlledImageTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Ambient-neighborhood form of the SAME original compression construction.
The neighborhood is arbitrary, provided it contains the ORIGINAL marked torus.
Every point outside it is paired in the two original caps, with actual positive
native frames and opposite coefficients. No geometric duality is assumed. -/
def ambientWholeImageTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
    ∀ (U : Set (ieSet T v)), IsOpen U →
      (∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 →
        (ieMarkedChart T v hT j).toPartialEquiv z∈U) →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p, p∈lowerCore ε ∪ upperCore ε ∨
          roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p∈U) ∧
        (∀ p, p∈lowerCore ε → SignedPair
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        (∀ p, roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p∉U →
          ∃ q, q∈lowerCore ε ∧ (p=q ∨ p=capReflect q) ∧ capReflect q≠q ∧
            SignedPair (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) q)

theorem ambientExactRaw (h : ambientWholeImageTarget) : ambientWholeImageTarget := h
end Poincare4D.ActualCompressionWholeImage
