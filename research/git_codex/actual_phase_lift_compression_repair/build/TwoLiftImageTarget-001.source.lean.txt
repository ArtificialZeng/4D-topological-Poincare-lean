import TwoLiftTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionCapSign
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

open ActualCompressionWholeImage

/-- Same whole-image/sign consumer, with explicit coordinates in BOTH the
requested thin annulus and the original chart source annulus. -/
def twoLiftControlledWholeImageTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ ρ : ℝ), 0<δ → δ<Real.pi → 0<ρ →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p, p∈lowerCore ε ∪ upperCore ε ∨
          ∃ z : ℂ × ℂ, z∈NativeImmersedCap.annulus ρ ∧
            z∈NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) ∧
            twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              (ieMarkedChart T v hT j).toPartialEquiv z) ∧
        (∀ p, p∈lowerCore ε → SignedPair
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        (∀ p, twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p ∉
            ((ieMarkedChart T v hT j).toPartialEquiv '' NativeImmersedCap.annulus ρ) →
          ∃ q, q∈lowerCore ε ∧ (p=q ∨ p=capReflect q) ∧ capReflect q≠q ∧
            SignedPair (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) q)


theorem twoLiftControlledExactRaw (h : twoLiftControlledWholeImageTarget) : twoLiftControlledWholeImageTarget := h

/-- Ambient-neighborhood form of the SAME original compression construction.
The neighborhood is arbitrary, provided it contains the ORIGINAL marked torus.
Every point outside it is paired in the two original caps, with actual positive
native frames and opposite coefficients. No geometric duality is assumed. -/
def twoLiftAmbientImageTarget : Prop :=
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
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p, p∈lowerCore ε ∪ upperCore ε ∨
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p∈U) ∧
        (∀ p, p∈lowerCore ε → SignedPair
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        (∀ p, twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p∉U →
          ∃ q, q∈lowerCore ε ∧ (p=q ∨ p=capReflect q) ∧ capReflect q≠q ∧
            SignedPair (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) q)

theorem twoLiftAmbientExactRaw (h : twoLiftAmbientImageTarget) : twoLiftAmbientImageTarget := h
end Poincare4D.ActualPhaseLiftCompression
