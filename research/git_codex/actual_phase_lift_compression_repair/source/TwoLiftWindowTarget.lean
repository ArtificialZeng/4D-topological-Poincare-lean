import TwoLiftImageTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- All hits on the original opposite-phase chart fiber occur in the true
central cylinder or in the signed deep caps. The corrected shoulders and cap
transition annuli cannot create another opposite-phase hit. -/
def twoLiftOppositeFiberTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p,p∈lowerCore ε → SignedPair
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        (∀ (p : CellBoundary 3) (z : ℂ × ℂ),
          z∈(ieMarkedChart T v hT j).source → z.2=-(β:ℂ) →
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            (ieMarkedChart T v hT j).toPartialEquiv z →
          p∈lowerCore ε ∪ upperCore ε ∨ |CompressionSphere.sh p|<a)

theorem twoLiftWindowExactRaw (h : twoLiftOppositeFiberTarget) : twoLiftOppositeFiberTarget := h
end Poincare4D.ActualPhaseLiftCompression
