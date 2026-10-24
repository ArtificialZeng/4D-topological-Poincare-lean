import TwoLiftWindowTarget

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

/-- Every point of the original opposite-phase torus circle has exactly ONE
preimage outside the actual signed deep caps of the SAME native sphere.
Other incidences remain possible in those caps; no embedded sphere is claimed. -/
def twoLiftUniqueOppositeTorusTarget : Prop :=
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
        (∀ u : Circle, ∃! p : CellBoundary 3,
          p∉lowerCore ε ∪ upperCore ε ∧
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            (ieMarkedChart T v hT j).toPartialEquiv ((u:ℂ),-(β:ℂ)))

theorem twoLiftUniqueExactRaw (h : twoLiftUniqueOppositeTorusTarget) : twoLiftUniqueOppositeTorusTarget := h
end Poincare4D.ActualPhaseLiftCompression
