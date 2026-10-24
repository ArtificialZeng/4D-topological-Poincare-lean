import TwoLiftUniqueTarget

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

/-- Literal radial normal disk coordinates in the ORIGINAL marked chart. -/
def radialNormalDisk (u β : Circle) (s t : ℝ) : ℂ × ℂ :=
  (((1+s:ℝ):ℂ)*(u:ℂ),-(((1+t:ℝ):ℂ)*(β:ℂ)))

/-- The original radial normal disk has exactly one non-cap incidence with the
SAME corrected native sphere, including both normal disk parameters. This is
an explicit chart disk, not a claim that an arbitrary opposing surface has
already been straightened into it. -/
def twoLiftNormalDiskTarget : Prop :=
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
        (∀ u : Circle, ∃ p : CellBoundary 3,
          p∉lowerCore ε ∪ upperCore ε ∧
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            (ieMarkedChart T v hT j).toPartialEquiv ((u:ℂ),-(β:ℂ)) ∧
          ∀ (q : CellBoundary 3) (s t : ℝ),
            |s|<TorusNeighborhood.collarWidth/2 → |t|<TorusNeighborhood.collarWidth/2 →
            q∉lowerCore ε ∪ upperCore ε →
            (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell q=
              (ieMarkedChart T v hT j).toPartialEquiv (radialNormalDisk u β s t) ↔
              q=p ∧ s=0 ∧ t=0))

theorem twoLiftNormalDiskExactRaw (h : twoLiftNormalDiskTarget) : twoLiftNormalDiskTarget := h
end Poincare4D.ActualPhaseLiftCompression
