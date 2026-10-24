import CapSignTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompressionCapSign
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Strengthened exact target: closed deep cap region INCLUDING its entire
normal-radius edge. The remaining collar outside that region is not included. -/
def actualClosedCapSignTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∃ p:CellBoundary 3, CompressionSphere.sh p < -1/2 ∧
          ‖CompressionSphere.capCoord p‖ < 1-ε/2) ∧
        ∀ p:CellBoundary 3, CompressionSphere.sh p ≤ -1/2 →
          ‖CompressionSphere.capCoord p‖ ≤ 1-ε/2 →
          let S := roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
          let D := mfderiv 𝓘(ℝ,E2) JFour S
          ∃ u w u' w' : E2,
            positiveFrame p u w ∧ positiveFrame (capReflect p) u' w' ∧
            S (capReflect p)=S p ∧
            D (capReflect p) u'=D p u ∧ D (capReflect p) w'= -(D p w) ∧
            ∀ B : ActualIntersectionSign.SheetMatrix,
              ActualIntersectionSign.localSign (frameMatrix (D (capReflect p)) u' w') B =
                -ActualIntersectionSign.localSign (frameMatrix (D p) u w) B


theorem closedExactRaw (h:actualClosedCapSignTarget) : actualClosedCapSignTarget := h
end Poincare4D.ActualCompressionCapSign
