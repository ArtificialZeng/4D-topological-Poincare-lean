import TwoLiftOpposingTransverseTarget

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

/-- One compact opposing map supplies the full incidence ledger; its actual local
parametrization supplies the retained tangent. The compact source is NOT assigned
a global manifold structure. Both meet at an explicitly identical point. -/
def compactLocalTransverseTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
        (f : Y→ieSet T v) (y0 : Y) (g : E2→ieSet T v) (x0 : E2),
        Continuous f → MDifferentiableAt 𝓘(ℝ,E2) JFour g x0 → f y0=g x0 →
        OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f y0 →
        NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
          (originalTorusPatch (ieMarkedChart T v hT j) u β) g 0 x0 →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (let S:=twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
         (∀ q,q∈lowerCore ε → SignedPair S q) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=f y0 ∧
           NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S g p x0 ∧
           ∀ (q : CellBoundary 3) (y : Y),
             (S q=f y ∧ q∉lowerCore ε ∪ upperCore ε ↔ q=p ∧ y=y0))

theorem compactLocalTransverseExactRaw (h : compactLocalTransverseTarget) :
    compactLocalTransverseTarget := h
end Poincare4D.ActualPhaseLiftCompression
