import TwoLiftWhitneyLoopTarget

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

/-- Same original opposing-map target strengthened by paired-point loop nullity
on the VERY SAME sphere. No separate existential sphere is substituted.
Original single torus incidence and original native transversality remain explicit. -/
def twoLiftOpposingWhitneyTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∀ (HY Y : Type) [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
        (JY : ModelWithCorners ℝ E2 HY) [CompactSpace Y]
        (f : Y→ieSet T v) (y0 : Y), Continuous f → MDifferentiableAt JY JFour f y0 →
        OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f y0 →
        NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) JY
          (originalTorusPatch (ieMarkedChart T v hT j) u β) f 0 y0 →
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
         (∃ hS : Continuous S,CapPairPathsNull ⟨S,hS⟩ ε) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=f y0 ∧
           NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) JY S f p y0 ∧
           ∀ (q : CellBoundary 3) (y : Y),
             (S q=f y ∧ q∉lowerCore ε ∪ upperCore ε ↔ q=p ∧ y=y0))

theorem twoLiftOpposingWhitneyExactRaw (h : twoLiftOpposingWhitneyTarget) :
    twoLiftOpposingWhitneyTarget := h
end Poincare4D.ActualPhaseLiftCompression
