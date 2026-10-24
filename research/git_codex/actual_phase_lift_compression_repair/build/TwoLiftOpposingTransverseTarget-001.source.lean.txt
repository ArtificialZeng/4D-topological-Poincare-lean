import TwoLiftOpposingLedgerTarget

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

/-- Literal angular parameterization of the ORIGINAL torus near (u,-beta). -/
def originalTorusPatch {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (z : ℝ × ℝ) : X :=
  c.toPartialEquiv ((u:ℂ)*phase z.1,-((β:ℂ)*phase z.2))

/-- True native tangent transversality with the ACTUAL opposing map, carrying
only equality-certified transport between two names of one ambient point. -/
def NativeSheetTransverse {E H A HY Y X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (I : ModelWithCorners ℝ E H) (JY : ModelWithCorners ℝ E2 HY)
    (S : A→X) (f : Y→X) (p : A) (y : Y) : Prop :=
  ∃ h : S p=f y,
    ∃ L : (TangentSpace I p × TangentSpace JY y) ≃L[ℝ] TangentSpace JFour (S p),
      ∀ v w,L (v,w)=mfderiv I JFour S p v + (h.symm ▸ mfderiv JY JFour f y w)

/-- Transport the ORIGINAL torus/f transverse meeting to the SAME compressed
sphere/f meeting. The input refers only to the original torus and actual f;
no successful compressed-sphere transversality, perturbation or framing is assumed. -/
def twoLiftOpposingTransverseTarget : Prop :=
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
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=f y0 ∧
           NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) JY S f p y0 ∧
           ∀ (q : CellBoundary 3) (y : Y),
             (S q=f y ∧ q∉lowerCore ε ∪ upperCore ε ↔ q=p ∧ y=y0))

theorem twoLiftOpposingTransverseExactRaw (h : twoLiftOpposingTransverseTarget) :
    twoLiftOpposingTransverseTarget := h
end Poincare4D.ActualPhaseLiftCompression
