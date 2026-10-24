import TwoLiftNormalDiskTarget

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

/-- The literal normal disk in the original ambient manifold. -/
def originalRadialDisk {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (u β : Circle)
    (z : ℝ × ℝ) : X := c.toPartialEquiv (radialNormalDisk u β z.1 z.2)

/-- Genuine SAME-point tangent transversality, not inferred from unique incidence.
The equality transport identifies only two names of the same ambient point. -/
def NativeNormalTransverse {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (N : ℝ × ℝ → X) (p : CellBoundary 3) : Prop :=
  ∃ h : S p=N 0,
    ∃ L : (TangentSpace 𝓘(ℝ,E2) p × TangentSpace 𝓘(ℝ,ℝ × ℝ) (0:ℝ × ℝ)) ≃L[ℝ]
      TangentSpace JFour (S p),
      ∀ v w,L (v,w)=mfderiv 𝓘(ℝ,E2) JFour S p v +
        (h.symm ▸ mfderiv 𝓘(ℝ,ℝ × ℝ) JFour N 0 w)

/-- Original inputs supply ONE corrected sphere and its unique native transverse
non-cap incidence with every literal radial normal disk. -/
def twoLiftNormalTransverseTarget : Prop :=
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
          NativeNormalTransverse
            (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell)
            (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
          ∀ (q : CellBoundary 3) (s t : ℝ),
            |s|<TorusNeighborhood.collarWidth/2 → |t|<TorusNeighborhood.collarWidth/2 →
            q∉lowerCore ε ∪ upperCore ε →
            (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell q=
              (ieMarkedChart T v hT j).toPartialEquiv (radialNormalDisk u β s t) ↔
              q=p ∧ s=0 ∧ t=0))

theorem twoLiftNormalTransverseExactRaw (h : twoLiftNormalTransverseTarget) : twoLiftNormalTransverseTarget := h
end Poincare4D.ActualPhaseLiftCompression
