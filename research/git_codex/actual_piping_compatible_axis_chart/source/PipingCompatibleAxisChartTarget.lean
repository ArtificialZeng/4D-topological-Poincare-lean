import PipingEndpointSignNormalizationTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualPipingCompatibleAxisChart
open ManifoldArcRealization (ArcModel ArcParameters)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingTransitionBlocks (PipingNormal)
open ActualPipingEndpointSignNormalization (pipingNormalMatrix)

/-- A single chart on the compact axis that realizes both actual endpoint transition germs. -/
def pipingCompatibleAxisChartTarget : Prop :=
  ∀ (U₀ U₁ : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (δ₀ δ₁ : ℝ) (a₀ a₁ : ℝ → PipingNormal →L[ℝ] ℝ)
    (B₀ B₁ : ℝ → PipingNormal →L[ℝ] PipingNormal),
    0 < δ₀ → 0 < δ₁ →
    ball 0 δ₀ ×ˢ ball (0 : PipingNormal) δ₀ ⊆ U₀.source →
    ball 1 δ₁ ×ˢ ball (0 : PipingNormal) δ₁ ⊆ U₁.source →
    (∀ t ∈ ball 0 δ₀, U₀ (t,0) = (t,0)) →
    (∀ t ∈ ball 1 δ₁, U₁ (t,0) = (t,0)) →
    ContDiffOn ℝ ∞ (fun t => (a₀ t,B₀ t)) (ball 0 δ₀) →
    ContDiffOn ℝ ∞ (fun t => (a₁ t,B₁ t)) (ball 1 δ₁) →
    (∀ t ∈ ball 0 δ₀,
      (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B₀ t) ∧
      ∀ (s : ℝ) (w : PipingNormal),
        mfderiv ArcModel ArcModel U₀ (t,0) (s,w) = (s+a₀ t w,B₀ t w)) →
    (∀ t ∈ ball 1 δ₁,
      (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B₁ t) ∧
      ∀ (s : ℝ) (w : PipingNormal),
        mfderiv ArcModel ArcModel U₁ (t,0) (s,w) = (s+a₁ t w,B₁ t w)) →
    0 < (pipingNormalMatrix (B₀ 0)).det * (pipingNormalMatrix (B₁ 1)).det →
    ∀ W : Set ArcParameters, IsOpen W →
    (∀ t ∈ Icc (0 : ℝ) 1, (t,(0 : PipingNormal)) ∈ W) →
    ∃ (G : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞) (r ε : ℝ),
      let E₀ := ball 0 ε ×ˢ ball (0 : PipingNormal) ε
      let E₁ := ball 1 ε ×ˢ ball (0 : PipingNormal) ε
      0 < r ∧ 0 < ε ∧ ε ≤ r ∧ ε < δ₀ ∧ ε < δ₁ ∧ G.target ⊆ W ∧
      (∀ t : ℝ, G (t,0) = (t,0)) ∧
      (∀ q : ClosedArcTubeDomain r, (q.1.val,q.2.val) ∈ G.source) ∧
      IsClosedEmbedding (fun q : ClosedArcTubeDomain r => G (q.1.val,q.2.val)) ∧
      E₀ ⊆ G.source ∩ U₀.source ∧ E₁ ⊆ G.source ∩ U₁.source ∧
      EqOn G U₀ E₀ ∧ EqOn G U₁ E₁ ∧
      EqOn G.symm U₀.symm (U₀ '' E₀) ∧ EqOn G.symm U₁.symm (U₁ '' E₁)

end Poincare4D.ActualPipingCompatibleAxisChart

#print axioms Poincare4D.ActualPipingCompatibleAxisChart.pipingCompatibleAxisChartTarget
