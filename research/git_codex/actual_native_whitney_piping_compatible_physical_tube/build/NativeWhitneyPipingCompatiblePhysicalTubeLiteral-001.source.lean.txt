import NativeWhitneyPipingCompatiblePhysicalTubeTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingCompatiblePhysicalTube
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters pipingEndpointBox)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ActualNativeWhitneyPipingTransitionBlocks
  (PipingNormal pipingToArcCoordinates arcToPipingCoordinates)
open ActualPipingEndpointSignNormalization
  (pipingExtraSignChange pipingEndpointCapRead pipingEndpointDiskRead)

theorem nativeWhitneyPipingCompatiblePhysicalTubeTarget_literal : nativeWhitneyPipingCompatiblePhysicalTubeTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (γ : ℝ → ℂ) (R : ℝ) (Q : Set X)
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
    IsCompact Q → (0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, T (t,0) = β (γ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => T (s,0)) =ᶠ[𝓝 t] β ∘ γ) ∧
      (∀ q : ClosedArcTubeDomain r, (q.1.val,q.2.val) ∈ T.source) ∧
      IsClosedEmbedding (fun q : ClosedArcTubeDomain r => T (q.1.val,q.2.val)) ∧
      (∀ q : ClosedArcTubeDomain r, T (q.1.val,q.2.val) ∉ Q) ∧
      (∀ z ∈ T.source, JFour.IsInteriorPoint (T z))) →
    ∀ (ε₀ ε₁ : ℝ) (E₀ E₁ : PartialDiffeomorph PipingModel JFour PipingParameters X ∞),
    0 < ε₀ → 0 < ε₁ →
    E₀.source = pipingEndpointBox 0 ε₀ → E₁.source = pipingEndpointBox 1 ε₁ →
    (∀ t ∈ ball (0 : ℝ) ε₀, E₀ (0,(t,0)) = β (γ t)) →
    (∀ t ∈ ball (1 : ℝ) ε₁, E₁ (0,(t,0)) = β (γ t)) →
    let cap := g '' closedBall (0 : ℂ) R
    let disk := β '' complexLens
    ((∀ q ∈ E₀.source, E₀ q ∈ cap ↔ q.2.1 = 0 ∧ q.2.2 = 0) ∧
      (∀ x ∈ E₀.target, x ∈ cap ↔ (E₀.symm x).2.1 = 0 ∧ (E₀.symm x).2.2 = 0)) →
    ((∀ q ∈ E₁.source, E₁ q ∈ cap ↔ q.2.1 = 1 ∧ q.2.2 = 0) ∧
      (∀ x ∈ E₁.target, x ∈ cap ↔ (E₁.symm x).2.1 = 1 ∧ (E₁.symm x).2.2 = 0)) →
    ((∀ q ∈ E₀.source, E₀ q ∈ disk ↔ q.1 = 0) ∧
      (∀ x ∈ E₀.target, x ∈ disk ↔ (E₀.symm x).1 = 0)) →
    ∃ (flip : Bool) (E₁' : PartialDiffeomorph PipingModel JFour PipingParameters X ∞)
      (G : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
      (F : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (ρ η : ℝ),
      let W := T.source ∩ T ⁻¹' Qᶜ
      let low := ball (0 : ℝ) η ×ˢ ball (0 : PipingNormal) η
      let high := ball (1 : ℝ) η ×ˢ ball (0 : PipingNormal) η
      E₁'.source = E₁.source ∧ E₁'.target = E₁.target ∧
      (∀ q, E₁' q = E₁ (pipingExtraSignChange flip q)) ∧
      (∀ x, E₁'.symm x = pipingExtraSignChange flip (E₁.symm x)) ∧
      (∀ q : PipingParameters, q.2.1 = 1 → q.2.2 = 0 → E₁' q = E₁ q) ∧
      0 < η ∧ η ≤ ρ ∧ η < ε₀ ∧ η < ε₁ ∧
      F = G.trans T ∧ G.target ⊆ W ∧ F.source = G.source ∧ F.target ⊆ T.target ∩ Qᶜ ∧
      (0 < ρ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, F (t,0) = β (γ t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => F (s,0)) =ᶠ[𝓝 t] β ∘ γ) ∧
        (∀ q : ClosedArcTubeDomain ρ, (q.1.val,q.2.val) ∈ F.source) ∧
        IsClosedEmbedding (fun q : ClosedArcTubeDomain ρ => F (q.1.val,q.2.val)) ∧
        (∀ q : ClosedArcTubeDomain ρ, F (q.1.val,q.2.val) ∉ Q) ∧
        (∀ z ∈ F.source, JFour.IsInteriorPoint (F z))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, F.symm (β (γ t)) = (t,0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => F.symm (β (γ s))) =ᶠ[𝓝 t] fun s => (s,0)) ∧
      low ⊆ F.source ∧ high ⊆ F.source ∧
      MapsTo arcToPipingCoordinates low E₀.source ∧ MapsTo arcToPipingCoordinates high E₁'.source ∧
      EqOn F (E₀ ∘ arcToPipingCoordinates) low ∧ EqOn F (E₁' ∘ arcToPipingCoordinates) high ∧
      EqOn F.symm (pipingToArcCoordinates ∘ E₀.symm) (F '' low) ∧
      EqOn F.symm (pipingToArcCoordinates ∘ E₁'.symm) (F '' high) ∧
      (∀ z ∈ low, F z ∈ cap ↔ z.1 = 0 ∧ z.2 2 = 0) ∧
      (∀ z ∈ high, F z ∈ cap ↔ z.1 = 1 ∧ z.2 2 = 0) ∧
      (∀ z ∈ low, F z ∈ disk ↔ z.2 0 = 0 ∧ z.2 1 = 0) ∧
      (∀ x ∈ F '' low, x ∈ cap ↔ (F.symm x).1 = 0 ∧ (F.symm x).2 2 = 0) ∧
      (∀ x ∈ F '' high, x ∈ cap ↔ (F.symm x).1 = 1 ∧ (F.symm x).2 2 = 0) ∧
      ∀ x ∈ F '' low, x ∈ disk ↔ (F.symm x).2 0 = 0 ∧ (F.symm x).2 1 = 0) := Iff.rfl

end Poincare4D.ActualNativeWhitneyPipingCompatiblePhysicalTube
#print axioms Poincare4D.ActualNativeWhitneyPipingCompatiblePhysicalTube.nativeWhitneyPipingCompatiblePhysicalTubeTarget_literal
