import PipingEndpointSignNormalizationTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualPipingEndpointSignNormalization
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters pipingEndpointBox)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ActualNativeWhitneyPipingTransitionBlocks
  (PipingNormal pipingToArcCoordinates arcToPipingCoordinates)

def pipingExtraReflectionLiteral : Prop :=
  ∀ flip : Bool, ∃ J : PartialDiffeomorph PipingModel PipingModel PipingParameters PipingParameters ∞,
    J.source = univ ∧ J.target = univ ∧
    (∀ q, J q = pipingExtraSignChange flip q ∧ J.symm q = J q) ∧
    (∀ q : PipingParameters, J q = (q.1,(q.2.1,if flip then -q.2.2 else q.2.2))) ∧
    (∀ c r q, J q ∈ pipingEndpointBox c r ↔ q ∈ pipingEndpointBox c r) ∧
    (∀ t : ℝ, J (0,(t,0)) = (0,(t,0))) ∧
    (∀ (c : ℝ) (q : PipingParameters),
      ((J q).2.1 = c ∧ (J q).2.2 = 0) ↔ (q.2.1 = c ∧ q.2.2 = 0)) ∧
    (∀ q : PipingParameters, (J q).1 = 0 ↔ q.1 = 0) ∧
    (∀ z : ArcParameters, pipingToArcCoordinates (J (arcToPipingCoordinates z)) =
      (z.1,pipingNormalSignChange flip z.2)) ∧
    (pipingNormalMatrix (pipingNormalSignChange flip).toContinuousLinearMap).det =
      if flip then -1 else 1

def nativePipingEndpointSignNormalizationLiteral : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (γ : ℝ → ℂ) (R : ℝ) (Q : Set X)
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
    nativeWholeArcTubeRead (β ∘ γ) Q T r →
    ∀ (ε₀ ε₁ : ℝ) (E₀ E₁ : PartialDiffeomorph PipingModel JFour PipingParameters X ∞),
    0 < ε₀ → 0 < ε₁ →
    E₀.source = pipingEndpointBox 0 ε₀ → E₁.source = pipingEndpointBox 1 ε₁ →
    (∀ t ∈ ball (0 : ℝ) ε₀, E₀ (0,(t,0)) = β (γ t)) →
    (∀ t ∈ ball (1 : ℝ) ε₁, E₁ (0,(t,0)) = β (γ t)) →
    let cap := g '' closedBall (0 : ℂ) R
    let disk := β '' ActualWholeWhitneyBoundarySection.complexLens
    pipingEndpointCapRead E₀ 0 cap → pipingEndpointCapRead E₁ 1 cap →
    pipingEndpointDiskRead E₀ disk →
    ∃ (flip : Bool)
      (E₁' : PartialDiffeomorph PipingModel JFour PipingParameters X ∞)
      (U₀ U₁ U₁' : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
      (δ₀ δ₁ δ₁' : ℝ) (a₀ a₁ a₁' : ℝ → PipingNormal →L[ℝ] ℝ)
      (B₀ B₁ B₁' : ℝ → PipingNormal →L[ℝ] PipingNormal),
      E₁'.source = E₁.source ∧ E₁'.target = E₁.target ∧
      (∀ q, E₁' q = E₁ (pipingExtraSignChange flip q)) ∧
      (∀ x, E₁'.symm x = pipingExtraSignChange flip (E₁.symm x)) ∧
      (∀ q : PipingParameters, q.2.1 = 1 → q.2.2 = 0 → E₁' q = E₁ q) ∧
      (∀ t ∈ ball (1 : ℝ) ε₁, E₁' (0,(t,0)) = β (γ t)) ∧
      pipingEndpointCapRead E₁' 1 cap ∧ pipingEndpointDiskRead E₀ disk ∧
      ((∀ z, U₀ z = T.symm (E₀ (arcToPipingCoordinates z))) ∧
        (∀ z, U₀.symm z = pipingToArcCoordinates (E₀.symm (T z))) ∧
        U₀.source = {z | arcToPipingCoordinates z ∈ E₀.source ∧
          E₀ (arcToPipingCoordinates z) ∈ T.target} ∧
        0 < δ₀ ∧ δ₀ < ε₀ ∧
        ball 0 δ₀ ×ˢ ball (0 : PipingNormal) δ₀ ⊆ U₀.source ∧
        (∀ t ∈ ball 0 δ₀, U₀ (t,0) = (t,0)) ∧
        ContDiffOn ℝ ∞ (fun t => (a₀ t,B₀ t)) (ball 0 δ₀) ∧
        ContDiffOn ℝ ∞ (fun z : ArcParameters => (a₀ z.1 z.2,B₀ z.1 z.2))
          (ball 0 δ₀ ×ˢ (univ : Set PipingNormal)) ∧
        ∀ t ∈ ball 0 δ₀,
          (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B₀ t) ∧
          ∀ (s : ℝ) (w : PipingNormal),
            mfderiv ArcModel ArcModel U₀ (t,0) (s,w) = (s+a₀ t w,B₀ t w)) ∧
      ((∀ z, U₁ z = T.symm (E₁ (arcToPipingCoordinates z))) ∧
        (∀ z, U₁.symm z = pipingToArcCoordinates (E₁.symm (T z))) ∧
        U₁.source = {z | arcToPipingCoordinates z ∈ E₁.source ∧
          E₁ (arcToPipingCoordinates z) ∈ T.target} ∧
        0 < δ₁ ∧ δ₁ < ε₁ ∧
        ball 1 δ₁ ×ˢ ball (0 : PipingNormal) δ₁ ⊆ U₁.source ∧
        (∀ t ∈ ball 1 δ₁, U₁ (t,0) = (t,0)) ∧
        ContDiffOn ℝ ∞ (fun t => (a₁ t,B₁ t)) (ball 1 δ₁) ∧
        ContDiffOn ℝ ∞ (fun z : ArcParameters => (a₁ z.1 z.2,B₁ z.1 z.2))
          (ball 1 δ₁ ×ˢ (univ : Set PipingNormal)) ∧
        ∀ t ∈ ball 1 δ₁,
          (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B₁ t) ∧
          ∀ (s : ℝ) (w : PipingNormal),
            mfderiv ArcModel ArcModel U₁ (t,0) (s,w) = (s+a₁ t w,B₁ t w)) ∧
      ((∀ z, U₁' z = T.symm (E₁' (arcToPipingCoordinates z))) ∧
        (∀ z, U₁'.symm z = pipingToArcCoordinates (E₁'.symm (T z))) ∧
        U₁'.source = {z | arcToPipingCoordinates z ∈ E₁'.source ∧
          E₁' (arcToPipingCoordinates z) ∈ T.target} ∧
        0 < δ₁' ∧ δ₁' < ε₁ ∧
        ball 1 δ₁' ×ˢ ball (0 : PipingNormal) δ₁' ⊆ U₁'.source ∧
        (∀ t ∈ ball 1 δ₁', U₁' (t,0) = (t,0)) ∧
        ContDiffOn ℝ ∞ (fun t => (a₁' t,B₁' t)) (ball 1 δ₁') ∧
        ContDiffOn ℝ ∞ (fun z : ArcParameters => (a₁' z.1 z.2,B₁' z.1 z.2))
          (ball 1 δ₁' ×ˢ (univ : Set PipingNormal)) ∧
        ∀ t ∈ ball 1 δ₁',
          (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B₁' t) ∧
          ∀ (s : ℝ) (w : PipingNormal),
            mfderiv ArcModel ArcModel U₁' (t,0) (s,w) = (s+a₁' t w,B₁' t w)) ∧
      (flip = true ↔ (pipingNormalMatrix (B₀ 0)).det * (pipingNormalMatrix (B₁ 1)).det < 0) ∧
      (∀ t ∈ ball (1 : ℝ) δ₁ ∩ ball 1 δ₁',
        let Jₙ := (pipingNormalSignChange flip).toContinuousLinearMap
        a₁' t = (a₁ t).comp Jₙ ∧ B₁' t = (B₁ t).comp Jₙ ∧
        (pipingNormalMatrix (B₁' t)).det =
          if flip then -(pipingNormalMatrix (B₁ t)).det else (pipingNormalMatrix (B₁ t)).det) ∧
      0 < (pipingNormalMatrix (B₀ 0)).det * (pipingNormalMatrix (B₁' 1)).det

theorem pipingExtraReflection_literal_exact : pipingExtraReflectionLiteral = pipingExtraReflectionTarget := rfl

theorem nativePipingEndpointSignNormalization_literal_exact :
    nativePipingEndpointSignNormalizationLiteral = nativePipingEndpointSignNormalizationTarget := rfl

end Poincare4D.ActualPipingEndpointSignNormalization
