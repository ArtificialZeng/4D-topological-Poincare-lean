import NativeWhitneyPipingTransitionBlocksTarget
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.LinearAlgebra.Determinant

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

/-- The extra real coordinate is the only physical coordinate changed. -/
def pipingExtraSignChange (flip : Bool) : PipingParameters ≃L[ℝ] PipingParameters :=
  (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (if flip then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ))

def pipingNormalSignChange (flip : Bool) : PipingNormal ≃L[ℝ] PipingNormal :=
  ContinuousLinearEquiv.piCongrRight
    (fun i : Fin 3 => if flip && decide (i = 2) then
      ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)

def pipingNormalMatrix (B : PipingNormal →L[ℝ] PipingNormal) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) B.toLinearMap

def pipingExtraReflectionTarget : Prop :=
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

section Selected

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

def pipingEndpointCapRead
    (E : PartialDiffeomorph PipingModel JFour PipingParameters X ∞)
    (c : ℝ) (cap : Set X) : Prop :=
  (∀ q ∈ E.source, E q ∈ cap ↔ q.2.1 = c ∧ q.2.2 = 0) ∧
  ∀ x ∈ E.target, x ∈ cap ↔ (E.symm x).2.1 = c ∧ (E.symm x).2.2 = 0

def pipingEndpointDiskRead
    (E : PartialDiffeomorph PipingModel JFour PipingParameters X ∞)
    (disk : Set X) : Prop :=
  (∀ q ∈ E.source, E q ∈ disk ↔ q.1 = 0) ∧
  ∀ x ∈ E.target, x ∈ disk ↔ (E.symm x).1 = 0

/-- The actual selected derivative components, in the fixed physical
coordinate order, remain available to the next smooth frame consumer. -/
def pipingEndpointConcreteTransition
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞)
    (E : PartialDiffeomorph PipingModel JFour PipingParameters X ∞)
    (c ε δ : ℝ)
    (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (a : ℝ → PipingNormal →L[ℝ] ℝ) (B : ℝ → PipingNormal →L[ℝ] PipingNormal) : Prop :=
  (∀ z, U z = T.symm (E (arcToPipingCoordinates z))) ∧
  (∀ z, U.symm z = pipingToArcCoordinates (E.symm (T z))) ∧
  U.source = {z | arcToPipingCoordinates z ∈ E.source ∧
    E (arcToPipingCoordinates z) ∈ T.target} ∧
  0 < δ ∧ δ < ε ∧
  ball c δ ×ˢ ball (0 : PipingNormal) δ ⊆ U.source ∧
  (∀ t ∈ ball c δ, U (t,0) = (t,0)) ∧
  ContDiffOn ℝ ∞ (fun t => (a t,B t)) (ball c δ) ∧
  ContDiffOn ℝ ∞ (fun z : ArcParameters => (a z.1 z.2,B z.1 z.2))
    (ball c δ ×ˢ (univ : Set PipingNormal)) ∧
  ∀ t ∈ ball c δ,
    (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B t) ∧
    ∀ (s : ℝ) (w : PipingNormal),
      mfderiv ArcModel ArcModel U (t,0) (s,w) = (s+a t w,B t w)

end Selected

/-- Adjust the upper endpoint only if necessary, on the same physical T.
The upper cap parameters and the literal lower β sheet stay fixed. -/
def nativePipingEndpointSignNormalizationTarget : Prop :=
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
      pipingEndpointConcreteTransition T E₀ 0 ε₀ δ₀ U₀ a₀ B₀ ∧
      pipingEndpointConcreteTransition T E₁ 1 ε₁ δ₁ U₁ a₁ B₁ ∧
      pipingEndpointConcreteTransition T E₁' 1 ε₁ δ₁' U₁' a₁' B₁' ∧
      (flip = true ↔ (pipingNormalMatrix (B₀ 0)).det * (pipingNormalMatrix (B₁ 1)).det < 0) ∧
      (∀ t ∈ ball (1 : ℝ) δ₁ ∩ ball 1 δ₁',
        let Jₙ := (pipingNormalSignChange flip).toContinuousLinearMap
        a₁' t = (a₁ t).comp Jₙ ∧ B₁' t = (B₁ t).comp Jₙ ∧
        (pipingNormalMatrix (B₁' t)).det =
          if flip then -(pipingNormalMatrix (B₁ t)).det else (pipingNormalMatrix (B₁ t)).det) ∧
      0 < (pipingNormalMatrix (B₀ 0)).det * (pipingNormalMatrix (B₁' 1)).det

end Poincare4D.ActualPipingEndpointSignNormalization
#print axioms Poincare4D.ActualPipingEndpointSignNormalization.pipingExtraReflectionTarget
#print axioms Poincare4D.ActualPipingEndpointSignNormalization.nativePipingEndpointSignNormalizationTarget
