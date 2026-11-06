import NativeWhitneyPipingWholeArcTubeTarget
import NativeWhitneyPipingUpperAdaptedChartTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingTransitionBlocks
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters pipingEndpointBox)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)

abbrev PipingNormal := Fin 3 → ℝ

/-- The single chosen order of the original cap and extra directions. -/
def pipingToArcCoordinates (q : PipingParameters) : ArcParameters :=
  (q.2.1,![q.1.re,q.1.im,q.2.2])

def arcToPipingCoordinates (z : ArcParameters) : PipingParameters :=
  (⟨z.2 0,z.2 1⟩,(z.1,z.2 2))

/-- The native linear derivative at every actual axis point, with the two
transverse coefficient maps also smooth as a pair and jointly on vectors. -/
def pipingAxisBlockRead
    (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (J : Set ℝ) : Prop :=
  ∃ (a : ℝ → PipingNormal →L[ℝ] ℝ) (B : ℝ → PipingNormal →L[ℝ] PipingNormal),
    ContDiffOn ℝ ∞ (fun t => (a t,B t)) J ∧
    ContDiffOn ℝ ∞ (fun z : ArcParameters => (a z.1 z.2,B z.1 z.2))
      (J ×ˢ (univ : Set PipingNormal)) ∧
    ∀ t ∈ J,
      (∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B t) ∧
      ∀ (s : ℝ) (w : PipingNormal),
        mfderiv ArcModel ArcModel U (t,0) (s,w) = (s+a t w,B t w)

/-- An actual fixed open axis forces the native first column. Neither the
transverse block nor a chosen normal extension is assumed. -/
def nativePipingAxisBlocksTarget : Prop :=
  ∀ (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (J : Set ℝ), IsOpen J →
    (∀ t ∈ J, (t,(0 : PipingNormal)) ∈ U.source ∧ U (t,0) = (t,0)) →
    pipingAxisBlockRead U J

/-- The literal overlap of the actual whole arc tube and either of the same
physical endpoint charts, after one fixed native real linear coordinate order. -/
def nativeWhitneyPipingTransitionBlocksTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (γ : ℝ → ℂ) (Q : Set X)
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
    nativeWholeArcTubeRead (β ∘ γ) Q T r →
    ∀ (c ε : ℝ)
      (E : PartialDiffeomorph PipingModel JFour PipingParameters X ∞),
    c ∈ Icc (0 : ℝ) 1 → 0 < ε → E.source = pipingEndpointBox c ε →
    (∀ t ∈ ball c ε, E (0,(t,0)) = β (γ t)) →
    ∃ (L : PipingParameters ≃L[ℝ] ArcParameters)
      (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
      (δ : ℝ),
      (∀ q, L q = pipingToArcCoordinates q) ∧
      (∀ z, L.symm z = arcToPipingCoordinates z) ∧
      (∀ z, U z = T.symm (E (arcToPipingCoordinates z))) ∧
      (∀ z, U.symm z = pipingToArcCoordinates (E.symm (T z))) ∧
      U.source = {z | arcToPipingCoordinates z ∈ E.source ∧
        E (arcToPipingCoordinates z) ∈ T.target} ∧
      0 < δ ∧ δ < ε ∧
      ball c δ ×ˢ ball (0 : PipingNormal) δ ⊆ U.source ∧
      (∀ t ∈ ball c δ, U (t,0) = (t,0)) ∧
      pipingAxisBlockRead U (ball c δ)

end Poincare4D.ActualNativeWhitneyPipingTransitionBlocks
#print axioms Poincare4D.ActualNativeWhitneyPipingTransitionBlocks.nativePipingAxisBlocksTarget
#print axioms Poincare4D.ActualNativeWhitneyPipingTransitionBlocks.nativeWhitneyPipingTransitionBlocksTarget
