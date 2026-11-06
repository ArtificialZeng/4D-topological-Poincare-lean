import NativeWhitneyPipingEndpointNormalTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart
open WholeWhitneyCollar (upper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualImmersionSelfPairs (tangentTransport)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

abbrev PipingParameters := ℂ × (ℝ × ℝ)
abbrev PipingModel := 𝓘(ℝ,PipingParameters)

def pipingEndpointBox (a r : ℝ) : Set PipingParameters :=
  ball (0 : ℂ) r ×ˢ (ball a r ×ˢ ball (0 : ℝ) r)

def pipingAdaptedRead (A N : ℝ → ℂ) (a : ℝ) (q : PipingParameters) : ℂ × ℂ :=
  (A q.2.1 + q.1,N q.2.1 + q.2.2 • (Complex.I * deriv N a))

/-- The explicit local coordinate map fixes the given axis and cuts out
the normal-zero plane exactly at the given time and extra coordinate zero. -/
def nativePipingAdaptedReadTarget : Prop :=
  ∀ (A N : ℝ → ℂ) (a : ℝ) (W : Set ℝ) (U : Set (ℂ × ℂ)),
    IsOpen W → a ∈ W → ContDiffOn ℝ ∞ A W → ContDiffOn ℝ ∞ N W →
    N a = 0 → deriv N a ≠ 0 → IsOpen U → (A a,0) ∈ U →
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ W ∧
      ∃ e : PartialDiffeomorph PipingModel TubeModel PipingParameters (ℂ × ℂ) ∞,
        e.source = pipingEndpointBox a r ∧ e.target ⊆ U ∧
        (∀ q, e q = pipingAdaptedRead A N a q) ∧
        ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2.1 = a ∧ q.2.2 = 0

/-- The physical original upper endpoint chart has the same arc, the same
cap chart and the entire physical original cap as its exact coordinate plane. -/
def nativeWhitneyPipingUpperAdaptedChartTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (β : ℂ → X) (O : Set ℂ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    closure O ⊆ interior complexLens → EqOn β d (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    ∀ (γ : ℝ → ℂ) (y : ℂ) (t₀ : ℝ) (h₀ : g y = β (γ 0)),
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    γ 1 = planeCoordinates.symm (upper t₀) →
    ContDiff ℝ ∞ γ → deriv γ 0 ≠ 0 → 0 < deriv (pipingUpperHeight ∘ γ) 1 →
    Injective (mfderiv IPlane JFour β (γ 0)) →
    IsCompl (mfderiv IPlane JFour β (γ 0)).range
      (((tangentTransport h₀).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g y)).range) →
    let cap := g '' closedBall (0 : ℂ) R
    let A := fun s : ℝ => (D.ΦD.symm (β (γ s))).1
    let N := fun s : ℝ => (D.ΦD.symm (β (γ s))).2
    ∃ r : ℝ, 0 < r ∧
      ∃ Ψ : PartialDiffeomorph PipingModel JFour PipingParameters X ∞,
        Ψ.source = pipingEndpointBox 1 r ∧ Ψ.target ⊆ D.ΦD.target ∧
        (∀ q, Ψ q = D.ΦD (pipingAdaptedRead A N 1 q)) ∧
        (∀ s ∈ ball (1 : ℝ) r, Ψ (0,(s,0)) = β (γ s) ∧
          Ψ.symm (β (γ s)) = (0,(s,0))) ∧
        Ψ (0,(1,0)) = g (D.Δ t₀) ∧
        (∀ q ∈ Ψ.source, Ψ q ∈ cap ↔ q.2.1 = 1 ∧ q.2.2 = 0) ∧
        ∀ x ∈ Ψ.target, x ∈ cap ↔ (Ψ.symm x).2.1 = 1 ∧ (Ψ.symm x).2.2 = 0

end Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart
#print axioms Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart.nativePipingAdaptedReadTarget
#print axioms Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart.nativeWhitneyPipingUpperAdaptedChartTarget
