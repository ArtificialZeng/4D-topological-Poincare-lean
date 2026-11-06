import NativeWhitneyPipingPhysicalArcTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingEndpointNormal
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

/-- The actual arc velocity at each endpoint leaves the native tangent plane
of the original cap. At the upper endpoint it has the exact retained chart
normal read of the original signed-height derivative. -/
def nativeWhitneyPipingEndpointNormalTarget : Prop :=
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
    let v₀ := mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) 0 (1 : ℝ)
    let v₁ := mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) 1 (1 : ℝ)
    ∃ h₁ : g (D.Δ t₀) = β (γ 1),
      (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁).2 =
        (-deriv (pipingUpperHeight ∘ γ) 1) • D.νD t₀ ∧
      (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁).2 ≠ 0 ∧
      v₁ ∉ (((tangentTransport h₁).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g (D.Δ t₀))).range) ∧
      v₀ ∉ (((tangentTransport h₀).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g y)).range)

end Poincare4D.ActualNativeWhitneyPipingEndpointNormal
#print axioms Poincare4D.ActualNativeWhitneyPipingEndpointNormal.nativeWhitneyPipingEndpointNormalTarget
