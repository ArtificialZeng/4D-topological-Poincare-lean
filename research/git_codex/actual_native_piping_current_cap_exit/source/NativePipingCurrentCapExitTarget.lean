import NativePipingExitSourceGermTarget
import NativeWhitneyPipingEndpointNormalTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativePipingCurrentCapExit
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (upper)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

/-- Current cap exit on the same normalized source chart after an actual protected move. -/
def nativePipingCurrentCapExitTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (β f : ℂ → X) (O Pmove : Set ℂ)
    (aCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞),
    closure O ⊆ interior complexLens →
    EqOn β (lowerTwistActualDisk D.β C.Ψ C.δ C.m) (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    IsCompact Pmove → Pmove ⊆ aCap.source →
    Disjoint aCap.source (g ⁻¹' (β '' frontier complexLens)) →
    EqOn f g Pmoveᶜ →
    ∀ (γ : ℝ → ℂ) (y₀ : ℂ) (t₀ : ℝ) (h₀ : g y₀ = β (γ 0)),
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    γ 1 = planeCoordinates.symm (upper t₀) →
    ContDiff ℝ ∞ γ → deriv γ 0 ≠ 0 → 0 < deriv (pipingUpperHeight ∘ γ) 1 →
    Injective (mfderiv IPlane JFour β (γ 0)) →
    IsCompl (mfderiv IPlane JFour β (γ 0)).range
      (((tangentTransport h₀).toContinuousLinearMap.comp (mfderiv IPlane JFour g y₀)).range) →
    ∀ (c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞),
    c ≠ 0 → ContDiff ℝ ∞ (σ : ℂ → ℂ) →
    (∀ t : ℝ, σ (t : ℂ) = γ t) →
    ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
      fun u => planeCoordinates.symm (upper (t₀ + c*u))) →
    ∀ U : Set ℂ, IsOpen U → D.Δ t₀ ∈ U →
    let yₑ := D.Δ t₀
    let ψ := fun z : ℂ => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
    let βs := β ∘ σ
    let f₁ := f ∘ ψ
    let v₁ := mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) 1 (1 : ℝ)
    ∃ hₑ : f yₑ = β (γ 1),
      (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁).2 =
        (-deriv (pipingUpperHeight ∘ γ) 1) • D.νD t₀ ∧
      (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁).2 ≠ 0 ∧
      v₁ ∉ (((tangentTransport hₑ).toContinuousLinearMap.comp
        (mfderiv IPlane JFour f yₑ)).range) ∧
      ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
        (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = yₑ ∧ Ψ.symm yₑ = 0 ∧
        Ψ.target ⊆ D.WD ∩ (U ∩ Pmoveᶜ) ∧ EqOn Ψ ψ Ψ.source ∧
        EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source ∧
        ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
        (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x) ∧
        f₁ 0 = βs 1 ∧
        f₁ =ᶠ[𝓝 0] (g ∘ ψ) ∧
        mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 ∧
        (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ) * Complex.I)) ∧
        mfderiv IPlane JFour f₁ 0 Complex.I ∉
          LinearMap.range (mfderiv IPlane JFour βs 1).toLinearMap

end Poincare4D.ActualNativePipingCurrentCapExit

#print axioms Poincare4D.ActualNativePipingCurrentCapExit.nativePipingCurrentCapExitTarget
