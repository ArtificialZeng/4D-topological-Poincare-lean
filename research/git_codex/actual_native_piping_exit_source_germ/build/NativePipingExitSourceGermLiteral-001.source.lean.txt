import NativePipingExitSourceGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativePipingExitSourceGerm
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

theorem nativePipingExitSourceGermTarget_literal : nativePipingExitSourceGermTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (β : ℂ → X) (O : Set ℂ),
    closure O ⊆ interior complexLens →
    EqOn β (lowerTwistActualDisk D.β C.Ψ C.δ C.m) (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    ∀ (γ : ℝ → ℂ) (t₀ c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞),
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    γ 1 = planeCoordinates.symm (upper t₀) →
    c ≠ 0 → ContDiff ℝ ∞ (σ : ℂ → ℂ) →
    (∀ t : ℝ, σ (t : ℂ) = γ t) →
    ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
      fun u => planeCoordinates.symm (upper (t₀ + c*u))) →
    (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1))
      (mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) 1 (1 : ℝ))).2 ≠ 0 →
    ∀ U : Set ℂ, IsOpen U → D.Δ t₀ ∈ U →
    ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
      (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = D.Δ t₀ ∧ Ψ.symm (D.Δ t₀) = 0 ∧
      Ψ.target ⊆ D.WD ∩ U ∧
      (∀ z ∈ Ψ.source, Ψ z = D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)) ∧
      ContMDiffOn IPlane JFour ∞
        (fun z : ℂ => g (D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)))
        Ψ.source ∧
      (∀ x ∈ Ψ.target, g (D.Δ (t₀ + c*(Ψ.symm x).re) +
        (Ψ.symm x).im • (Complex.I * deriv D.Δ t₀)) = g x) ∧
      g (D.Δ (t₀ + c*(0 : ℂ).re) + (0 : ℂ).im • (Complex.I * deriv D.Δ t₀)) = β (σ 1) ∧
      (∀ᶠ u : ℝ in 𝓝 0,
        g (D.Δ (t₀ + c*(u : ℂ).re) + (u : ℂ).im • (Complex.I * deriv D.Δ t₀)) =
          β (σ (1 + (u : ℂ) * Complex.I))) ∧
      mfderiv IPlane JFour
        (fun z : ℂ => g (D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)))
        0 Complex.I ∉ LinearMap.range (mfderiv IPlane JFour (fun z : ℂ => β (σ z)) 1).toLinearMap) := Iff.rfl

end Poincare4D.ActualNativePipingExitSourceGerm

#print axioms Poincare4D.ActualNativePipingExitSourceGerm.nativePipingExitSourceGermTarget_literal
