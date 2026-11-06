import NativePipingLensHalfPlaneStripTarget
import NativeWhitneyPipingEndpointNormalTarget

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

/-- The actual cap exit chart with the same source normalization and original corrected disk. -/
def nativePipingExitSourceGermTarget : Prop :=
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
    let y := D.Δ t₀
    let n := Complex.I * deriv D.Δ t₀
    let ψ := fun z : ℂ => D.Δ (t₀ + c*z.re) + z.im • n
    let f₁ := g ∘ ψ
    let βs := β ∘ σ
    ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
      (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = y ∧ Ψ.symm y = 0 ∧
      Ψ.target ⊆ D.WD ∩ U ∧ EqOn Ψ ψ Ψ.source ∧
      ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
      (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = g x) ∧
      f₁ 0 = βs 1 ∧
      (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ) * Complex.I)) ∧
      mfderiv IPlane JFour f₁ 0 Complex.I ∉
        LinearMap.range (mfderiv IPlane JFour βs 1).toLinearMap

end Poincare4D.ActualNativePipingExitSourceGerm

#print axioms Poincare4D.ActualNativePipingExitSourceGerm.nativePipingExitSourceGermTarget
