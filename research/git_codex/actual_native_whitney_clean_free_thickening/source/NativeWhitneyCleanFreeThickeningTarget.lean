import ImmersedNormalThickeningTarget
import IsolatedDoublePointTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyCleanFreeThickening
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersedNormalThickening OriginalRawGenericWhitneyFilling

/-- A smooth free normal frame and an actual native local-diffeomorphism room
on the same cleaned Whitney lens. The comparison and packet are retained. -/
def nativeWhitneyCleanFreeThickeningTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (χ : Lens ≃ₜ ClosedDisk) (β : ℂ → X) (C : Plane → X) (K : Set Plane)
    (left right : unitInterval → X) (P : IsolatedDoublePointPacket β (planeCoordinates ⁻¹' lens)),
    BoundaryComparison χ → ContMDiff IPlane JFour ∞ β →
    (∀ z, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour β z)) →
    IsCompact K → frontier lens ⊆ interior K →
    IsEmbedding (fun z : K => C z.val) →
    (∀ z ∈ K, β (planeCoordinates.symm z) = C z) →
    (∀ t : unitInterval, β (planeCoordinates.symm (diam t)) = left t) →
    (∀ t : unitInterval, β (planeCoordinates.symm (upper t)) = right t) →
    (∀ i : P.representatives, i.val.val.1 ∈ interior (planeCoordinates ⁻¹' lens) ∧
      i.val.val.2 ∈ interior (planeCoordinates ⁻¹' lens)) →
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (planeCoordinates ⁻¹' lens) ⊆ Ω ∧
      (∀ z ∈ Ω, Injective (mfderiv IPlane JFour β z)) ∧
      ∃ v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (β z),
        (∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z => (⟨β z,v i z⟩ : TangentBundle JFour X)) Ω) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℂ × ℂ → X,
          ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
          (∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ, JFour.IsInteriorPoint (H p)) ∧
          (∀ z ∈ Ω, H (z,0) = β z) ∧
          (∀ z ∈ Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient β z),
            (∀ i, b i = (Submodule.Quotient.mk (v i z) : DiskNormalQuotient β z)) ∧
            ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (β z),
              mfderiv (IPlane.prod IPlane) JFour H (z,0) = L.toContinuousLinearMap ∧
              (∀ a : ℂ, L (a,0) = mfderiv IPlane JFour β z a) ∧
              (∀ w : ℂ, L (0,w) = frameColumn (fun i => v i z) w)) ∧
          (∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ, Injective (mfderiv (IPlane.prod IPlane) JFour H p)) ∧
          IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
          (∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
            ∃ A : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
              p ∈ A.source ∧ EqOn H A A.source ∧ A.source ⊆ Ω ×ˢ ball (0 : ℂ) ρ) ∧
          (∀ z ∈ K, planeCoordinates.symm z ∈ Ω → H (planeCoordinates.symm z,0) = C z) ∧
          (∀ t : unitInterval, H (planeCoordinates.symm (diam t),0) = left t) ∧
          (∀ t : unitInterval, H (planeCoordinates.symm (upper t),0) = right t) ∧
          ∀ i : P.representatives,
            H (i.val.val.1,0) = β i.val.val.1 ∧ H (i.val.val.2,0) = β i.val.val.1

end Poincare4D.ActualNativeWhitneyCleanFreeThickening
#print axioms Poincare4D.ActualNativeWhitneyCleanFreeThickening.nativeWhitneyCleanFreeThickeningTarget
