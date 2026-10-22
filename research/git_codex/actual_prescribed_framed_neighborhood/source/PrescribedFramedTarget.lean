import SubordinateNativeAtlasCore
import ConstructedNormalFamilyConsumer
import NativeProductJet
import NativeFullRankRoom
import LocalDiffeomorphRoom
import OpenRegularRoom

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

/-- Actual arbitrary prescribed sections; no contractibility or desired family input. -/
def prescribedFramedImmersiveTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S O : Set ℂ) (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (hv : ∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z,v i z⟩ : TangentBundle JFour X)) O)
    (hind : ∀ z ∈ S, LinearIndependent ℝ
      (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z))),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧ Ω ⊆ O ∧
      (∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z ∈ Ω, JFour.IsInteriorPoint (d z)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℂ × ℂ → X,
        ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
        (∀ z ∈ Ω, H (z,0) = d z) ∧
        (∀ z ∈ Ω, ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
          mfderiv (IPlane.prod IPlane) JFour H (z,0) = L.toContinuousLinearMap ∧
          (∀ a : ℂ, L (a,0) = mfderiv IPlane JFour d z a) ∧
          (∀ w : ℂ, L (0,w) = w.re • v 0 z + w.im • v 1 z)) ∧
        (∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
          Injective (mfderiv (IPlane.prod IPlane) JFour H p)) ∧
        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ)

/-- The same prescribed jet, with genuine injection of the core. -/
def prescribedFramedEmbeddedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S O : Set ℂ) (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (hv : ∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z,v i z⟩ : TangentBundle JFour X)) O)
    (hind : ∀ z ∈ S, LinearIndependent ℝ
      (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)))
    (hinj : InjOn d S),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧ Ω ⊆ O ∧
      (∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z ∈ Ω, JFour.IsInteriorPoint (d z)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℂ × ℂ → X,
        ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
        (∀ z ∈ Ω, H (z,0) = d z) ∧
        (∀ z ∈ Ω, ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
          mfderiv (IPlane.prod IPlane) JFour H (z,0) = L.toContinuousLinearMap ∧
          (∀ a : ℂ, L (a,0) = mfderiv IPlane JFour d z a) ∧
          (∀ w : ℂ, L (0,w) = w.re • v 0 z + w.im • v 1 z)) ∧
        (∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
          Injective (mfderiv (IPlane.prod IPlane) JFour H p)) ∧
        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) ∧
        IsOpenEmbedding (fun p : Ω ×ˢ ball (0 : ℂ) ρ => H p.val)

end Poincare4D.ActualPrescribedFramedNeighborhood
