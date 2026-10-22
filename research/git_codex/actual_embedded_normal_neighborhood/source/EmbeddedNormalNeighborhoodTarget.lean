import ActualImmersedThickeningConsumers
import Mathlib.Topology.IsLocalHomeomorph
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

def compactInjectionRoomTarget : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] (f : E → Y)
    (K O : Set E) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hc : ContinuousOn f O)
    (hl : ∀ x ∈ O, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ InjOn f U)
    (hi : InjOn f K),
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ InjOn f U

/-- The SAME genuine native thickening becomes an open embedding only under
actual injection of the original map on its compact core. -/
def actualEmbeddedNormalNeighborhoodTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (hinj : InjOn d S),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S⊆Ω ∧
      (∀ z∈Ω, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈Ω, JFour.IsInteriorPoint (d z)) ∧
      ∃ v : Fin 2→∀ z : ℂ, TangentSpace JFour (d z),
        (∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z=> (⟨d z,v i z⟩ : TangentBundle JFour X)) Ω) ∧
        ∃ ρ : ℝ, 0<ρ ∧ ∃ H : ℂ × ℂ→X,
          ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0:ℂ) ρ) ∧
          (∀ z∈Ω, H (z,0)=d z) ∧
          (∀ z∈Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
            (∀ i, b i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) ∧
            ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
              mfderiv (IPlane.prod IPlane) JFour H (z,0)=L.toContinuousLinearMap ∧
              (∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z a) ∧
              (∀ w : ℂ, L (0,w)=frameColumn (fun i=>v i z) w)) ∧
          (∀ p∈Ω ×ˢ ball (0:ℂ) ρ,
            Injective (mfderiv (IPlane.prod IPlane) JFour H p)) ∧
          IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0:ℂ) ρ) ∧
          IsOpenEmbedding (fun p : Ω ×ˢ ball (0:ℂ) ρ => H p.val)

end Poincare4D.ActualEmbeddedNormalNeighborhood
