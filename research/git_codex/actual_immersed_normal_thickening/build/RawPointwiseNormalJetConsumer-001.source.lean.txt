import PointwiseNormalJetCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open ManifoldRelativeImmersion ActualImmersionNormalFrame

theorem rawPointwiseNormalJetConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S⊆Ω ∧
      (∀ z∈Ω, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈Ω, JFour.IsInteriorPoint (d z)) ∧
      ∃ v : Fin 2→∀ z : ℂ, TangentSpace JFour (d z),
        (∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
          (fun z=> (⟨d z,v i z⟩ : TangentBundle JFour X)) Ω) ∧
        ∀ z∈Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          (∀ i, b i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) ∧
          ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
            (∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z a) ∧
            (∀ w : ℂ, L (0,w)=frameColumn (fun i=>v i z) w) := pointwiseNormalJetTarget_holds

end Poincare4D.ActualImmersedNormalThickening
