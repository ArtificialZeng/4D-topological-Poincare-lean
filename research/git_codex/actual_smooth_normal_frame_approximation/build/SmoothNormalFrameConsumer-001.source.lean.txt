import SmoothNormalFrameFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothNormalFrameApproximation
open ManifoldRelativeImmersion ActualImmersionNormalFrame

/-- Fully expanded original-input consumer, with the literal native total-space
smoothness and literal derivative-quotient basis at every point of the open set. -/
theorem original_smooth_native_frame_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) [ContractibleSpace S]
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)),
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧
      (∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z ∈ Ω, JFour.IsInteriorPoint (d z)) ∧
      ∃ v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z),
        (∀ i, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
          (fun z => (⟨d z, v i z⟩ : TangentBundle JFour X)) Ω) ∧
        ∀ z ∈ Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          ∀ i, b i = (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z) :=
  actualSmoothNormalFrameTarget_holds

end Poincare4D.ActualSmoothNormalFrameApproximation
