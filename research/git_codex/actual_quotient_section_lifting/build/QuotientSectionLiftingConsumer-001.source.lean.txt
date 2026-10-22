import QuotientSectionLifting

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualQuotientSectionLifting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame

/-- The exact expanded original rank-only consumer, with no atlas, tangent
lift, global splitting or extra normal/paracompact base premise. -/
theorem exact_original_rank_only_section_lifting_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (σ : ∀ z : S, DiskNormalQuotient d z)
    (_hσ : QuotientSectionContinuousInCharts d hd S σ),
    ∃ v : ∀ z : S, TangentSpace JFour (d z),
      Continuous (fun z : S => (⟨z,v z⟩ : NativePullback d S)) ∧
      (∀ z : S, (Submodule.Quotient.mk (v z) : DiskNormalQuotient d z) = σ z) := rawTarget_holds

end Poincare4D.ActualQuotientSectionLifting
