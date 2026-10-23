import TargetCurveRankMain

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTargetCurveRankExclusion
open ManifoldRelativeImmersion ActualFixedSheetTransverseStep

theorem actual_target_curve_rank_exclusion :
  ContMDiff SphereModel 𝓘(ℝ, ℝ) ∞ theta ∧
  Set.range theta = Set.Icc (0 : ℝ) 1 ∧
  ∀ (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (γ : ℝ → X),
    ContMDiff IPlane JFour ∞ β → ContMDiff 𝓘(ℝ, ℝ) JFour ∞ γ →
    ∀ C : Set ℂ,
      NativeMixedSurjectiveOn β (γ ∘ theta) (C ×ˢ Set.univ) →
      ∀ z ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, β z ≠ γ t :=
  targetCurveRankExclusionTarget_holds

end Poincare4D.ActualTargetCurveRankExclusion
