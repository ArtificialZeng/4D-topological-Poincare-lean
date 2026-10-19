import ActualPunctureSmoothing

noncomputable section
set_option autoImplicit false
open Set Poincare4D
open scoped ContinuousMap Manifold ContDiff
namespace ActualPunctureSmoothingMilestoneReview

-- The exact public target. This is an audit witness, not new mathematics.
theorem exact_original_target
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ atlas : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := atlas
      IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) :=
  LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing h p

#check @LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
#print axioms DS061EnumerationCompletion.enumeration_checkpoint
#print axioms LashofFiniteRunPrefixCompletion.prefix_placement_checkpoint
#print axioms LashofActualStageHoleGlobalization.exists_grouped_original_history
#print axioms LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing
#print axioms exact_original_target
end ActualPunctureSmoothingMilestoneReview
