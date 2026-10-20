import ActualWholeHalfhandleAmbientFeet
import ActualClosedCompactComponentDeletion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularTailPush
  ActualClosedTailCompactRegion ActualImprovedCompactEndComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual component saturation supplies a single ambient OPEN neighborhood of
all retained points on which raw superlevel membership is exact retention.
The neighborhood is produced from the original instant push, not assumed. -/
theorem exists_actual_retention_neighborhood {U : Opens P} (R : OriginalRealization U) (m : ℕ) :
    ∃ V : Set (CappedCylinder (U:Set P)), IsOpen V ∧ retainedSet R m ⊆ V ∧
      ∀ x ∈ V, x ∈ retainedSet R m ↔ R.inputs.level m ≤ R.function x := by
  let : LocallyConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyConnectedSpace
  let A : Set (CappedCylinder (U:Set P)) := {x | R.inputs.level m ≤ R.function x}
  let B : Set (CappedCylinder (U:Set P)) := {x | R.inputs.level m < R.function x}
  have hA : IsClosed A := isClosed_le continuous_const R.data.smooth.continuous
  have hB : IsOpen B := isOpen_lt continuous_const R.data.smooth.continuous
  have hBA : B ⊆ A := by
    intro x hx
    exact (show R.inputs.level m < R.function x from hx).le
  obtain ⟨D⟩ := original_regular_tail_push R m
  have hrel : IsOpen ((Subtype.val : A → CappedCylinder (U:Set P)) ⁻¹' retainedSet R m) :=
    (RetainedClosedComponents.isClopen_preimage_retained hA hB hBA
      D.deformation D.zero D.positive).2
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hrel
  have hiff (x : A) : (x:CappedCylinder (U:Set P))∈V ↔
      (x:CappedCylinder (U:Set P))∈retainedSet R m := by
    exact Set.ext_iff.mp hEq x
  refine ⟨V,hV,?_,?_⟩
  · intro x hx
    exact (hiff ⟨x,hx.1⟩).mpr hx
  · intro x hx
    exact ⟨fun hr => hr.1,fun hraw => (hiff ⟨x,hraw⟩).mp hx⟩

end Poincare4D.ActualOpenHalfhandleFootPairChart
