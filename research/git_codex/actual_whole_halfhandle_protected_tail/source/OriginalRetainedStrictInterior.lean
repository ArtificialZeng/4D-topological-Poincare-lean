import ActualClosedCompactComponentDeletion
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualWholeHalfhandleProtectedTail
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularTailPush
  ActualClosedTailCompactRegion ActualImprovedCompactEndComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- A retained point strictly above the original stage level is interior in
the same literal retained set. Native local connectedness and the actual
regular instant push are supplied internally from the original realization. -/
theorem original_retained_strict_mem_interior
    (R : OriginalRealization U) (j : ℕ) (x : CappedCylinder (U:Set P))
    (hx : x ∈ retainedSet R j) (hg : R.inputs.level j < R.function x) :
    x ∈ interior (retainedSet R j) := by
  let : LocallyConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyConnectedSpace
  let A : Set (CappedCylinder (U:Set P)) := {y | R.inputs.level j ≤ R.function y}
  let B : Set (CappedCylinder (U:Set P)) := {y | R.inputs.level j < R.function y}
  have hA : IsClosed A := isClosed_le continuous_const R.data.smooth.continuous
  have hB : IsOpen B := isOpen_lt continuous_const R.data.smooth.continuous
  have hBA : B ⊆ A := by
    intro y hy
    change R.inputs.level j < R.function y at hy
    change R.inputs.level j ≤ R.function y
    exact hy.le
  obtain ⟨D⟩ := original_regular_tail_push R j
  have hopen : IsOpen (retainedSet R j ∩ B) :=
    RetainedClosedComponents.isOpen_retained_inter
      hA hB hBA D.deformation D.zero D.positive
  exact (interior_maximal inter_subset_left hopen) ⟨hx, hg⟩

end Poincare4D.ActualWholeHalfhandleProtectedTail
