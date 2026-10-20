import ActualRegularTailPush
import OriginalCountableMorseDecomposition
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualRegularTailPush
open ProperCobordism OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
/-- Every original stage has a genuine same-W, both-end-preserving instant
push from its closed Morse tail into its open Morse tail. No collar or
component-equivalence input is retained. -/
theorem original_regular_tail_push {U : Opens P} (R : OriginalRealization U) (n : ℕ) :
    Nonempty (InstantTailPush U R.function (R.inputs.level n) (R.inputs.buffer n)) :=
  exists_actual_regular_tail_push U R.function R.bottom_function R.top_function
    R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline
    (R.inputs.level n) (R.inputs.buffer n) (R.inputs.lower n)
    (R.inputs.regular n) (R.inputs.bottom_regular n) (R.inputs.top_regular n)
end Poincare4D.ActualRegularTailPush
