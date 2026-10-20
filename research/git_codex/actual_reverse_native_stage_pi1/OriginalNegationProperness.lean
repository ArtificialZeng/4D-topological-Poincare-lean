import ReverseSingletonWindow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualReverseNativeStagePi1
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}

/-- Negation preserves the actual proper map. This says NOTHING about
compactness of negative sublevels, and does not create negative MorseData. -/
theorem original_negative_function_proper (D : OriginalMorseData U g f₀ f₁) :
    IsProperMap (fun x=>-g x) :=
  (Homeomorph.neg ℝ).isProperMap.comp D.proper

end Poincare4D.ActualReverseNativeStagePi1
