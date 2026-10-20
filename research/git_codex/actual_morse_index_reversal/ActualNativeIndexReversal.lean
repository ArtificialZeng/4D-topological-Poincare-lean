import FiniteDimensionalIndexReversal
import ActualNativeGradientDynamics

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseIndexReversal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}

/-- Local native five-dimensional duality at the ACTUAL original critical
point. No assertion that the whole negative function has compact sublevels. -/
theorem actual_native_index_neg_add (D:OriginalMorseData U g f₀ f₁)
    (q:CappedCylinder (U:Set P)) (hq:IsCriticalPointAt nativeModel g q) :
    morseIndex nativeModel (fun x=>-g x) q+morseIndex nativeModel g q=5 := by
  have h:=morseIndex_neg_add_finrank (D.morse q hq)
  simpa [Euclidean4,Module.finrank_prod] using h

/-- All true local negation data together, available to a future bounded
reverse-slab construction without fabricating global MorseData(-g). -/
theorem actual_native_index_reversal (D:OriginalMorseData U g f₀ f₁)
    (q:CappedCylinder (U:Set P)) (hq:IsCriticalPointAt nativeModel g q) :
    IsCriticalPointAt nativeModel (fun x=>-g x) q ∧
    IsNondegenerateCriticalPointAt nativeModel (fun x=>-g x) q ∧
    morseIndex nativeModel (fun x=>-g x) q=5-morseIndex nativeModel g q ∧
    (morseIndex nativeModel g q≤2→3≤morseIndex nativeModel (fun x=>-g x) q) := by
  have hnd:=D.morse q hq
  have hsum:=actual_native_index_neg_add D q hq
  refine ⟨(NegDual.isCriticalPointAt_neg_iff nativeModel g q).mpr hq,
    (NegDual.isNondegenerateCriticalPointAt_neg_iff nativeModel g q).mpr hnd,?_,?_⟩
  · omega
  · omega

end Poincare4D.ActualMorseIndexReversal
