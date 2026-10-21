import CancelOriginalOpenEndsCore
import CancelOriginalMorseFinalTarget
import NativeOpenEndPair

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The exact real root supplier, including OPEN neighbourhood equality,
discharges the formerly explicit temporary Core input. -/
theorem root_supplies_singlePairOpenEnd : singlePairOpenEndTarget (U:=U) (g:=g) :=
  NativeOpenEndPair.nativeOpenEndPairTarget_holds

/-- Actual OriginalMorseData preservation for an already selected countable
family. No open-neighbourhood, successful-modification or new-data input. -/
theorem cancelOriginalMorseTarget_holds :
    cancelOriginalMorseTarget (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  cancelOriginalMorseCoreTarget_holds root_supplies_singlePairOpenEnd

end Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse

#check @Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelOriginalMorseTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelOriginalMorseTarget_holds
