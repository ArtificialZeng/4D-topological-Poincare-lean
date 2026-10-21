import NativeFiniteCriticalCore

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteCriticalFinal
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteRelativeCancelTargets NativeFiniteDisjointCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

/-- The SAME relative assembly has the exact remaining critical set and
actual Morse indices. Endpoint regularity is derived from the raw D_i. -/
theorem nativeFiniteCriticalSetTarget_holds :
    nativeFiniteCriticalSetTarget (P:=P) (U:=U) (g:=g) := by
  intro ι _ _ a b data hg hd
  obtain ⟨f,hm,hrel⟩ := NativeFiniteRelativeCancel.exists_relative_assembly ι a b data hg hd
  obtain ⟨hcrit,hindex⟩ := NativeFiniteCriticalCore.assemble_critical_set_and_index
    data hg.continuous hm hrel.1
  exact ⟨assemble g f,hrel,hcrit,hindex⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteCriticalFinal
