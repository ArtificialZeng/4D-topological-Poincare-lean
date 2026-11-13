import HA4Tube
import CompactSmoothFlow

/-! Global regularity of the original compactly supported capped flow. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- T1: the SAME complete flow is jointly smooth at every real time. -/
theorem ha_flowRegularityTarget_holds : ha_flowRegularityTarget U := by
  intro V hV htan hc
  obtain ⟨Φ, hzero, hcurve, hgroup, hends, hstationary, hlocal⟩ :=
    NativeBoundaryFlow.exists_capped_complete_solution_family U V hV htan hc
  have hsm := RegularLevelSmoothTransport.contMDiff_compact_solution_family
    nativeModel Φ (tsupport V) hc isClosed_closure hzero hgroup hstationary hlocal
  refine ⟨Φ, hzero, hcurve, hgroup, ?_, ?_, hstationary, hsm⟩
  · intro w t e
    cases e with
    | bottom => exact (hends w t).1
    | top => exact (hends w t).2.1
  · intro w t
    exact (hends w t).2.2

end Poincare4D.H1.Handle
