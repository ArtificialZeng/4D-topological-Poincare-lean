import HGCocoreGlue

/-! HA2b for the exact frozen R2 statement. HA2a remains the specified hypothesis. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original R2 gluing target, with both actual stratum-preserving retractions. -/
theorem handleGlueTarget_holds : handleGlueTarget U := by
  intro hm X N j S O M hc Ny
  obtain ⟨r, hr, hr1, hz⟩ := hg_cocore_radius_exists
  let C := fun i => hg_makeCocore hm M hc hr hr1 hz i
  have hC i : (C i).set = M.chart i '' modelCocore (S i).placement (S i).k :=
    hg_makeCocore_set hm M hc hr hr1 hz i
  refine ⟨{
    tail := M.tail
    closed := hc
    neat := Ny
    outside := hg_tail_outside M
    nested := hg_tail_nested M
    core_done := hg_core_done M
    cocore := C
    retract_core := hg_retract_core hm M hc
    retract_cocore := hg_retract_cocore hm M hc C hC }, rfl⟩

end Poincare4D.H1.Handle
