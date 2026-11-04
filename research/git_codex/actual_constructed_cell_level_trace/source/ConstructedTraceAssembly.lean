import ActualEndpointZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualConstructedCellLevelTrace
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualAllStrataPairPasting ActualJointGlobalRegularFamily ActualJointDeepTransport
open NativeComparisonTransport NativeJointSuspension ControlledAllStrataAttachment
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualOriginalCommonDeepPair ActualOriginalCellularReadNormalization
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Staged assembly only: the genuine initial-model face law is a separate
still required producer, never smuggled into the ORIGINAL theorem as a premise. -/
theorem constructed_trace_from_initial_model
    (hinitial : initialCellLevelTraceTarget) : constructedCellLevelTraceTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg S a ha p h₂ q b
  let z := selectedPoint A.cut p h₂ (q,b)
  let w := (controlledAllStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z)).val
  have hv : (upperSelectedPoint A.cut a p h₂ (q,b)).val=S.endpointHomeomorph w := ha z
  calc
    g (upperSelectedPoint A.cut a p h₂ (q,b)).val=c+A.b/4 ↔
        normalizedFamily A ((upperSelectedPoint A.cut a p h₂ (q,b)).val,1)=0 := by
      rw [normalizedFamily_one]
      constructor <;> intro h <;> linarith
    _ ↔ normalizedFamily A (w,0)=0 := by
      rw [hv]
      exact endpoint_zero_iff S w
    _ ↔ ‖b.val‖=1 := hinitial P U g f₀ f₁ u v N F c ρ A hg.continuous p h₂ q b

end Poincare4D.ActualConstructedCellLevelTrace
