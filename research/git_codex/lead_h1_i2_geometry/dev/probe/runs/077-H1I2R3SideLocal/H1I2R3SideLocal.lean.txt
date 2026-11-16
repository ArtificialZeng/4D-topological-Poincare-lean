import H1I2R3LocalStrata
import H1I2R3Pullback
import H1I2NetFrontier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem bottom_tail_locallyPathConnected (R : OriginalRealization U)
    {X : Set (W U)} (N : NeatFrontier U X) :
    LocallyPathConnectedSpace ((bottom (U : Set P)) ⁻¹' X) := by
  letI : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  apply locallyPathConnected_of_localRetraction
  apply localRetraction_preimage (bottom (U : Set P)) R.bottom_retraction
    (bottom (U : Set P)).continuous R.bottom_retraction.continuous
    (fun p => DFunLike.congr_fun R.bottom_retracts p) X
  intro a
  obtain ⟨O,hO,ha,r,hr,hfix,hstr⟩ := neat_hasLocalRetraction_strata N a
  exact ⟨O,hO,ha,r,hr,hfix,fun w hw => hstr .bottom w hw⟩

theorem top_tail_locallyPathConnected (R : OriginalRealization U)
    {X : Set (W U)} (N : NeatFrontier U X) :
    LocallyPathConnectedSpace ((top (U : Set P)) ⁻¹' X) := by
  letI : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace Euclidean4 U
  apply locallyPathConnected_of_localRetraction
  apply localRetraction_preimage (top (U : Set P)) R.top_retraction
    (top (U : Set P)).continuous R.top_retraction.continuous
    (fun p => DFunLike.congr_fun R.top_retracts p) X
  intro a
  obtain ⟨O,hO,ha,r,hr,hfix,hstr⟩ := neat_hasLocalRetraction_strata N a
  exact ⟨O,hO,ha,r,hr,hfix,fun w hw => hstr .top w hw⟩
end Poincare4D.H1.Handle.H1I2
