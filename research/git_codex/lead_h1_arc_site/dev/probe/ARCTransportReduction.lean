import ARCTransportReach
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
/-- Conditional assembly of the lead's single-seed, one-junction route. All open
geometric inputs are named frozen statements; no exact-core supplier is assumed. -/
theorem exactArcCoreTarget_of_transportTargets
    (hm : MoveTarget U) (hs : SeedTarget U) (hj : JoinedTipsTarget U)
    (he : EndTarget U) (hc : ConnectorTarget U) (ha : AssemblyTarget U) :
    exactArcCoreTarget U := by
  intro X N A
  obtain ⟨⟨B⟩,⟨C⟩⟩ := hs N A
  obtain ⟨ms,hms⟩ := reachTarget_of_joinedTips hj hm N A B C
  obtain ⟨D,ns,heq⟩ := he N A B C ms hms
  obtain ⟨c⟩ := hc N A C D
  exact ha N A C D c

/-- The same named inputs imply the unchanged H1 arc-site leaf. -/
theorem arcSiteLeaf_of_transportTargets
    (hm : MoveTarget U) (hs : SeedTarget U) (hj : JoinedTipsTarget U)
    (he : EndTarget U) (hc : ConnectorTarget U) (ha : AssemblyTarget U) :
    ArcSiteLeaf U :=
  arcSiteLeaf_of_exactCore (exactArcCoreTarget_of_transportTargets hm hs hj he hc ha)
end Poincare4D.H1.Handle.H1I2.ARCTransport
