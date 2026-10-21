import NativeCrossingLeaves

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCrossingRegionCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P]

/-- Exact frozen hit Target with DS-203's exact frozen Prop as the only
explicit temporary Core hypothesis. All confinement and exit proofs above
are internal, for the same supplied actual Flow and the same supplied rhoS. -/
theorem nativeCrossingRegionHitTarget_of_high
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCrossingRegionHitTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G ρs hAs hsB _hcut Φ k hΦ x hx
  exact CrossingRegion.exists_hit_crossingExitSet D F hg hp hq hε hchart hlt C K G Hhigh hAs hsB Φ hΦ hx

#print axioms nativeCrossingRegionHitTarget_of_high
end Poincare4D.NativeRelativeCriticalSwap.NativeCrossingRegionCore
