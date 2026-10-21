import NativeQPositiveFaceTarget

/-! DS-203 (assigned by Claude, leader): the actual closed middle flow tube
above the hi₁ level lies in the literal q positive region.
Reference stable435 Cancellation/Flow/CancelFlowQ2.lean:644–706
(`closedFlowTube_high_subset_qPositiveRegion`). Pointwise specification only:
no Φ, no stay/face/entry certificate is an input. Consumers: LEAD-006 crossing
region (middle at hi₁) and LEAD-008 perturbation-support cases. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open GoodCancelConsts

/-- Literal native statement of reference CancelFlowQ2:644 on the ORIGINAL capped W:
`k.middle.carrier` is the actual closed middle flow tube (CancelMiddleTube.closedFlowTube),
and `qPositiveRegion` is the LEAD-004 literal region (e4342bcb8). -/
def nativeTubeHighQPositiveTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : GoodCancelConsts.NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ x∈k.middle.carrier, k.middle.hi₁≤g x →
      x∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt

#check @nativeTubeHighQPositiveTarget
#print nativeTubeHighQPositiveTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveTargets
