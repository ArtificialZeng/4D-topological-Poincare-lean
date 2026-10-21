import NativeBottomCarrierCoverCore
import NativeTubeHighQPositiveRecovery

/-! Exact carrier-cover consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverFinal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance



/-- Unconditional original carrier cover: the exact DS203 pointwise input
is supplied by the actually compiled root recovery theorem. -/
theorem nativeCarrierCover_holds [T2Space P] :
    NativeReachBottomLeaves.nativeCarrierCover
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeBottomCarrierCoverCore.nativeCarrierCover_of_tubeHigh
    NativeTubeHighQPositiveRecovery.nativeTubeHighQPositiveTarget_holds

theorem exact_raw_unconditional_carrier_cover [T2Space P] :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    k.carrier⊆NativePFirstAxialEntryTargets.pClosedBall C∪NativeReachBottomLeaves.middle C K hg hε hchart hlt∪NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt :=
  nativeCarrierCover_holds

end Poincare4D.NativeRelativeCriticalSwap.NativeBottomCarrierCoverFinal
