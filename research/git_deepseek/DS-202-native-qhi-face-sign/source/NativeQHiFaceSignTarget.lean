import NativeQRegionGeometryRecovery

/-! DS202 SPEC ONLY. Pointwise q hi₁-face sign on the ORIGINAL W, SAME C/K/G:
reference CancelFlowQ2 171–197 (`two_δ_lt_uB` and the uB-sign half of `hi₁_face`).
Consumer: the native q positive-region face lemma (reference CancelFlowQ2 211–247).
No tube, flow, height or sign certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSignTargets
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

/-- OPEN. (1) the literal scalar inequality 2δ < uB; (2) on the actual hi₁ level,
every point of the literal q coordinate region has σ·uq ≥ uB. -/
def nativeQHiFaceSignTarget [T2Space P] : Prop :=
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
    2*K.δ<k.uB ∧
    ∀ y∈NativeQRegionGeometryTargets.qCoordinateRegion C K hg hε hchart hlt,
      g ((D.chart q hq).χ y)=k.middle.hi₁ →
        k.uB≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y

#check @nativeQHiFaceSignTarget
#print nativeQHiFaceSignTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSignTargets
