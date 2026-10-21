import NativePChartFlowRates
import NativeGoodCancelConsts
import NativePBallNonzero

/-! OPEN raw same-field positive-axis producer. The radial-defect zero set
retains the origin. No positive velocity, zero-Z or Boundaryless input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePAxisPositiveVelocityTargets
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

/-- Native reference CancelFlow1697--1774 with the genuine R=0 antecedent.
The origin is included, and actualPVelocity is the same S's p-pullback. -/
def nativePAxisPositiveVelocityTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ y : Fin 5→ℝ, morseNorm 5 y≤C.data.ρB →
      NativePChartRadialDefect.radialDefect C.e₁ y=0 →
      0<CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity k y)

#check @nativePAxisPositiveVelocityTarget
#print nativePAxisPositiveVelocityTarget
end Poincare4D.NativeRelativeCriticalSwap.NativePAxisPositiveVelocityTargets
