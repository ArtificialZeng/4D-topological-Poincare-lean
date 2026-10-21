import NativePAngularControl
import NativePChartFlowRates

/-! OPEN exact pointwise p-radial Lyapunov producer. The same original W,
C/K and already proved Good are explicit; the sign and its zero set are
outputs, and the origin is retained. No main proof is supplied here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PRadialSignTargets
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

/-- Native reference CancelFlow.lean:1641--1695, with the actual p velocity.
The radius and existing angular controls are produced internally. -/
def nativePRadialSignTarget [_instT2 : T2Space P] : Prop :=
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
    ∃ ρs : ℝ, C.data.ρA≤ρs ∧ ρs<C.data.ρB ∧
      (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs →
        9/10≤CancelModel.ψp C.data.ρA C.data.ρB y) ∧
      ∀ y : Fin 5→ℝ,
        (morseNorm 5 y≤ρs ∨
          (ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
            K.τ^2/4≤CancelModel.axialDefect C.e₁ y)) →
        PAngularControlTargets.pReversalWeight k y≤1/10 ∧
        NativePChartRadialDefect.radialDefectRate C.e₁ y
          (PChartFlowRates.actualPVelocity k y)≤0 ∧
        (NativePChartRadialDefect.radialDefectRate C.e₁ y
          (PChartFlowRates.actualPVelocity k y)=0 →
          NativePChartRadialDefect.radialDefect C.e₁ y=0)

#check @nativePRadialSignTarget
#print nativePRadialSignTarget
end Poincare4D.NativeRelativeCriticalSwap.PRadialSignTargets
