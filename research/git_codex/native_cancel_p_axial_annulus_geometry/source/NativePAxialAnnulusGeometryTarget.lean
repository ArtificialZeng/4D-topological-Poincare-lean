import NativePRadialSign
import NativeQPositiveCoefficient

/-! Literal actual counterpart of CancelFlow1367--1420 and1989--2023.
The sphere radius is universally quantified with its already-produced
cutoff control, so the SAME witness from p-inner-angular exit can be used. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry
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

/-- No Good, successful tube, beta, orientation or dot-sign certificate.
The last component accepts ANY radius with the genuine existing cutoff
bound, allowing direct use of the SAME p-inner-angular-exit radius. -/
def nativePAxialAnnulusGeometryTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ y : Fin 5→ℝ, C.data.ρA≤morseNorm 5 y →
      CancelModel.axialDefect C.e₁ y≤K.τ^2/4 →
      0<CancelModel.axial C.e₁ y ∧
      (1-K.τ^2/4)*morseNorm 5 y≤CancelModel.axial C.e₁ y ∧
      (1-K.τ^2/4)^2*morseNorm 5 y^2≤CancelModel.axial C.e₁ y^2 ∧
      CancelModel.perpSq C.e₁ y≤morseNorm 5 y^2*(2*(K.τ^2/4))) ∧
    (∀ y : Fin 5→ℝ, C.data.ρA≤morseNorm 5 y → morseNorm 5 y≤C.data.ρB →
      CancelModel.axialDefect C.e₁ y≤K.τ^2/4 →
      CancelModel.βp K.δ K.τ C.e₁ y=1 ∧
      (D.chart p hp).χ y∈k.middle.orientedTube ∧
      ‖k.middle.ζ ((D.chart p hp).χ y)‖<K.δ') ∧
    (∀ ρs : ℝ, C.data.ρA≤ρs → ρs<C.data.ρB →
      (∀ z : Fin 5→ℝ, morseNorm 5 z≤ρs →
        9/10≤CancelModel.ψp C.data.ρA C.data.ρB z) →
      ∀ y : Fin 5→ℝ, morseNorm 5 y=ρs →
        CancelModel.axialDefect C.e₁ y≤K.τ^2/4 →
        0<CancelModel.dot y (PChartFlowRates.actualPVelocity k y))

#check @nativePAxialAnnulusGeometryTarget
#print nativePAxialAnnulusGeometryTarget
end Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry
