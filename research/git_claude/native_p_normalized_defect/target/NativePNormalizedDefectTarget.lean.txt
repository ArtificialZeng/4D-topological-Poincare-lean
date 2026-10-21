import NativePRadialSign
import NativePChartFlowRates

/-! OPEN exact pointwise p-radial Lyapunov producer. The same original W,
C/K and already proved Good are explicit; the sign and its zero set are
outputs, and the origin is retained. No main proof is supplied here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PNormalizedDefectTargets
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

/-! Exact reference normalized axial-defect derivative sign and full zero decomposition. No Good/rate/sign certificates. Nonzero coordinate is required only because normalized axialDefect is not differentiable at zero. -/
def nativePNormalizedDefectTarget [_instT2 : T2Space P] : Prop :=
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
    (∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε → y≠0 →
      let rate := CancelModel.axialDefectDeriv C.e₁ y (PChartFlowRates.actualPVelocity k y)
      let transverseWeight := if (D.chart p hp).χ y∈k.middle.orientedTube then
        k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y) else 0
      rate≤0 ∧ (rate=0 →
        (CancelModel.βp K.δ K.τ C.e₁ y*CancelModel.ψp C.data.ρA C.data.ρB y=0 ∨
          CancelModel.perpSq C.e₁ y=0) ∧
        (transverseWeight=0 ∨
          ((D.chart p hp).χ y∈k.middle.orientedTube ∧ k.middle.ζ ((D.chart p hp).χ y)=0)))) ∧
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t => Φ t z) k.field) →
      ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
        Φ s x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} →
        let y := fun t => (D.chart p hp).χ.symm (Φ t x)
        y s≠0 →
        HasDerivAt (fun t => CancelModel.axialDefect C.e₁ (y t))
          (CancelModel.axialDefectDeriv C.e₁ (y s) (PChartFlowRates.actualPVelocity k (y s))) s

#check @nativePNormalizedDefectTarget
#print nativePNormalizedDefectTarget
end Poincare4D.NativeRelativeCriticalSwap.PNormalizedDefectTargets
