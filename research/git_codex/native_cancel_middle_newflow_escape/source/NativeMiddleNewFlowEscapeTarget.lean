import NativeCancelFlowLaws

/-! Exact actual middle finite-exit target. No Good, compactness, derivative,
flow, uniqueness or desired-exit certificate is a raw input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

def nativeMiddleNewFlowEscapeTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt ⟨C,K⟩
    let M := k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁
    ∃Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀x, IsMIntegralCurve (fun t => Φ t x) k.field) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P) => Φ z.1 z.2) ∧
      ∀x∈M, ∃t : ℝ, 0≤t ∧ Φ t x∉M
#check @nativeMiddleNewFlowEscapeTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeTargets
