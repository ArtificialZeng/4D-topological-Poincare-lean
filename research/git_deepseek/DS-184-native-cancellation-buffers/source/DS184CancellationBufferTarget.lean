import NativeRestrictedGoodPair
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancellationBufferTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
/-- Specification only: explicit cancellation scales, actual regular tube,
and whole closed-model-ball cut margin; no chosen successful buffers input. -/
def nativeCancellationBufferTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ},
    0<ε → (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) → g p+2*ε<g q →
    let rp := (D.chart p hp).r₀
    let rq := (D.chart q hq).r₀
    let ε₁ := (rp^2/2+ε)/2
    let ε₂ := (rq^2/2+ε)/2
    let c₁ := g p+ε₁
    let c₂ := g q-ε₂
    let η := min (ε₁-rp^2/2) (ε₂-rq^2/2)/2
    let ρa := (2*rp+Real.sqrt (2*ε₁))/3
    let ρb := (rp+2*Real.sqrt (2*ε₁))/3
    let ua := (2*rq+Real.sqrt (2*ε₂))/3
    let ub := (rq+2*Real.sqrt (2*ε₂))/3
    let m := 2/rp+2/rq+1
    (rp^2/2<ε₁ ∧ ε₁<ε ∧ 0<ε₁) ∧ (rq^2/2<ε₂ ∧ ε₂<ε ∧ 0<ε₂) ∧
    c₁<c₂ ∧ 0<η ∧ η<ε₁-rp^2/2 ∧ η<ε₂-rq^2/2 ∧
    g p+rp^2/2<c₁-η ∧ c₂+η<g q-rq^2/2 ∧ a<c₁-η ∧ c₂+η<b ∧
    (rp<ρa ∧ ρa<ρb ∧ ρb<Real.sqrt (2*ε₁) ∧ ρb<D.rm p hp/2 ∧ 0<ρa) ∧
    (rq<ua ∧ ua<ub ∧ ub<Real.sqrt (2*ε₂) ∧ ub<D.rm q hq/2 ∧ 0<ua) ∧
    2/rp<m ∧ 2/rq<m ∧ 0<m ∧
    (∀ y : Fin 5→ℝ, rp/2≤morseNorm 5 y → ModelField.theta rp y*morseNorm 5 y<m) ∧
    (∀ y : Fin 5→ℝ, rq/2≤morseNorm 5 y → ModelField.theta rq y*morseNorm 5 y<m) ∧
    (∀ y, g y∈Icc (c₁-η) (c₂+η) → ∀ r hr,
      y∉(D.chart r hr).χ '' {z | morseNorm 5 z≤(D.chart r hr).r₀}) ∧
    {x | g x∈Icc (c₁-η) (c₂+η)} ⊆ F.regularFlowDomain c₂ ∧
    ∃ η₀ : ℝ, 0<η₀ ∧ ∀ r hr,
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z≤(D.chart r hr).R},
        a+η₀<g x ∧ g x<b-η₀
end Poincare4D.NativeRelativeCriticalSwap.CancellationBufferTargets
