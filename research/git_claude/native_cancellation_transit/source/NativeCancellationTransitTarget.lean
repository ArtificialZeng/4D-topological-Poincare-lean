import NativeRestrictedGoodPair
import NativeIndexZeroFlowRay
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancellationTransitTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
/-- Specification only: actual geometric transit data, from the literal
isolated native pair, rather than a selected transit or radial certificate. -/
def nativeCancellationTransitTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ},
    0<ε → F.nativeGoodPairAt ε p q hp hq →
    (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) →
    g p+2*ε<g q →
    (∀ y, g y∈Icc (g p+ε) (g q-ε) → ∀ r hr,
      y∉(D.chart r hr).χ '' {z | morseNorm 5 z<(D.chart r hr).r₀}) →
    ∃ hk : (D.chart q hq).k=1, ∃ i : Fin 2,
      let z₀ := (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε i)
      let z₁ := (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε (i+1))
      ∃ (T : ℝ) (y₀ : Fin 5→ℝ) (T₁ : ℝ),
        T=g q-g p-2*ε ∧ 0<T ∧
        z₀∈F.indexZeroBasin p hp ∧ z₁∉F.indexZeroBasin p hp ∧
        g z₀=g q-ε ∧ g z₁=g q-ε ∧
        (∀ s∈Icc 0 T, g (F.flow s z₀)=g q-ε-s) ∧
        (D.chart p hp).χ y₀=F.flow T z₀ ∧
        morseNorm 5 y₀<D.rm p hp ∧ morseNorm 5 y₀^2=2*ε ∧ y₀≠0 ∧
        (∀ s : ℝ, T ≤ s → ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ F.flow s z₀ = (D.chart p hp).χ (l • y₀)) ∧
        0<T₁ ∧ g (F.flow T₁ z₁)=a ∧
        (∀ s∈Ico 0 T₁, a<g (F.flow s z₁)) ∧
        (∀ s t, F.flow s z₀≠F.flow t z₁)
end Poincare4D.NativeRelativeCriticalSwap.NativeCancellationTransitTargets
