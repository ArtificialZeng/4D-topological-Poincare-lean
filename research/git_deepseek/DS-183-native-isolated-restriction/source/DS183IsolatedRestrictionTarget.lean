import NativeRestrictedGoodPair
import NativeStripRestriction
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
/-- Specification only: quantitative moved-pair DATA to an actual restricted
native strip with exactly these two critical points, retaining the real flow. -/
def nativeIsolatedRestrictionTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D),
    (∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x) →
    ∀ {G ε v₀ : ℝ}, 0<G → 0<ε → 24*ε<G → a+16*G<v₀ → v₀+16*G<b →
    (∀ r hr, (D.chart r hr).R^2≤G ∧ (D.chart r hr).r₀^2/2<ε) →
    ∀ {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit),
    F.nativeGoodPairAt ε p q hp hq → g p=v₀+4*G → g q=v₀+8*G →
    (∀ r hr, r≠p → (D.chart r hr).k=0 → g r≤v₀) →
    (∀ r hr, r≠q → 1≤(D.chart r hr).k → v₀+16*G<g r) →
    (∀ r hr, r=p ∨ r=q → 48*(D.chart r hr).r₀<(D.chart r hr).R ∧
      1152*ε<(D.chart r hr).R^2 ∧ (D.chart r hr).R/2≤D.rm r hr) →
    ∃ (D' : GradientLikeStrip fiveModel g (v₀+2*G) (v₀+10*G) {p,q})
      (F' : RelativeGradientFlow D'),
      a<v₀+2*G ∧ v₀+2*G<g p ∧ g p<g q ∧ g q<v₀+10*G ∧ v₀+10*G<b ∧
      (∀ x, g x=v₀+2*G ∨ g x=v₀+10*G → ¬IsCriticalPointAt nativeModel g x) ∧
      (∀ x, x∈({p,q}:Finset (CappedCylinder (U:Set P))) ↔
        g x∈Ioo (v₀+2*G) (v₀+10*G) ∧ IsCriticalPointAt nativeModel g x) ∧
      F'.nativeGoodPairAt ε p q (by simp) (by simp) ∧
      (∀ r hr, (D'.chart r hr).r₀^2<2*ε ∧ 8*ε<D'.rm r hr^2) ∧
      g p+2*ε<g q ∧
      (∀ y, g y∈Icc (g p+ε) (g q-ε) → ∀ r hr,
        y∉(D'.chart r hr).χ '' {z | morseNorm 5 z<(D'.chart r hr).r₀}) ∧
      (∀ x, D'.V x=D.V x) ∧ (∀ x t, F'.flow t x=F.flow t x) ∧
      (D'.chart p (by simp)).χ=(D.chart p hp).χ ∧
      (D'.chart q (by simp)).χ=(D.chart q hq).χ
end Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets
