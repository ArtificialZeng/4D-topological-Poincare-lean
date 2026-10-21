import NativeRelativeGradientFlow

/-! Exact target specification only: these definitions declare propositions,
not proofs, axioms, or successful output certificates. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets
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

def nativeValueLevelsTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b crit),
    (∀ r hr s hs, (D.chart r hr).k<(D.chart s hs).k → g r<g s) →
    ∀ {G : ℝ}, 0<G →
    (∀ r∈crit, ∀ s∈crit, g r<g s → g r+16*G<g s) →
    (∀ r∈crit, a+16*G<g r ∧ g r+16*G<b) →
    ∀ {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit),
    (D.chart p hp).k=0 → (D.chart q hq).k=1 →
    ∃ v₀ u₁ w₂ : ℝ,
      (∀ r hr, (D.chart r hr).k=0 → g r≤v₀) ∧ a+16*G<v₀ ∧
      (∀ r hr, 1≤(D.chart r hr).k → v₀+16*G<g r) ∧
      (∀ r hr, 1≤(D.chart r hr).k → u₁≤g r) ∧ v₀+16*G<u₁ ∧ u₁≤g q ∧
      (∀ r hr, 2≤(D.chart r hr).k → w₂≤g r) ∧
      (∀ r hr, (D.chart r hr).k≤1 → g r+16*G<w₂) ∧ w₂≤b

def nativeLoweringBandTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b crit) {G ε v₀ w₂ : ℝ}, 0<G → 0<ε → 24*ε<G →
    (∀ r hr, (D.chart r hr).R^2≤G) → a+16*G<v₀ → w₂≤b →
    (∀ r hr, (D.chart r hr).k=0 → g r≤v₀) →
    (∀ r hr, 1≤(D.chart r hr).k → v₀+16*G<g r) →
    (∀ r hr, 2≤(D.chart r hr).k → w₂≤g r) →
    (∀ r hr, (D.chart r hr).k≤1 → g r+16*G<w₂) →
    ∀ {q : CappedCylinder (U:Set P)} (hq : q∈crit), (D.chart q hq).k=1 →
    let a₂ := v₀+G
    let b₂ := w₂-G
    let a₃ := v₀+5*G/4
    let b₃ := w₂-5*G/4
    let y₂ := v₀+8*G
    let c := v₀+2*G
    a≤a₂ ∧ b₂≤b ∧ (a₂<a₃ ∧ b₃<b₂) ∧
      (∀ r hr, g r∈Ioo a₂ b₂ → (D.chart r hr).k=1) ∧
      (∀ r hr, g r∉Ioo a₂ b₂ →
        g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2) ∧
      g q∈Ioo a₂ b₂ ∧ (a₃+ε<y₂ ∧ y₂<g q) ∧ g q+ε<b₃ ∧
      c∈Ioo a₂ b₂ ∧ (∀ r∈crit, g r∈Ioo a₂ b₂ → c<g r-ε)

def nativePostLoweringZeroBandTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b crit) {G v₀ : ℝ}, 0<G → v₀+16*G<b →
    (∀ r hr, (D.chart r hr).R^2≤G) →
    (∀ r hr, (D.chart r hr).k=0 → a+16*G<g r ∧ g r≤v₀) →
    (∀ r hr, 1≤(D.chart r hr).k → v₀+8*G≤g r) →
    ∀ {p : CappedCylinder (U:Set P)} (hp : p∈crit), (D.chart p hp).k=0 →
    let a₁ := a+G
    let b₁ := v₀+6*G
    let a₃ := a+2*G
    let b₃ := v₀+11*G/2
    let y₁ := v₀+4*G
    a≤a₁ ∧ b₁≤b ∧ (a₁<a₃ ∧ b₃<b₁) ∧
      (∀ r hr, g r∈Ioo a₁ b₁ → (D.chart r hr).k=0) ∧
      (∀ r hr, g r∉Ioo a₁ b₁ →
        g r+(D.chart r hr).R^2/2<a₁ ∨ b₁<g r-(D.chart r hr).R^2/2) ∧
      g p∈Ioo a₁ b₁ ∧ g p<y₁ ∧
      (a₃<g p-D.rm p hp^2/2 ∧ y₁+D.rm p hp^2/2<b₃)

#check @nativeValueLevelsTarget
#check @nativeLoweringBandTarget
#check @nativePostLoweringZeroBandTarget
#check Finset.exists_max_image
#check Finset.exists_min_image

end Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets
