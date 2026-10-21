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

def nativeRestrictionTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {a' b' : ℝ}, a≤a' → b'≤b →
    ∀ (crit' : Finset (CappedCylinder (U:Set P))) (hsub : ∀ r∈crit', r∈crit),
    (∀ r hr, r∉crit' → ∀ x∈(D.chart r hr).χ ''
      {z | morseNorm 5 z<(D.chart r hr).r₀}, g x∉Icc a' b') →
    ∀ (Rn R'n rmn : ∀ r∈crit', ℝ),
    (∀ r hr, 4*(D.chart r (hsub r hr)).r₀<Rn r hr ∧ Rn r hr≤(D.chart r (hsub r hr)).R) →
    (∀ r hr, Rn r hr<R'n r hr ∧ R'n r hr≤(D.chart r (hsub r hr)).R') →
    (∀ r hr, 2*(D.chart r (hsub r hr)).r₀<rmn r hr ∧ rmn r hr≤D.rm r (hsub r hr) ∧
      rmn r hr≤Rn r hr) →
    (∀ r hr, (D.chart r (hsub r hr)).χ '' Metric.ball 0 (R'n r hr)⊆g ⁻¹' Ioo a' b') →
    (∀ x, g x∈Icc a' b' → x∉crit' → x∉crit) →
    ∃ (D' : GradientLikeStrip fiveModel g a' b' crit') (F' : RelativeGradientFlow D'),
      (∀ r hr, (D'.chart r hr).χ=(D.chart r (hsub r hr)).χ ∧
        (D'.chart r hr).k=(D.chart r (hsub r hr)).k ∧
        (D'.chart r hr).r₀=(D.chart r (hsub r hr)).r₀ ∧
        (D'.chart r hr).R=Rn r hr ∧ (D'.chart r hr).R'=R'n r hr) ∧
      (∀ r hr, D'.rm r hr=rmn r hr) ∧ (∀ x, D'.V x=D.V x) ∧
      (∀ x t, F'.flow t x=F.flow t x)

#check @nativeRestrictionTarget
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
#check @Poincare4D.NativeRelativeCriticalSwap.toNativeField
#check @Poincare4D.NativeFlow.integralCurve_eq

end Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets
