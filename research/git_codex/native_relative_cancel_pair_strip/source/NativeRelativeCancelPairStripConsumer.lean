import NativeRelativeCancelPairStrip

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelPairStripConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeRelativeCancelPairStripTargets NativeRelativeCancelPairStrip
variable [T2Space P]

/-- Exact frozen raw proposition, with no additional successful input. -/
theorem exact_frozen_relative_pair_strip :
    nativeRelativeCancelPairStripTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeRelativeCancelPairStripTarget_holds

/-- Original quantified data fully expanded. End equalities include the
original heights lying inside the cancellation strip. -/
theorem expanded_original_relative_pair_strip :
∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (_hε : 0<ε) (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (_hlt : g p+2*ε<g q),
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
      (∀ x, g x∉Ioo a b → g' x=g x) ∧
      (∀ x, g' x∈Ioo a b → ¬ IsCriticalPointAt fiveModel g' x) ∧
      ∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)), g' x=g x := by
  exact nativeRelativeCancelPairStripTarget_holds

#print axioms exact_frozen_relative_pair_strip
#print axioms expanded_original_relative_pair_strip
end Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelPairStripConsumers
