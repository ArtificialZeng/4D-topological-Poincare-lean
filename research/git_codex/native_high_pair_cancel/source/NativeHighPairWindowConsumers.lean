import NativeHighPairCancel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHighPairWindowConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open NativeNegativeDualStrip NativeNegativeDualFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeHighPairTargets NativeHighPairCancel

/-- Exact frozen checkpoint1 consumer. -/
theorem exact_raw_window_target :
    nativeHighPairCancelTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeHighPairCancelTarget_holds

/-- Actual original inputs, original numerical window and literal physical
end predicates are all written out. No reversed success premise is consumed. -/
theorem expanded_original_window_consumer
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4)
    {ε : ℝ} (hε : 0<ε)
    (good : (reversedFlow hM D F).nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr,(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : -g p+2*ε< -g q) :
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b h ∧ MorseStrip fiveModel h a b ∧
      (∀ x,h x∈Ioo a b→¬IsCriticalPointAt fiveModel h x) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
        range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O := by
  obtain ⟨h,H⟩ := exact_raw_window_target hg hab hM D F hp hq hp5 hq4 hε good hchart gap
  exact ⟨h,H.modified,H.strip,H.noCritical,H.openEnds⟩

#print axioms exact_raw_window_target
#print axioms expanded_original_window_consumer
end Poincare4D.NativeRelativeCriticalSwap.NativeHighPairWindowConsumers
