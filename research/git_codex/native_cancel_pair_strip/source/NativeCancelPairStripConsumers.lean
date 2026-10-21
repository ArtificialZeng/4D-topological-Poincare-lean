import NativeCancelPairStripFromBottom
import NativeCancelPairSubstrip

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripConsumers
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


theorem exact_raw_from_modification [T2Space P]
    (H : NativeCancelModificationTargets.nativeCancelModificationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q),
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
      (∀ x, g x∉Ioo a b → g' x=g x) ∧
      ∀ x, g' x∈Ioo a b → ¬ IsCriticalPointAt fiveModel g' x
 :=
  NativeCancelPairStripCore.nativeCancelPairStripTarget_of_modification H

theorem exact_raw_from_bottom [T2Space P]
    (H : NativeCancelModificationTargets.nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q),
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
      (∀ x, g x∉Ioo a b → g' x=g x) ∧
      ∀ x, g' x∈Ioo a b → ¬ IsCriticalPointAt fiveModel g' x
 :=
  NativeCancelPairStripFromBottom.nativeCancelPairStripTarget_of_bottom H

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripConsumers

