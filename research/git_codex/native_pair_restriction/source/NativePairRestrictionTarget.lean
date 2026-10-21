import NativeHighPairPreservation
import NativeCommonEpsilonBridge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativePairRestrictionTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Output only. No new field or complete flow: the ENTIRE old point flow,
selected full charts/rm, actual basins and good-pair propositions are retained. -/
structure RestrictionResult
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit)
    (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) (Fp : RelativeGradientFlow Dp) : Prop where
  strip : MorseStrip fiveModel g a₁ a₂
  field : Dp.V=D.V
  flow : Fp.flow=F.flow
  charts : ∀ r hr hrold,(Dp.chart r hr)=D.chart r hrold ∧ Dp.rm r hr=D.rm r hrold
  criticalFive : ∀ x,(g x∈Ioo a₁ a₂ ∧ IsCriticalPointAt fiveModel g x) ↔ x∈({p,q}:Finset _)
  criticalNative : ∀ x,(g x∈Ioo a₁ a₂ ∧ IsCriticalPointAt nativeModel g x) ↔ x∈({p,q}:Finset _)
  basin : ∀ r hr hrold,Fp.indexZeroBasin r hr=F.indexZeroBasin r hrold
  good : ∀ ε hp' hq',Fp.nativeGoodPairAt ε p q hp' hq' ↔ F.nativeGoodPairAt ε p q hp hq

/-- CP1/CP2 raw restriction target. Quantitative clearance is explicitly a
hypothesis; it is not inferred from adjacent values with fixed old radii. -/
def nativePairRestrictionTarget [_instT2 : T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hclear : ∀ r hr, r ≠ p → r ≠ q → Disjoint
      ((D.chart r hr).χ '' {y | morseNorm 5 y<(D.chart r hr).r₀}) (g ⁻¹' Icc a₁ a₂)),
    ∃ (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) (Fp : RelativeGradientFlow Dp),
      RestrictionResult D F hp hq Dp Fp

/-- Real cancellation from original MANY-critical data and old good pair.
No restricted RawCancelPair, cone, flow or open-neighbourhood success input. -/
def nativePairRestrictionCancelTarget [_instT2 : T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hclear : ∀ r hr, r ≠ p → r ≠ q → Disjoint
      ((D.chart r hr).χ '' {y | morseNorm 5 y<(D.chart r hr).r₀}) (g ⁻¹' Icc a₁ a₂)),
    ∀ {ε : ℝ} (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
      (hchart : ∀ r hr,r=p ∨ r=q→(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
      (gap : g p+2*ε<g q),
    ∃ h : CappedCylinder (U:Set P)→ℝ,WindowResult g h a₁ a₂ ∧ SurvivorResult g h a₁ a₂

/-- CP3 same original record and unchanged end functions. -/
def nativePairRestrictionOriginalTarget [_instT2 : T2Space P] : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁),
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hclear : ∀ r hr, r ≠ p → r ≠ q → Disjoint
      ((D.chart r hr).χ '' {y | morseNorm 5 y<(D.chart r hr).r₀}) (g ⁻¹' Icc a₁ a₂)),
    ∀ {ε : ℝ} (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
      (hchart : ∀ r hr,r=p ∨ r=q→(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
      (gap : g p+2*ε<g q),
    ∃ h : CappedCylinder (U:Set P)→ℝ,WindowResult g h a₁ a₂ ∧ SurvivorResult g h a₁ a₂ ∧
      Nonempty (OriginalMorseData U h f₀ f₁)

#print nativePairRestrictionTarget
#print nativePairRestrictionCancelTarget
#print nativePairRestrictionOriginalTarget
end Poincare4D.NativeRelativeCriticalSwap.NativePairRestrictionTargets
