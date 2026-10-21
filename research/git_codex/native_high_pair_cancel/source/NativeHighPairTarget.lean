import NativeNegativeDualFinal
import NativeOpenEndPair
import CancelOriginalOpenEndsCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHighPairTargets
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

/-- Output only: cancellation in the ORIGINAL numerical window and equality
on one genuinely open neighbourhood of the two literal physical end sets. -/
structure WindowResult (g h : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) : Prop where
  modified : ModifiedWithin g a b h
  strip : MorseStrip fiveModel h a b
  noCritical : ∀ x,h x∈Ioo a b→¬IsCriticalPointAt fiveModel h x
  openEnds : ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
    range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O

/-- Output only: exact native survivors, unchanged germs/indices, and
compact sublevels inherited from g, with no compact-sublevel premise for -g. -/
structure SurvivorResult (g h : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) : Prop where
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h
  critical : ∀ x,IsCriticalPointAt nativeModel h x ↔
    IsCriticalPointAt nativeModel g x ∧ g x∉Ioo a b
  germ : ∀ x,IsCriticalPointAt nativeModel h x→h=ᶠ[𝓝 x] g
  offClosedGerm : ∀ x,g x∉Icc a b→h=ᶠ[𝓝 x] g
  index : ∀ x,IsCriticalPointAt nativeModel h x→morseIndex nativeModel h x=morseIndex nativeModel g x
  sublevelContainment : ∀ c : ℝ,{x | h x≤c}⊆{x | g x≤max c b}
  sublevels : (∀ c : ℝ,IsCompact {x | g x≤c})→∀ c : ℝ,IsCompact {x | h x≤c}

/-- Raw checkpoint1. The high-pair geometric input is explicit on the
DETERMINISTIC reversed flow. No cone, RawCancelPair, new flow or success input. -/
def nativeHighPairCancelTarget [_instT2 : T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4)
    {ε : ℝ} (hε : 0<ε)
    (good : (reversedFlow hM D F).nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr,(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : -g p+2*ε< -g q),
    ∃ h : CappedCylinder (U:Set P)→ℝ,WindowResult g h a b

/-- Raw checkpoint2: same original inputs, exact surviving native data. -/
def nativeHighPairSurvivorTarget [_instT2 : T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4)
    {ε : ℝ} (hε : 0<ε)
    (good : (reversedFlow hM D F).nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr,(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : -g p+2*ε< -g q),
    ∃ h : CappedCylinder (U:Set P)→ℝ,WindowResult g h a b ∧ SurvivorResult g h a b

/-- Raw original-data Final. The existing literal record and the SAME f₀/f₁
are preserved, by internally shrinking the old open end neighbourhoods. -/
def nativeHighPairOriginalMorseTarget [_instT2 : T2Space P] : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁),
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4)
    {ε : ℝ} (hε : 0<ε)
    (good : (reversedFlow hM D F).nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr,(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : -g p+2*ε< -g q),
    ∃ h : CappedCylinder (U:Set P)→ℝ,WindowResult g h a b ∧ SurvivorResult g h a b ∧
      Nonempty (OriginalMorseData U h f₀ f₁)

#print nativeHighPairCancelTarget
#print nativeHighPairSurvivorTarget
#print nativeHighPairOriginalMorseTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeHighPairTargets
