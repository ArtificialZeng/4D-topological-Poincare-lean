import NativeLocalRateField
import NativePositiveTimeChange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateFlowTargets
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

open NativeLocalRateTargets

/-- CP2 OUTPUT only: actual full new native/five flow, unbounded positive
oriented time change, literal old end trajectories, and original basin/capture/good-pair data. -/
structure NormalizedFlowResult (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (lam : CappedCylinder (U:Set P)→ℝ) (B : ℝ)
    (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) (Fp : RelativeGradientFlow Dp) : Prop where
  normalized : NormalizedPairResult D hp hq lam B Dp
  reparam : ∀ x,∃ tau : ℝ ≃o ℝ,tau 0=0 ∧ Tendsto tau atTop atTop ∧
    ∀ t,Fp.flow t x=F.flow (tau t) x
  endsEqual : ∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)),∀ t,Fp.flow t x=F.flow t x
  forwardHitting : ∀ x (S : Set (CappedCylinder (U:Set P))),
    (∃ t,0≤t ∧ Fp.flow t x∈S) ↔ ∃ t,0≤t ∧ F.flow t x∈S
  hitting : ∀ x (S : Set (CappedCylinder (U:Set P))),
    (∃ t,Fp.flow t x∈S) ↔ ∃ t,F.flow t x∈S
  basin : ∀ r hr hrold,Fp.indexZeroBasin r hr=F.indexZeroBasin r hrold
  captured : ∀ r hr hrold,Fp.nativeCaptured r hr=F.nativeCaptured r hrold
  good : ∀ eps hp' hq',Fp.nativeGoodPairAt eps p q hp' hq' ↔ F.nativeGoodPairAt eps p q hp hq

/-- TRUE CP2: no new-flow success certificate is a raw premise. -/
def nativeLocalRateFlowTarget [_instT2 : T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂),
    ∃ (lam : CappedCylinder (U:Set P)→ℝ) (B : ℝ)
      (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) (Fp : RelativeGradientFlow Dp),
      NormalizedFlowResult D F hp hq lam B Dp Fp

/-- TRUE CP3: old many-critical good pair and CENTRE exclusion yield actual
cancellation and the same original end functions, without old-ball clearance. -/
def nativeLocalRateCancelOriginalTarget [_instT2 : T2Space P] : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁),
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂),
    ∀ {eps : ℝ} (heps : 0<eps) (good : F.nativeGoodPairAt eps p q hp hq)
      (hchart : ∀ r hr,r=p ∨ r=q→(D.chart r hr).r₀^2<2*eps ∧ 8*eps<D.rm r hr^2)
      (gap : g p+2*eps<g q),
    ∃ h : CappedCylinder (U:Set P)→ℝ,WindowResult g h a₁ a₂ ∧ SurvivorResult g h a₁ a₂ ∧
      Nonempty (OriginalMorseData U h f₀ f₁)

#print nativeLocalRateFlowTarget
#print nativeLocalRateCancelOriginalTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateFlowTargets
