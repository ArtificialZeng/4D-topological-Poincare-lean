import NativePairRestrictionCancel
import NativeNormalChartInterior
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateTargets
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

/-- The actual compact correction set, defined from ORIGINAL data only.
Other CENTRES avoid the cut; their closed small balls may meet it. -/
def correctionSet (D : GradientLikeStrip fiveModel g a b crit)
    (p q : CappedCylinder (U:Set P)) (a₁ a₂ : ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | g x∈Icc a₁ a₂ ∧ ∃ r, ∃ hr : r∈crit, r ≠ p ∧ r ≠ q ∧
    x∈(D.chart r hr).χ '' {y | morseNorm 5 y≤(D.chart r hr).r₀}}

def selectedClosed (D : GradientLikeStrip fiveModel g a b crit) (hp : p∈crit) (hq : q∈crit) :
    Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y≤D.rm p hp} ∪
    (D.chart q hq).χ '' {y | morseNorm 5 y≤D.rm q hq}

/-- OUTPUT only: true scalar normalization of the SAME old g-field, with
old selected full charts/radii, uniform bounds and actual interior support. -/
structure NormalizedPairResult (D : GradientLikeStrip fiveModel g a b crit)
    (hp : p∈crit) (hq : q∈crit) (lam : CappedCylinder (U:Set P)→ℝ) (B : ℝ)
    (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) : Prop where
  scalarSmooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ lam
  scalarNativeSmooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ lam
  bounds : ∀ x,1≤lam x ∧ lam x≤B
  nearSelected : ∀ x∈selectedClosed D hp hq,lam=ᶠ[𝓝 x] (fun _=>1)
  nearEnds : ∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)),lam=ᶠ[𝓝 x] (fun _=>1)
  compact : IsCompact (tsupport (fun x=>lam x-1))
  interior : ∀ x∈tsupport (fun x=>lam x-1),nativeModel.IsInteriorPoint x
  field : ∀ x,Dp.V x=lam x • D.V x
  nativeField : ∀ x,toNativeField Dp.V x=lam x • toNativeField D.V x
  charts : ∀ r hr hrold,(Dp.chart r hr)=D.chart r hrold ∧ Dp.rm r hr=D.rm r hrold
  strip : MorseStrip fiveModel g a₁ a₂

/-- TRUE CP1 raw target. No cutoff, successful normalized field or flow,
other-small-ball clearance, global sigma compactness, or Boundaryless W. -/
def nativeLocalRateNormalizationTarget [_instT2 : T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂),
    ∃ (lam : CappedCylinder (U:Set P)→ℝ) (B : ℝ)
      (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}),NormalizedPairResult D hp hq lam B Dp

#print nativeLocalRateNormalizationTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateTargets
