import B2SSweptClearance
import NativeLoweringFlowTransport
import DifferentialGeometry.Topology.Morse.Rearrangement.Transversality

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

def endpointHalfBall (C : NativePair S) (x : W U)
    (hx : x ∈ ({C.p, C.q} : Finset (W U))) : Set (W U) :=
  (C.strip.chart x hx).χ '' {y | morseNorm 5 y ≤ (C.strip.chart x hx).r₀ / 2}

omit [T2Space P] in
theorem original_height_smooth_five (S : MorseState D) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I := nativeModel) fiveCoordinates).mpr S.smooth

/-- Only the strip and complete flow are replaced. -/
def localizedPair (C : NativePair S)
    (E : GradientLikeStrip fiveModel S.f C.a C.b {C.p,C.q})
    (F : RelativeGradientFlow E) : NativePair S :=
  { C with strip := E, flow := F }

/-- The localized strip has literal chart maps and new radii, with a complete
flow preserving oriented trajectories and the original crossing witnesses. -/
def OriginalTwoChartLocalization (X : OneCrossing C) (O : Set (W U))
    (bp bq : ℝ) : Prop :=
  let hp : C.p ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  ∃ (rp rq : ℝ) (hrp : 0 < rp) (hrq : 0 < rq)
    (hrp₀ : rp ≤ (C.strip.chart C.p hp).r₀) (hrq₀ : rq ≤ (C.strip.chart C.q hq).r₀),
    let E := shrink₂ (D := C.strip) (original_height_smooth_five S) hp hq C.distinct.symm
      hrp hrp₀ hrq hrq₀
    ∃ (F : RelativeGradientFlow E) (X' : OneCrossing (localizedPair C E F)),
      rp < bp ∧ rq < bq ∧
      (E.chart C.p hp).r₀ = rp ∧ (E.chart C.q hq).r₀ = rq ∧
      (∀ x hx, (E.chart x hx).χ = (C.strip.chart x hx).χ ∧
        (E.chart x hx).k = (C.strip.chart x hx).k) ∧
      E.closedSmallBall C.p hp ⊆ O ∧ E.closedSmallBall C.q hq ⊆ O ∧
      (∀ x, x ∉ endpointHalfBall C C.p hp → x ∉ endpointHalfBall C C.q hq →
        E.V x = C.strip.V x) ∧
      (∀ x, ∃ τ : ℝ → ℝ, StrictMono τ ∧ τ 0 = 0 ∧ Surjective τ ∧
        ∀ t, F.flow t x = C.flow.flow (τ t) x) ∧
      (∀ x, (fun t => F.flow t x) '' Ici 0 = (fun t => C.flow.flow t x) '' Ici 0 ∧
        (fun t => F.flow t x) '' Iic 0 = (fun t => C.flow.flow t x) '' Iic 0) ∧
      range X'.gamma = range X.gamma ∧ X'.gamma 0 = X.gamma 0 ∧
      X'.u = X.u ∧ X'.v = X.v ∧
      Nonempty (OriginalSweptRoom X' (C.b - C.a))

end Poincare4D.B2S
