import B2CZeroOneCompactOrbit
import B2CPreparedZeroOneR3b
import B2CActiveStripBandR3

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- Isolation leaves just the two original critical points in a working
window. Its selected two-arm pair lives in the native active field. -/
structure B2CIsolatedZeroOneWindowR3b (S : AdmissibleState A) where
  p : W U
  q : W U
  pcrit : p ∈ Crit S.val
  qcrit : q ∈ Crit S.val
  p_index : Index S.val p = 0
  q_index : Index S.val q = 1
  a : ℝ
  b : ℝ
  window : a < S.val.f p ∧ S.val.f p < S.val.f q ∧ S.val.f q < b
  strip : GradientLikeStrip fiveModel S.val.f a b {p,q}
  flow : RelativeGradientFlow strip
  active : B2CActiveStripBand A S.val strip
  critical_exact : ∀ x, S.val.f x ∈ Ioo a b →
    (IsCriticalPointAt nativeModel S.val.f x ↔ x = p ∨ x = q)
  ε : ℝ
  ε_pos : 0 < ε
  ε_model : 2*ε < strip.rm q (by simp)^2
  good : flow.nativeGoodPairAt ε p q (by simp) (by simp)

variable {S : AdmissibleState A}

def B2CIsolatedZeroOneWindowR3b.nativePairWithTube (I : B2CIsolatedZeroOneWindowR3b S)
    (K : Set (W U)) (hK : IsCompact K) (hRoom : K ⊆ originalCancellationRoom D) :
    NativePair S.val where
  p := I.p
  q := I.q
  distinct := fun h => (ne_of_lt I.window.2.1) (congrArg S.val.f h)
  pcrit := I.pcrit
  qcrit := I.qcrit
  adjacent := by rw [I.p_index,I.q_index]
  a := I.a
  b := I.b
  window := ⟨A.δ_pos.trans I.active.a_in,I.window.1,I.window.2.1,I.window.2.2,
    by linarith [A.δ_pos,I.active.b_in]⟩
  strip := I.strip
  flow := I.flow
  tube := K
  tube_compact := hK
  tube_in := fun y hy => ⟨(hRoom hy).1,fun hn => (hRoom hy).2 (subset_closure hn)⟩

end Poincare4D.B2S.StandaloneR3b
