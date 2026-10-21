import NativeHighPairTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel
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

open NativeHighPairTargets NativeFiniteDisjointCancelTargets

variable {p q : CappedCylinder (U:Set P)}
  (hM : MorseStrip fiveModel g a b)
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  {ε : ℝ} (hε : 0<ε)
  (good : (reversedFlow hM D F).nativeGoodPairAt ε p q hp hq)
  (hchart : ∀ r hr,(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (gap : -g p+2*ε< -g q)

/-- Actual raw cancellation pair, internally assembled on the deterministic
negative-height strip/flow. The old numerical radii are used definitionally. -/
def dualRawCancelPair : RawCancelPair (U:=U) (fun x=>-g x) (-b) (-a) where
  p := p
  q := q
  D := reversedStrip hM D
  F := reversedFlow hM D F
  hp := hp
  hq := hq
  ε := ε
  hε := hε
  good := good
  chart := hchart
  gap := gap

/-- The actual internally assembled pair has the required dual 0/1 indices;
there is no independent existential choice of reversed charts or flow. -/
theorem dualRawCancelPair_indices
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4) :
    let data := dualRawCancelPair hM D F hp hq hε good hchart gap
    (data.D.chart data.p data.hp).k=0 ∧ (data.D.chart data.q data.hq).k=1 := by
  constructor
  · change 5-(D.chart p hp).k=0
    rw [hp5]
  · change 5-(D.chart q hq).k=1
    rw [hq4]

/-- Checkpoint1: actual high-pair cancellation, returned to the ORIGINAL g
and ORIGINAL window, retaining an open neighbourhood of BOTH physical ends. -/
theorem nativeHighPairCancelTarget_holds :
    nativeHighPairCancelTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro hg hab hM p q D F hp hq hp5 hq4 ε hε good hchart gap
  let data := dualRawCancelPair hM D F hp hq hε good hchart gap
  have indices := dualRawCancelPair_indices hM D F hp hq hε good hchart gap hp5 hq4
  obtain ⟨k,hm,hs,hn,O,hO,hends,heq⟩ :=
    NativeOpenEndPair.nativeOpenEndPairTarget_holds (-b) (-a) data hg.neg
  refine ⟨(fun x=>-k x),?_,?_,?_,?_⟩
  · have hneg := Poincare4D.NativeNegativeDualReference.ModifiedWithin.neg hm
    simpa only [neg_neg] using hneg
  · have hneg := Poincare4D.NativeNegativeDualReference.MorseStrip.neg hs
    simpa only [neg_neg] using hneg
  · intro x hx hc
    have hkx : k x∈Ioo (-b) (-a) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    exact hn x hkx ((Poincare4D.NativeNegativeDualReference.NegDual.isCriticalPointAt_neg_iff fiveModel k x).mp hc)
  · refine ⟨O,hO,hends,?_⟩
    intro x hx
    change -k x=g x
    rw [heq hx,neg_neg]

#print axioms nativeHighPairCancelTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel
