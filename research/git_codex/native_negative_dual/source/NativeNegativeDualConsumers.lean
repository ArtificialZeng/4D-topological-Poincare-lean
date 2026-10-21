import NativeNegativeDualFinal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeNegativeDualTargets NativeNegativeDualCharts

open NativeNegativeDualChartCheckpoint NativeNegativeDualCoordinates

open NativeNegativeDualStrip
open NativeNegativeDualFlow

open NativeNegativeDualFinal

/-- A consumer of the exact frozen chart Prop, on the original native W. -/
theorem exact_raw_chart_target :
    nativeNegativeDualChartTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (crit:=crit) :=
  nativeNegativeDualChartTarget_holds

/-- A consumer of the exact frozen full-reversal Prop. -/
theorem exact_raw_negative_dual_target :
    nativeNegativeDualTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (crit:=crit) :=
  nativeNegativeDualTarget_holds

/-- Expanded raw consumer: SAME W, SAME crit, actual negative fields,
exact reversed time, actual index/radii/carriers, and every flow law exposed.
No reversed-data success certificate is among its inputs. -/
theorem expanded_raw_negative_dual_consumer
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D) :
    ∃ (Drev : GradientLikeStrip fiveModel (fun x=>-g x) (-b) (-a) crit)
      (Frev : RelativeGradientFlow Drev),
      MorseStrip fiveModel (fun x=>-g x) (-b) (-a) ∧
      (∀ x,Drev.V x= -D.V x) ∧
      (∀ x,toNativeField Drev.V x= -toNativeField D.V x) ∧
      (∀ t x,Frev.flow t x=F.flow (-t) x) ∧
      (∀ p hp,(Drev.chart p hp).k=5-(D.chart p hp).k ∧
        (Drev.chart p hp).R=(D.chart p hp).R ∧
        (Drev.chart p hp).R'=(D.chart p hp).R' ∧
        (Drev.chart p hp).r₀=(D.chart p hp).r₀ ∧ Drev.rm p hp=D.rm p hp ∧
        (∀ y,(Drev.chart p hp).χ y=(D.chart p hp).χ (reverseCoords y)) ∧
        (∀ x,(Drev.chart p hp).χ.symm x=reverseCoords ((D.chart p hp).χ.symm x)) ∧
        (∀ r : ℝ,(Drev.chart p hp).χ '' Metric.ball 0 r=(D.chart p hp).χ '' Metric.ball 0 r) ∧
        (∀ r : ℝ,(Drev.chart p hp).χ '' {y | morseNorm 5 y≤r}=(D.chart p hp).χ '' {y | morseNorm 5 y≤r})) ∧
      (∀ x,Frev.flow 0 x=x) ∧
      (∀ x,IsMIntegralCurve (fun t=>Frev.flow t x) Drev.V) ∧
      (∀ x,IsMIntegralCurve (fun t=>Frev.flow t x) (toNativeField Drev.V)) ∧
      (∀ x s t,Frev.flow t (Frev.flow s x)=Frev.flow (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P)=>Frev.flow z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P)=>Frev.flow z.1 z.2) ∧
      (∀ x t,(Frev.flow t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Frev.flow t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) ∧
      (∀ x t,Frev.flow t x∈tsupport (toNativeField Drev.V) ↔ x∈tsupport (toNativeField Drev.V)) ∧
      (∀ x,x∉tsupport (toNativeField Drev.V)→∀ t,Frev.flow t x=x) := by
  obtain ⟨Drev,Frev,hMrev,hV,hNV,hflow,hcharts,hends⟩ :=
    exact_raw_negative_dual_target hg hab hM D F
  exact ⟨Drev,Frev,hMrev,hV,hNV,hflow,hcharts,Frev.initial,Frev.integral,
    Frev.native_integral,Frev.add,Frev.smooth,Frev.native_smooth,hends,
    Frev.support,Frev.stationary⟩

/-- For an ALREADY GIVEN pair of old index 5 and 4, the actual reversed
strip has indices 0 and 1 with the same reversed flow. This selects no pair
and asserts no cancellation geometry. -/
theorem given_high_pair_indices_and_flow
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (p : CappedCylinder (U:Set P)) (hp : p∈crit)
    (q : CappedCylinder (U:Set P)) (hq : q∈crit)
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4) :
    ∃ (Drev : GradientLikeStrip fiveModel (fun x=>-g x) (-b) (-a) crit)
      (Frev : RelativeGradientFlow Drev),
      (Drev.chart p hp).k=0 ∧ (Drev.chart q hq).k=1 ∧
      ∀ t x,Frev.flow t x=F.flow (-t) x := by
  obtain ⟨Drev,Frev,_,_,_,hflow,hcharts,_⟩ :=
    exact_raw_negative_dual_target hg hab hM D F
  refine ⟨Drev,Frev,?_,?_,hflow⟩
  · rw [(hcharts p hp).1,hp5]
  · rw [(hcharts q hq).1,hq4]

#print axioms exact_raw_chart_target
#print axioms exact_raw_negative_dual_target
#print axioms expanded_raw_negative_dual_consumer
#print axioms given_high_pair_indices_and_flow
end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualConsumers
