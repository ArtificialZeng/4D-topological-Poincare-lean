import NativeSingleTargetRaising

/-! Actual native basin and asymmetric arm-witness comparison after restricting
both the height window and the finite critical set. The original and restricted
model radii may differ. Basin equality is derived from genuine index-zero
uniform attraction; it is not an input certificate. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.RestrictedGoodPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open SingleTargetLowering SingleTargetRaising
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g g' : CappedCylinder (U:Set P)→ℝ}
  {a b a' b' : ℝ} {crit crit' : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Reducing the index-zero model radius while retaining the same actual
chart and complete flow does not change the actual forward basin. -/
theorem indexZeroBasin_eq_of_same_flow
    {D : GradientLikeStrip fiveModel g a b crit}
    {D' : GradientLikeStrip fiveModel g' a' b' crit'}
    (F : RelativeGradientFlow D) (F' : RelativeGradientFlow D')
    (hflow : ∀ x t, F'.flow t x=F.flow t x)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) (hp' : p∈crit')
    (hk : (D.chart p hp).k=0)
    (hχ : (D'.chart p hp').χ=(D.chart p hp).χ)
    (hrm : D'.rm p hp'≤D.rm p hp) :
    F'.indexZeroBasin p hp'=F.indexZeroBasin p hp := by
  have hsmall := native_indexZeroBasin_eq_smaller_radius F hp hk (D'.rm_pos p hp') hrm
  rw [hsmall]
  ext x
  simp only [RelativeGradientFlow.indexZeroBasin, hχ, hflow, mem_ofPred_eq]

/-- The SAME actual two-arm witness survives a smaller window and critical
set, even if the index-zero normal radius decreases. This supplies the final
restriction consumer without assuming equality of the basins. -/
theorem nativeGoodPairAt_of_same_flow
    {D : GradientLikeStrip fiveModel g a b crit}
    {D' : GradientLikeStrip fiveModel g' a' b' crit'}
    (F : RelativeGradientFlow D) (F' : RelativeGradientFlow D')
    (hflow : ∀ x t, F'.flow t x=F.flow t x)
    {p q : CappedCylinder (U:Set P)}
    (hp : p∈crit) (hq : q∈crit) (hp' : p∈crit') (hq' : q∈crit')
    (hχp : (D'.chart p hp').χ=(D.chart p hp).χ)
    (hχq : (D'.chart q hq').χ=(D.chart q hq).χ)
    (hkp : (D'.chart p hp').k=(D.chart p hp).k)
    (hkq : (D'.chart q hq').k=(D.chart q hq).k)
    (hrm : D'.rm p hp'≤D.rm p hp) {ε : ℝ}
    (hgood : F.nativeGoodPairAt ε p q hp hq) :
    F'.nativeGoodPairAt ε p q hp' hq' := by
  obtain ⟨hk0,hk1,i,hin,hout⟩ := hgood
  have hbasin := indexZeroBasin_eq_of_same_flow F F' hflow hp hp' hk0 hχp hrm
  refine ⟨hkp.trans hk0,hkq.trans hk1,i,?_,?_⟩
  · rw [native_armPt_eq_ite,hχq,←native_armPt_eq_ite (D.chart q hq) hk1,hbasin]
    exact hin
  · rw [native_armPt_eq_ite,hχq,←native_armPt_eq_ite (D.chart q hq) hk1,hbasin]
    exact hout

end Poincare4D.NativeRelativeCriticalSwap.RestrictedGoodPair
