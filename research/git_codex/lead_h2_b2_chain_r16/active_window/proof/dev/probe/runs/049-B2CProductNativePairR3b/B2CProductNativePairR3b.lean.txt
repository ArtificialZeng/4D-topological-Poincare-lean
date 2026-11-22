import B2CProductStripChartsR3b
import B2CStripFormulaR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductBornStateR3b
variable (B : B2CProductBornStateR3b)

abbrev ProductBornStrip := GradientLikeStrip fiveModel B.T.val.f
  productBirthOuterA productBirthOuterB B.critPair

/-- Keep the exact strip and full flow. The compact tube is the whole
closed working band on the compact product, which lies in the room. -/
def nativePair (G : B.ProductBornStrip) (F : RelativeGradientFlow G) : NativePair B.T.val where
  p := B.p
  q := B.q
  distinct := B.distinct_pq
  pcrit := B.critical_p
  qcrit := B.critical_q
  adjacent := by rw [B.p_index,B.q_index]
  a := productBirthOuterA
  b := productBirthOuterB
  window := ⟨by norm_num,B.p_in_band.1,B.pq_height,B.q_in_band.2,by norm_num⟩
  strip := by simpa only [ProductBornStrip,critPair,b2cPairFinsetR3b] using G
  flow := F
  tube := B.T.val.f ⁻¹' Icc productBirthOuterA productBirthOuterB
  tube_compact := productTriadR2.compact.of_isClosed_subset
    (isClosed_Icc.preimage B.T.val.smooth.continuous) (subset_univ _)
  tube_in := fun _ h =>
    ⟨(B.band_room h).1, fun hn => (B.band_room h).2 (subset_closure hn)⟩

theorem active_pair_strip (G : B.ProductBornStrip) (F : RelativeGradientFlow G) :
    B2CActiveStripBand compactProductA3b B.T.val (B.nativePair G F).strip := by
  refine ⟨by change (1/8 : ℝ) < 1/4; norm_num,
    by change (3/4 : ℝ) < 1-1/8; norm_num,?_,?_⟩
  · intro x hx hf
    exact ((B.band_room hf).2 hx.1).elim
  · intro x hx
    have hK : IsClosed (B.T.val.f ⁻¹' Icc productBirthOuterA productBirthOuterB) :=
      isClosed_Icc.preimage B.T.val.smooth.continuous
    exact B.band_room (closure_minimal (fun _ h => h.1) hK hx)

private theorem pair_transport {crit : Finset ProductNativeR3b}
    (hcrit : crit = B.critPair)
    (D : GradientLikeStrip fiveModel B.T.val.f productBirthOuterA productBirthOuterB crit)
    (F : RelativeGradientFlow D) :
    ∃ C : NativePair B.T.val, C.p = B.p ∧ C.q = B.q ∧
      B2CActiveStripBand compactProductA3b B.T.val C.strip := by
  subst crit
  exact ⟨B.nativePair D F,rfl,rfl,B.active_pair_strip D F⟩

theorem exists_active_native_pair :
    ∃ C : NativePair B.T.val, C.p = B.p ∧ C.q = B.q ∧
      B2CActiveStripBand compactProductA3b B.T.val C.strip := by
  obtain ⟨P⟩ := exists_aligned_birth_chartR3b B false
  obtain ⟨Q⟩ := exists_aligned_birth_chartR3b B true
  obtain ⟨G,hcrit,hchart⟩ := B.chart_backgroundR3b P Q
  obtain ⟨D,_,htan,_,_⟩ := b2c_relative_gradient_strip_formulaR3b B.T.val.smooth G
  obtain ⟨F⟩ := exists_relative_gradient_flow D htan
  exact B.pair_transport hcrit D F

end B2CProductBornStateR3b

theorem exists_product_active_native_pairR3b :
    ∃ (S : AdmissibleState compactProductA3b) (C : NativePair S.val),
      B2CActiveStripBand compactProductA3b S.val C.strip ∧ Crit S.val = {C.p,C.q} := by
  obtain ⟨B⟩ := exists_product_born_stateR3b
  obtain ⟨C,hp,hq,hB⟩ := B.exists_active_native_pair
  exact ⟨B.T,C,hB,by rw [hp,hq]; exact B.critical⟩

end Poincare4D.B2S
