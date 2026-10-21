import NativeCancelCollars
import NativeCancelDynamicsTools

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelCollars
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (k : NativeCancelFieldAssembly.Parameters D F hp hq)

open NativeCancelDynamicsTools DifferentialGeometry DifferentialGeometry.Analysis.ODE
variable (Φ : Flow ℝ (CappedCylinder (U:Set P)))
  (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (k).field)
  (h : ℝ) (hh : 0<h)
  (hm : ∀ x∈(k).carrier∪chartCaps D hp hq, a+h<g x ∧ g x<b-h)
include hg hm

theorem outside_lower {x : CappedCylinder (U:Set P)} (hx : g x<a+h) : x∉(k).carrier :=
  fun hc => (not_le.mpr (hm x (Or.inl hc)).1) hx.le

theorem outside_upper {x : CappedCylinder (U:Set P)} (hx : b-h<g x) : x∉(k).carrier :=
  fun hc => (not_le.mpr hx) (hm x (Or.inl hc)).2.le

theorem unit_lower {x : CappedCylinder (U:Set P)} (hx : a≤g x) (hx' : g x<a+h) :
    dfV fiveModel g (k).field x = -1 := by
  have hab : g x≤b := by
    have hpab := D.inStrip p hp (D.chart p hp).p_mem_image_ball
    have hmP : a+h<g p ∧ g p<b-h := hm p (Or.inr (Or.inl ⟨0, show morseNorm 5 (0:Fin 5→ℝ)≤(D.chart p hp).R from by rw [morseNorm_zero]; exact (D.chart p hp).R_pos.le, (D.chart p hp).hχ0⟩))
    linarith only [hmP.1,hmP.2,hx,hx']
  have he := (k).field_eq_old_of_notMem (outside_lower D F hg hp hq k h hm hx')
  unfold dfV; rw [he]
  apply D.unit x ⟨hx,hab⟩
  intro r hr hc
  have hR : x∈chartCaps D hp hq := by
    rcases Finset.mem_insert.mp hr with he|he
    · subst r
      exact Or.inl (image_mono (fun y hy => hy.le.trans (D.r₀_lt_R p hr).le) hc)
    · have heq := Finset.mem_singleton.mp he
      subst r
      exact Or.inr (image_mono (fun y hy => hy.le.trans (D.r₀_lt_R q hr).le) hc)
  exact (not_le.mpr (hm x (Or.inr hR)).1) hx'.le

theorem unit_upper {x : CappedCylinder (U:Set P)} (hx : b-h<g x) (hx' : g x≤b) :
    dfV fiveModel g (k).field x = -1 := by
  have hga : a≤g x := by
    have hmP : a+h<g p ∧ g p<b-h := hm p (Or.inr (Or.inl ⟨0, show morseNorm 5 (0:Fin 5→ℝ)≤(D.chart p hp).R from by rw [morseNorm_zero]; exact (D.chart p hp).R_pos.le, (D.chart p hp).hχ0⟩))
    linarith only [hmP.1,hmP.2,hx,hx']
  have he := (k).field_eq_old_of_notMem (outside_upper D F hg hp hq k h hm hx)
  unfold dfV; rw [he]
  apply D.unit x ⟨hga,hx'⟩
  intro r hr hc
  have hR : x∈chartCaps D hp hq := by
    rcases Finset.mem_insert.mp hr with he|he
    · subst r
      exact Or.inl (image_mono (fun y hy => hy.le.trans (D.r₀_lt_R p hr).le) hc)
    · have heq := Finset.mem_singleton.mp he
      subst r
      exact Or.inr (image_mono (fun y hy => hy.le.trans (D.r₀_lt_R q hr).le) hc)
  exact (not_le.mpr hx) (hm x (Or.inr hR)).2.le

include hcurve

omit hm in
theorem height_derivative (x : CappedCylinder (U:Set P)) (t : ℝ) :
    HasDerivAt (fun s=>g (Φ s x)) (dfV fiveModel g (k).field (Φ t x)) t :=
  hasDerivAt_df_comp_integralCurve g hg (k).field (hcurve x) t

omit hm in
theorem height_derivative_neg (x : CappedCylinder (U:Set P)) (t : ℝ) :
    HasDerivAt (fun s=>g (Φ (-s) x)) (-dfV fiveModel g (k).field (Φ (-t) x)) t := by
  have H := (height_derivative D F hg hp hq k Φ hcurve x (-t)).comp t (hasDerivAt_neg t)
  simpa only [Function.comp_def,mul_neg_one] using H

include hh in
theorem forward_le_top {x : CappedCylinder (U:Set P)} (hx : g x≤b) {t : ℝ} (ht : 0≤ t) : g (Φ t x)≤b := by
  have H := nonpos_of_deriv_le_mul (h:=fun s=>g (Φ s x)-b)
    (h':=fun s=>dfV fiveModel g (k).field (Φ s x)) (K:=0) (a:=0) (b:=t)
    (fun s _ => (height_derivative D F hg hp hq k Φ hcurve x s).sub_const b)
    (by simpa only [Φ.map_zero_apply] using sub_nonpos.mpr hx) (fun s _ hs => by
      have hn := outside_upper D F hg hp hq k h hm (x:=Φ s x) (by linarith only [hs,hh])
      have he := (k).field_eq_old_of_notMem hn
      simp only [zero_mul]
      simpa only [dfV,he] using (D.dfV_rate (Φ s x)).2)
  linarith only [H t (right_mem_Icc.mpr ht)]

include hh in
theorem backward_ge_bottom {x : CappedCylinder (U:Set P)} (hx : a≤g x) {t : ℝ} (ht : 0≤ t) : a≤g (Φ (-t) x) := by
  have H := nonpos_of_deriv_le_mul (h:=fun s=>a-g (Φ (-s) x))
    (h':=fun s=>dfV fiveModel g (k).field (Φ (-s) x)) (K:=0) (a:=0) (b:=t)
    (fun s _ => by simpa only [neg_neg] using (height_derivative_neg D F hg hp hq k Φ hcurve x s).const_sub a)
    (by simpa only [neg_zero,Φ.map_zero_apply] using sub_nonpos.mpr hx) (fun s _ hs => by
      have hn := outside_lower D F hg hp hq k h hm (x:=Φ (-s) x) (by linarith only [hs,hh])
      have he := (k).field_eq_old_of_notMem hn
      simp only [zero_mul]
      simpa only [dfV,he] using (D.dfV_rate (Φ (-s) x)).2)
  linarith only [H t (right_mem_Icc.mpr ht)]

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelCollars
