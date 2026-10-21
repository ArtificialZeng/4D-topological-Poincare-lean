import NativeCancelCollarTransport

noncomputable section
set_option autoImplicit false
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
include hg hcurve hm

theorem lower_exact {x : CappedCylinder (U:Set P)} {t : ℝ} (ht : 0≤ t)
    (hstay : ∀ s∈Icc 0 t, a≤g (Φ s x) ∧ g (Φ s x)<a+h) :
    g (Φ t x)=g x-t := by
  have H := f_eq_sub_of_integralCurve_on_set g hg (k).field {y | a≤g y ∧ g y<a+h}
    (fun y hy => unit_lower D F hg hp hq k h hm hy.1 hy.2)
    (hcurve x) ht hstay
  simpa only [Φ.map_zero_apply] using H

theorem upper_exact {x : CappedCylinder (U:Set P)} {t : ℝ} (ht : 0≤ t)
    (hstay : ∀ s∈Icc 0 t, b-h<g (Φ s x) ∧ g (Φ s x)≤b) :
    g (Φ t x)=g x-t := by
  have H := f_eq_sub_of_integralCurve_on_set g hg (k).field {y | b-h<g y ∧ g y≤b}
    (fun y hy => unit_upper D F hg hp hq k h hm hy.1 hy.2)
    (hcurve x) ht hstay
  simpa only [Φ.map_zero_apply] using H

include hh in
theorem strict_bottom {x : CappedCylinder (U:Set P)} {t₀ s : ℝ}
    (hx : g (Φ t₀ x)≤a) (hs : t₀<s) : g (Φ s x)<a := by
  let y := Φ t₀ x
  have hy : g y≤a := hx
  have Hshift : ∀ r, Φ r y=Φ (r+t₀) x := fun r=> (Φ.map_add r t₀ x).symm
  have hr : 0<s-t₀ := sub_pos.mpr hs
  have Hfinal : Φ (s-t₀) y=Φ s x := by rw [Hshift,sub_add_cancel]
  rw [←Hfinal]
  rcases hy.lt_or_eq with hy|hy
  · exact (lower_bounds D F hg hp hq k Φ hcurve h hm (by linarith : g y<a+h) hr.le).1.trans_lt hy
  · have hd := height_derivative D F hg hp hq k Φ hcurve y 0
    rw [Φ.map_zero_apply,unit_lower D F hg hp hq k h hm hy.ge (by linarith)] at hd
    have hev := eventually_lt_of_hasDerivAt_neg (by norm_num : (-1:ℝ)<0) hd
    obtain ⟨e,he,he'⟩ := (hev.and (Ioo_mem_nhdsGT hr)).exists
    rw [Φ.map_zero_apply,hy] at he
    have hz : Φ (s-t₀) y=Φ (s-t₀-e) (Φ e y) := by
      calc Φ (s-t₀) y=Φ ((s-t₀-e)+e) y := by congr 1; ring
           _=Φ (s-t₀-e) (Φ e y) := Φ.map_add _ _ y
    rw [hz]
    exact (lower_bounds D F hg hp hq k Φ hcurve h hm (by linarith : g (Φ e y)<a+h) (by linarith [he'.2])).1.trans_lt he

include hh in
theorem strict_top {x : CappedCylinder (U:Set P)} {t₀ s : ℝ}
    (hx : b≤g (Φ t₀ x)) (hs : s<t₀) : b<g (Φ s x) := by
  let y := Φ t₀ x
  have hy : b≤g y := hx
  have hr : 0<t₀-s := sub_pos.mpr hs
  have Hfinal : Φ (-(t₀-s)) y=Φ s x := by
    change Φ (-(t₀-s)) (Φ t₀ x)=Φ s x
    rw [←Φ.map_add]; congr 1; ring
  rw [←Hfinal]
  rcases hy.lt_or_eq with hy|hy
  · exact hy.trans_le (upper_bounds D F hg hp hq k Φ hcurve h hm (by linarith : b-h<g y) hr.le).1
  · have hd := height_derivative_neg D F hg hp hq k Φ hcurve y 0
    rw [neg_zero,Φ.map_zero_apply,unit_upper D F hg hp hq k h hm (by linarith) hy.ge,neg_neg] at hd
    have hev := eventually_gt_of_hasDerivAt_pos (by norm_num : (0:ℝ)<1) hd
    obtain ⟨e,he,he'⟩ := (hev.and (Ioo_mem_nhdsGT hr)).exists
    rw [neg_zero,Φ.map_zero_apply,←hy] at he
    have hz : Φ (-(t₀-s)) y=Φ (-(t₀-s-e)) (Φ (-e) y) := by
      calc Φ (-(t₀-s)) y=Φ ((-(t₀-s-e))+(-e)) y := by congr 1; ring
           _=Φ (-(t₀-s-e)) (Φ (-e) y) := Φ.map_add _ _ y
    rw [hz]
    exact he.trans_le (upper_bounds D F hg hp hq k Φ hcurve h hm (by linarith : b-h<g (Φ (-e) y)) (by linarith [he'.2])).1

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelCollars
