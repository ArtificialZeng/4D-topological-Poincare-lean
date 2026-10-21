import NativeCancelCollarDynamics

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

theorem flow_eq_old_lower {x : CappedCylinder (U:Set P)} (hx : g x<a+h) {t : ℝ} (ht : 0≤ t) :
    Φ t x=F.flow t x := by
  apply integralCurve_eq_on_Icc_of_agree (D.smooth.of_le (by simp : (1:ℕ∞ω)≤∞))
    (isOpen_Iio.preimage hg.continuous)
    (fun y hy => ((k).field_eq_old_of_notMem (outside_lower D F hg hp hq k h hm hy)).symm)
    (F.integral x) (hcurve x) (by simp only [F.initial,Φ.map_zero_apply])
    (fun s hs => (F.f_flow_antitone hg x hs.1).trans_lt (by simpa only [F.initial] using hx))
    t (right_mem_Icc.mpr ht)

theorem flow_eq_old_upper {x : CappedCylinder (U:Set P)} (hx : b-h<g x) {t : ℝ} (ht : t≤ 0) :
    Φ t x=F.flow t x := by
  have H := integralCurve_eq_on_Icc_neg_of_agree (D.smooth.of_le (by simp : (1:ℕ∞ω)≤∞))
    (isOpen_Ioi.preimage hg.continuous)
    (fun y hy => ((k).field_eq_old_of_notMem (outside_upper D F hg hp hq k h hm hy)).symm)
    (F.integral x) (hcurve x) (by simp only [F.initial,Φ.map_zero_apply]) (T := -t)
    (fun s hs => hx.trans_le (by simpa only [F.initial] using F.f_flow_antitone hg x hs.2))
    t (by simpa only [neg_neg] using (show t∈Icc t 0 from ⟨le_rfl,ht⟩))
  exact H

omit hcurve hm in
include hg in
theorem old_height_add_time_monotone (x : CappedCylinder (U:Set P)) :
    Monotone (fun t => g (F.flow t x)+t) := by
  apply monotone_of_deriv_nonneg
    (fun t => ((F.hasDerivAt_f_flow hg x t).add (hasDerivAt_id t)).differentiableAt)
  intro t
  rw [((F.hasDerivAt_f_flow hg x t).add (hasDerivAt_id t)).deriv]
  linarith [(D.dfV_rate (F.flow t x)).1]

theorem lower_bounds {x : CappedCylinder (U:Set P)} (hx : g x<a+h) {t : ℝ} (ht : 0≤ t) :
    g (Φ t x)≤g x ∧ g x-t≤g (Φ t x) := by
  rw [flow_eq_old_lower D F hg hp hq k Φ hcurve h hm hx ht]
  constructor
  · simpa only [F.initial] using F.f_flow_antitone hg x ht
  · have H := old_height_add_time_monotone D F hg x ht
    simp only [F.initial,add_zero] at H
    linarith

theorem upper_bounds {x : CappedCylinder (U:Set P)} (hx : b-h<g x) {t : ℝ} (ht : 0≤ t) :
    g x≤g (Φ (-t) x) ∧ g (Φ (-t) x)≤g x+t := by
  rw [flow_eq_old_upper D F hg hp hq k Φ hcurve h hm hx (by linarith)]
  constructor
  · simpa only [F.initial] using F.f_flow_antitone hg x (show -t≤ 0 by linarith)
  · have H := old_height_add_time_monotone D F hg x (show -t≤ 0 by linarith)
    simp only [F.initial,add_zero] at H
    linarith


end Poincare4D.NativeRelativeCriticalSwap.NativeCancelCollars
