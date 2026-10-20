import ActualIsolatedNativeShift
import ActualNativeGradientDynamics

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeBoundaryValueAvoidance
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleCharts
open NativeFlow NativeBoundaryFlow NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- No physical-window regularity, desired chart, field, flow or critical
set is a premise: actual original D and p generate a genuine supported
modification, a full boundary-regular window and an actual singleton
gradient strip with its complete smooth native flow. This is a one-point
localization, NOT exchange of two critical values or handle cancellation. -/
theorem exists_original_isolated_native_gradient_dynamics
    (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P)) (hpcrit : IsCriticalPointAt nativeModel g p)
    {a b : ℝ} (hp : g p∈Ioo a b) :
    ∃ S : IsolatedNativeShift D₀ p a b,
      ∃ (D : GradientLikeStrip fiveModel S.function S.lower S.upper {p})
        (Φ : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P)),
        (∀x,x∈(D.chart p (Finset.mem_singleton_self p)).χ ''
          Metric.ball 0 (D.chart p (Finset.mem_singleton_self p)).R'→
          nativeModel.IsInteriorPoint x) ∧
        TangentToEnds U (toNativeField D.V) ∧
        (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) (toNativeField D.V)) ∧
        (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
        ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
          (fun z:ℝ×CappedCylinder (U:Set P)=>Φ z.2 z.1) ∧
        (∀x t,(Φ x t∈range (bottom (U:Set P))↔x∈range (bottom (U:Set P))) ∧
          (Φ x t∈range (top (U:Set P))↔x∈range (top (U:Set P))) ∧
          (Φ x t∈tsupport (toNativeField D.V)↔x∈tsupport (toNativeField D.V))) ∧
        (∀x,x∉tsupport (toNativeField D.V)→∀t,Φ x t=x) ∧
        morseIndex fiveModel S.function p=morseIndex nativeModel g p := by
  obtain ⟨S⟩ := exists_isolated_native_critical_shift D₀ p hpcrit hp
  have hab : S.lower<S.upper := S.point_in_window.1.trans S.point_in_window.2
  obtain ⟨crit,D,Φ,hcrit,hint,htan,hzero,hcurve,hadd,hsm,hends,hfix⟩ :=
    exists_original_smooth_native_gradient_dynamics S.data hab
      S.lower_regular.1 S.upper_regular.1 S.bottom_regular S.top_regular
  have hpnew : IsCriticalPointAt nativeModel S.function p := (S.critical p).mpr hpcrit
  have hsingleton : crit={p} := by
    ext x
    rw [hcrit x,Finset.mem_singleton]
    constructor
    · intro hx
      exact S.only_critical x (Ioo_subset_Icc_self hx.1) hx.2
    · rintro rfl
      exact ⟨S.point_in_window,hpnew⟩
  subst crit
  refine ⟨S,D,Φ,hint p (Finset.mem_singleton_self p),htan,hzero,hcurve,
    hadd,hsm,hends,hfix,?_⟩
  exact (original_native_five_index_eq S.data p hpnew).trans (S.index p hpcrit)

end Poincare4D.NativeBoundaryValueAvoidance
