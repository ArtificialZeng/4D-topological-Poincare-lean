import SameOriginalCriticalWindow
import ActualNativeGradientDynamics

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SameOriginalSingletonDynamics
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition ProperMorseHandleCharts
open NativeFlow NativeBoundaryFlow NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Real output geometry/dynamics on SAME R.function and SAME R.data.
No function-changing shift or replacement source occurs. The window, field
and flow are internally produced OUTPUTS, not final producer hypotheses. -/
structure SameSingletonDynamics (R : OriginalRealization U)
    (p : CappedCylinder (U:Set P)) (a b : ℝ) where
  window : SameCriticalWindow R p a b
  strip : GradientLikeStrip fiveModel R.function window.lower window.upper {p}
  flow : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P)
  chart_interior : ∀x,x∈(strip.chart p (Finset.mem_singleton_self p)).χ ''
    Metric.ball 0 (strip.chart p (Finset.mem_singleton_self p)).R'→
    nativeModel.IsInteriorPoint x
  tangent_ends : TangentToEnds U (toNativeField strip.V)
  time_zero : ∀x,flow x 0=x
  curve : ∀x,IsMIntegralCurve (flow x) (toNativeField strip.V)
  add_time : ∀x s t,flow x (t+s)=flow (flow x s) t
  joint_smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun z:ℝ×CappedCylinder (U:Set P)=>flow z.2 z.1)
  ends_support : ∀x t,
    (flow x t∈range (bottom (U:Set P))↔x∈range (bottom (U:Set P))) ∧
    (flow x t∈range (top (U:Set P))↔x∈range (top (U:Set P))) ∧
    (flow x t∈tsupport (toNativeField strip.V)↔x∈tsupport (toNativeField strip.V))
  fixed_outside : ∀x,x∉tsupport (toNativeField strip.V)→∀t,flow x t=x
  index_eq : morseIndex fiveModel R.function p=morseIndex nativeModel R.function p

/-- The genuine original gradient producer consumes the produced same-g
window, then its genuine critical finset is proved literally {p}. Existing
complete-flow machinery is used directly rather than rebuilt. -/
theorem exists_same_original_singleton_dynamics (R : OriginalRealization U)
    (hinj : InjOn R.function {x | IsCriticalPointAt nativeModel R.function x})
    (p : CappedCylinder (U:Set P))
    (hpcrit : IsCriticalPointAt nativeModel R.function p)
    (hphysical : (∀y:P,R.bottom_function y=R.function p →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function p →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    {a b : ℝ} (hp : R.function p∈Ioo a b) :
    Nonempty (SameSingletonDynamics R p a b) := by
  obtain ⟨S⟩ := exists_same_original_critical_window R hinj p hpcrit hphysical hp
  have hab : S.lower<S.upper := S.point_in_window.1.trans S.point_in_window.2
  obtain ⟨crit,D,Φ,hcrit,hint,htan,hzero,hcurve,hadd,hsm,hends,hfix⟩ :=
    exists_original_smooth_native_gradient_dynamics R.data hab
      S.lower_regular.1 S.upper_regular.1 S.bottom_regular S.top_regular
  have hsingleton : crit={p} := by
    ext x
    rw [hcrit x,Finset.mem_singleton]
    constructor
    · intro hx
      exact S.only_critical x (Ioo_subset_Icc_self hx.1) hx.2
    · rintro rfl
      exact ⟨S.point_in_window,hpcrit⟩
  subst crit
  exact ⟨{
    window:=S,strip:=D,flow:=Φ,
    chart_interior:=hint p (Finset.mem_singleton_self p),
    tangent_ends:=htan,time_zero:=hzero,curve:=hcurve,add_time:=hadd,
    joint_smooth:=hsm,ends_support:=hends,fixed_outside:=hfix,
    index_eq:=original_native_five_index_eq R.data p hpcrit}⟩

end Poincare4D.SameOriginalSingletonDynamics
