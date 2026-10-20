import NativeRelativeGradientStrip
import NativeSmoothRegularFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- The index used by the actual five-coordinate model charts is the
ORIGINAL native Morse index, not a new unrelated grading. -/
theorem original_native_five_index_eq (D₀ : OriginalMorseData U g f₀ f₁)
    (x:CappedCylinder (U:Set P)) (hc:IsCriticalPointAt nativeModel g x) :
    morseIndex fiveModel g x=morseIndex nativeModel g x := by
  exact DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
    nativeModel fiveCoordinates D₀.smooth
    (ActualRelativeIndexOrdering.original_critical_interior D₀ x hc).2 hc

/-- A true original gradient strip and its globally C∞ complete native
flow. All charts, vector fields and flow data are OUTPUTS. This is the
actual boundary-relative replacement for the initial gradient/dynamics
existence step of reference Swap, not a completed general-position/swap. -/
theorem exists_original_smooth_native_gradient_dynamics
    (D₀ : OriginalMorseData U g f₀ f₁) {a b : ℝ} (hab:a<b)
    (ha : ∀x,g x=a→¬IsCriticalPointAt nativeModel g x)
    (hb : ∀x,g x=b→¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃ (crit:Finset (CappedCylinder (U:Set P)))
      (D : GradientLikeStrip fiveModel g a b crit)
      (Φ : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P)),
      (∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x) ∧
      (∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
        nativeModel.IsInteriorPoint x) ∧
      TangentToEnds U (toNativeField D.V) ∧
      (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) (toNativeField D.V)) ∧
      (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P)=>Φ z.2 z.1) ∧
      (∀x t,(Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
        (Φ x t∈tsupport (toNativeField D.V) ↔ x∈tsupport (toNativeField D.V))) ∧
      ∀x,x∉tsupport (toNativeField D.V)→∀t,Φ x t=x := by
  obtain ⟨crit,D,hcrit,hint,htan,hcomplete⟩ :=
    exists_original_relative_gradient_strip D₀ hab ha hb hB hT
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,hfix⟩ :=
    exists_smooth_native_complete_family U (toNativeField D.V)
      (toNativeField_compact D.V D.compact) hcomplete
  exact ⟨crit,D,Φ,hcrit,hint,htan,hzero,hcurve,hadd,hsm,hends,hfix⟩

end Poincare4D.NativeRelativeCriticalSwap
