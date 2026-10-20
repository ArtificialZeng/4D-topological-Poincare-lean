import NativeGradientFlowModel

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
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A proved full native flow supplied to boundary-relative general-position
arguments. The point function is the same in both genuine models. It does
not call the reference boundaryless-only GradientLikeStrip.flow accessor. -/
structure RelativeGradientFlow (D:GradientLikeStrip fiveModel g a b crit) where
  flow : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P)
  initial : ∀x,flow 0 x=x
  integral : ∀x,IsMIntegralCurve (fun t=>flow t x) D.V
  native_integral : ∀x,IsMIntegralCurve (fun t=>flow t x) (toNativeField D.V)
  add : ∀x s t,flow t (flow s x)=flow (s+t) x
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
    (fun z:ℝ×CappedCylinder (U:Set P)=>flow z.1 z.2)
  native_smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun z:ℝ×CappedCylinder (U:Set P)=>flow z.1 z.2)
  ends : ∀x t,(flow t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (flow t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))
  support : ∀x t,flow t x∈tsupport (toNativeField D.V) ↔ x∈tsupport (toNativeField D.V)
  stationary : ∀x,x∉tsupport (toNativeField D.V)→∀t,flow t x=x

/-- Every actual compact gradient field tangent to the actual native ends
has this FULL flow output. This also applies after future genuine interior
general-position perturbations, once their tangency is proved. -/
theorem exists_relative_gradient_flow (D:GradientLikeStrip fiveModel g a b crit)
    (htan:TangentToEnds U (toNativeField D.V)) : Nonempty (RelativeGradientFlow D) := by
  have hcomplete := exists_capped_complete_solution_family U (toNativeField D.V)
    (toNativeField_smooth D.V D.smooth) htan (toNativeField_compact D.V D.compact)
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,hfix⟩ := exists_smooth_native_complete_family U
    (toNativeField D.V) (toNativeField_compact D.V D.compact) hcomplete
  exact ⟨{ flow := fun t x=>Φ x t
           initial := hzero
           integral := fun x=>integralCurve_five_of_native D.V (Φ x) (hcurve x)
           native_integral := hcurve
           add := fun x s t=>by simpa only [add_comm] using (hadd x s t).symm
           smooth := jointFlow_smooth_five_of_native Φ hsm
           native_smooth := hsm
           ends := fun x t=>⟨(hends x t).1,(hends x t).2.1⟩
           support := fun x t=>(hends x t).2.2
           stationary := hfix }⟩

variable {f₀:P→ℝ} {f₁:U→ℝ}

/-- Final original-data interface: the full gradient AND reference-shaped
flow are internally produced on the native original W. -/
theorem exists_original_relative_gradient_flow
    (D₀:OriginalMorseData U g f₀ f₁) (hab:a<b)
    (ha:∀x,g x=a→¬IsCriticalPointAt nativeModel g x)
    (hb:∀x,g x=b→¬IsCriticalPointAt nativeModel g x)
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃ (crit:Finset (CappedCylinder (U:Set P)))
      (D:GradientLikeStrip fiveModel g a b crit) (_F:RelativeGradientFlow D),
      (∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x) ∧
      (∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
        nativeModel.IsInteriorPoint x) ∧ TangentToEnds U (toNativeField D.V) := by
  obtain ⟨crit,D,hcrit,hint,htan,_⟩ :=
    exists_original_relative_gradient_strip D₀ hab ha hb hB hT
  obtain ⟨F⟩ := exists_relative_gradient_flow D htan
  exact ⟨crit,D,F,hcrit,hint,htan⟩

end Poincare4D.NativeRelativeCriticalSwap
