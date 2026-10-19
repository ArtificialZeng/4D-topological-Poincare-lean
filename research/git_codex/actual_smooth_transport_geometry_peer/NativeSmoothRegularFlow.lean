import CompactSmoothFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularLevelSmoothTransport
open ProperCobordism NativeComparisonTransport NativeFlow NativeBoundaryFlow
open NativeRegularSlabProduct ActualNativeRegularSlabProducts RegularSlabFields
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Output strengthening for the SAME actual complete solution family:
retain all original geometric laws and prove arbitrary-time joint C∞. -/
theorem exists_smooth_native_complete_family
    (V : (z : CappedCylinder (U:Set P))→TangentSpace nativeModel z)
    (hc : IsCompact (tsupport V)) (hfamily : HasNativeCompleteSolutionFamily U V) :
    ∃Φ : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P),
      (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) V) ∧
      (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun q : ℝ×_ => Φ q.2 q.1) ∧
      (∀x t,(Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
        (Φ x t∈tsupport V ↔ x∈tsupport V)) ∧
      ∀x,x∉tsupport V→∀t,Φ x t=x := by
  obtain ⟨Φ,hzero,hcurve,hadd,hends,hstationary,hlocal⟩ := hfamily
  exact ⟨Φ,hzero,hcurve,hadd,
    contMDiff_compact_solution_family nativeModel Φ (tsupport V) hc isClosed_closure
      hzero hadd hstationary hlocal,hends,hstationary⟩

/-- Genuine original compact smooth field and its actual complete C∞ flow,
including exact rate on the original regular band. This is produced data,
never a desired-flow input to the original-data terminal. -/
structure SmoothRegularFlow (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) where
  field : (z : CappedCylinder (U:Set P))→TangentSpace nativeModel z
  field_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun z => (⟨z,field z⟩ : TangentBundle nativeModel _))
  compact_support : IsCompact (tsupport field)
  flow : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P)
  zero : ∀x,flow x 0=x
  integral : ∀x,IsMIntegralCurve (flow x) field
  add : ∀x s t,flow x (t+s)=flow (flow x s) t
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun q : ℝ×CappedCylinder (U:Set P) => flow q.2 q.1)
  ends : ∀x t,(flow x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (flow x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))
  stationary : ∀x,x∉tsupport field→∀t,flow x t=x
  value : ∀x t,g x∈Icc a b→g x-t∈Icc a b→g (flow x t)=g x-t

/-- Original native data constructs a STRONGER output using the genuinely
smooth field/flow. No arbitrary old TOP collar is promoted to smoothness. -/
theorem exists_actual_smooth_regular_flow
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U,g (top (U:Set P) x)=f₁ x)
    (a b : ℝ)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (SmoothRegularFlow U g a b) := by
  obtain ⟨V,hV,hcompact,hrate,hbounds,htan,_hnonzero⟩ :=
    exists_actual_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
      a b hreg hBreg hTreg
  have hcomplete := exists_capped_complete_solution_family U V hV htan hcompact
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,hstationary⟩ :=
    exists_smooth_native_complete_family U V hcompact hcomplete
  refine ⟨⟨V,hV,hcompact,Φ,hzero,hcurve,hadd,hsm,
    fun x t => ⟨(hends x t).1,(hends x t).2.1⟩,hstationary,?_⟩⟩
  intro x t hx ht
  have h := native_integralCurve_slab_rate g hg V hrate hbounds (hcurve x) t
    (by simpa only [hzero] using hx) (by simpa only [hzero] using ht)
  simpa only [hzero] using h.1

end Poincare4D.RegularLevelSmoothTransport
