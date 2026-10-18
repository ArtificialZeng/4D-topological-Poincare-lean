import CompactFlowContinuity

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeRegularSlabProduct
open ProperCobordism NativeFlow NativeBoundaryFlow
variable {P:Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- Upgrade the ACTUAL frozen complete native family to arbitrary-time
joint continuity, on the SAME V. The local full-W neighborhoods are consumed,
not replaced by a global-continuity or flow input certificate. -/
theorem exists_continuous_native_complete_family
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hc:IsCompact (tsupport V)) (hfamily:HasNativeCompleteSolutionFamily U V) :
    ∃Φ:CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P),
      (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) V) ∧
      (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
      Continuous (fun q:ℝ×CappedCylinder (U:Set P)=>Φ q.2 q.1) ∧
      (∀x t,(Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
        (Φ x t∈tsupport V ↔ x∈tsupport V)) ∧
      (∀x,x∉tsupport V→∀t,Φ x t=x) := by
  obtain ⟨Φ,hzero,hcurve,hadd,hends,hstationary,hlocal⟩:=hfamily
  refine ⟨Φ,hzero,hcurve,hadd,?_,hends,hstationary⟩
  apply continuous_compact_solution_family Φ (tsupport V) hc isClosed_closure hzero hadd hstationary
  intro p
  obtain ⟨O,hO,hp,T,hT,hsm⟩:=hlocal p
  exact ⟨O,hO,hp,T,hT,hsm.continuousOn⟩
end Poincare4D.NativeRegularSlabProduct
