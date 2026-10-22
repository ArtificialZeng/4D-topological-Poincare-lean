import PatchGeometry
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem completePatchGeometryTarget_holds : completePatchGeometryTarget := by
  obtain ⟨τ,ht0,ht1,ht,hp,hu⟩ := crossing_parameter
  exact ⟨τ,ht0,ht1,ht,hp,patch_smooth,patch_derivative_injective,patch_injOn,fixed_germs,
    relative_support,patch_bottom,bottom_tangent,bottom_inward,
    fun u v _ _ hv _=>sheet_incidence ht hu u v hv,crossing_value ht,
    crossing_derivative ht,crossing_bijective ht hp⟩

/-- Expanded frozen formula, no geometry certificate input. -/
theorem exact_geometry_consumer :
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    ContDiff ℝ ∞ completePatch ∧
    (∀ q, Injective (fderiv ℝ completePatch q)) ∧
    InjOn completePatch {q | 0≤q.2} ∧
    EqOn completePatch straightBaseline {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} ∧
    (∀ q, 0≤q.2 → completePatch q≠straightBaseline q → q∈supportContainer) ∧
    (∀ u, completePatch (u,0)=![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ completePatch (u,0) (a,0)=![a,0,0,0]) ∧
    (∀ u, fderiv ℝ completePatch (u,0) (0,1)=
      ![0,Real.sin (angle u),Real.cos (angle u),-Real.sin (angle u)/2]) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      (completePatch (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
    completePatch (τ,1/2)=![τ,1/2,0,0] ∧
    (∀ a b, fderiv ℝ sheetReading (τ,1/2) (a,b)=
      (-Real.pi*deriv flatTime τ*a,Real.pi*deriv flatTime τ*a/2+b/2)) ∧
    Bijective (fderiv ℝ sheetReading (τ,1/2))
 := completePatchGeometryTarget_holds

end Poincare4D.ClosedBoundaryTwistPatch
