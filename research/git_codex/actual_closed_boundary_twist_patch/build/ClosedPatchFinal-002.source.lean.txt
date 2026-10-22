import PatchCP2
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

/-- Both complete frozen outputs use the SAME map and the SAME phase parameter. -/
theorem shared_parameter_raw_consumer :
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
  (ContDiff ℝ ∞ completePatch ∧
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
    Bijective (fderiv ℝ sheetReading (τ,1/2))) ∧
  ((∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      ((Submodule.Quotient.mk e1 : Q (u,v))=0 ↔ u=τ ∧ v=1/4)) ∧
    (∀ q, aCoeff q≠0 →
      (reading q).ker=(fderiv ℝ completePatch q).range ∧ Surjective (reading q) ∧
      ∃ E : Q q ≃L[ℝ] Plane,
        (∀ w, E (Submodule.Quotient.mk w)=reading q w) ∧
        E (Submodule.Quotient.mk e2)=(1,0) ∧
        E (Submodule.Quotient.mk e3)=(0,1) ∧
        E (Submodule.Quotient.mk e1)=sectionReading q) ∧
    IsOpen {q | aCoeff q≠0} ∧
    ContDiffOn ℝ ∞ (fun z : Plane × Four => reading z.1 z.2) {z | aCoeff z.1≠0} ∧
    sectionReading (τ,1/4)=0 ∧
    (∀ A B, fderiv ℝ sectionReading (τ,1/4) (A,B)=
      (2*Real.pi*deriv flatTime τ*A,-Real.pi*deriv flatTime τ*A-2*B)) ∧
    Bijective (fderiv ℝ sectionReading (τ,1/4)) ∧
    Matrix.det (orientedMatrix (τ,1/4))=1 ∧
    Matrix.det (!![2*Real.pi*deriv flatTime τ,0;
      -Real.pi*deriv flatTime τ,-2]) = -4*Real.pi*deriv flatTime τ ∧
    -4*Real.pi*deriv flatTime τ<0) := by
  obtain ⟨τ,ht0,ht1,ht,hp,hu⟩ := crossing_parameter
  refine ⟨τ,ht0,ht1,ht,hp,?_,?_⟩
  · exact ⟨patch_smooth,patch_derivative_injective,patch_injOn,fixed_germs,
      relative_support,patch_bottom,bottom_tangent,bottom_inward,
      fun u v _ _ hv _=>sheet_incidence ht hu u v hv,crossing_value ht,
      crossing_derivative ht,crossing_bijective ht hp⟩
  · exact ⟨fun u v _ _ hv _=>unique_quotient_zero ht hu u v hv,
      fun q ha=>⟨reading_kernel q ha,reading_surjective q,quotient_coordinates_actual q ha⟩,
      reading_domain_open,joint_reading_smooth,section_zero ht,section_derivative ht,
      section_derivative_bijective ht hp,orientation_at_zero ht,zero_determinant τ,
      zero_determinant_negative hp⟩

theorem both_frozen_targets : completePatchGeometryTarget ∧ actualNormalZeroTarget :=
  ⟨completePatchGeometryTarget_holds,actualNormalZeroTarget_holds⟩
end Poincare4D.ClosedBoundaryTwistPatch
