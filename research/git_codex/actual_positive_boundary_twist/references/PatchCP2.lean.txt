import PatchCP1
import PatchActualQuotient
import PatchReadingSmooth
import PatchZeroDifferential
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem zero_determinant (τ : ℝ) :
    Matrix.det (!![2*Real.pi*deriv flatTime τ,0;-Real.pi*deriv flatTime τ,-2]) =
      -4*Real.pi*deriv flatTime τ := by
  rw [Matrix.det_fin_two]
  dsimp
  ring

theorem zero_determinant_negative {τ : ℝ} (hp : 0<deriv flatTime τ) : -4*Real.pi*deriv flatTime τ<0 := by
  have := mul_pos Real.pi_pos hp
  nlinarith

theorem actualNormalZeroTarget_holds : actualNormalZeroTarget := by
  obtain ⟨τ,ht0,ht1,ht,hp,hu⟩ := crossing_parameter
  refine ⟨τ,ht0,ht1,ht,hp,?_,?_,reading_domain_open,joint_reading_smooth,
    section_zero ht,section_derivative ht,section_derivative_bijective ht hp,
    orientation_at_zero ht,zero_determinant τ,zero_determinant_negative hp⟩
  · intro u v _ _ hv _
    exact unique_quotient_zero ht hu u v hv
  · intro q ha
    exact ⟨reading_kernel q ha,reading_surjective q,quotient_coordinates_actual q ha⟩

theorem exact_normal_zero_consumer :
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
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
    -4*Real.pi*deriv flatTime τ<0 := actualNormalZeroTarget_holds

end Poincare4D.ClosedBoundaryTwistPatch
