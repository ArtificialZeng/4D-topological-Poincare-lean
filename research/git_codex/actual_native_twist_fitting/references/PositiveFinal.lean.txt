import PositiveIndex
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualPositiveBoundaryTwist
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem positive_normal {τ : ℝ} (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ)
    (hu : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ) : positiveNormalAt τ := by
  refine ⟨?_,?_,?_,reading_domain_open,positive_joint_smooth,?_,
    positive_section_derivative ht,positive_section_bijective ht hp,positive_orientation ht,
    positive_determinant τ,?_⟩
  · intro q; exact ⟨quotientTransport q,quotientTransport_mk q⟩
  · intro u v _ _ hv _; rw [positive_zero_iff]; exact unique_quotient_zero ht hu u v hv
  · intro q ha
    refine ⟨readingPlus_kernel q ha,readingPlus_surjective q,quotientEquivPlus q ha,
      quotientEquivPlus_mk q ha,?_,?_,?_⟩
    · rw [quotientEquivPlus_mk]; exact readingPlus_e2 q
    · rw [quotientEquivPlus_mk]; exact readingPlus_e3 q
    · rw [quotientEquivPlus_mk]; exact readingPlus_e1 q
  · change J (sectionReading (τ,1/4))=0
    rw [ClosedBoundaryTwistPatch.section_zero ht]; exact map_zero J
  · positivity

/-- No successful geometry or local-index input: the supplier selects tau internally. -/
theorem positiveBoundaryTwistTarget_holds : positiveBoundaryTwistTarget := by
  obtain ⟨τ,h0,h1,ht,hp,hgeom⟩ := completePatchGeometryTarget_holds
  obtain ⟨σ,_,_,_,_,hu⟩ := crossing_parameter
  have he : τ=σ := (hu τ).mp ht
  have huniq : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ := by simpa only [he] using hu
  exact ⟨T_involution,T_sheet,T_baseline,τ,h0,h1,ht,hp,
    positive_geometry ht hgeom,positive_normal ht hp huniq,positive_circle h0 h1 ht hp⟩
end Poincare4D.ActualPositiveBoundaryTwist
