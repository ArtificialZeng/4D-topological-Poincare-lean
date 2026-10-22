import WholePatchQuotient
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding
/-- Actual whole-patch coordinate checkpoint, including literal quotient and exact normalization. -/
theorem whole_patch_coordinate_checkpoint (τ : ℝ) (ht : flatTime τ=1/4)
    (hu : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ) :
  ∃ R : Plane→Four→L[ℝ]ℂ, ContinuousOn R rectangle ∧
    (∀ q∈rectangle, (R q).ker=(fderiv ℝ completePatch q).range ∧ Surjective (R q) ∧
      ∃ E : ClosedBoundaryTwistPatch.Q q ≃L[ℝ]ℂ, ∀ w, E (Submodule.Quotient.mk w)=R q w) ∧
    (∀ w, R (τ,1/4) w=complexify (ClosedBoundaryTwistPatch.reading (τ,1/4) w)) ∧
    ContinuousOn (fun q=>R q ClosedBoundaryTwistPatch.e1) rectangle ∧
    (∀ q∈rectangle, R q ClosedBoundaryTwistPatch.e1=0 ↔ q=(τ,1/4)) := by
  refine ⟨globalReading,globalReading_continuous,?_,center_normalization ht,
    global_section_continuous,global_section_zero ht hu⟩
  intro q hq
  exact ⟨globalReading_kernel q hq.2.1,globalReading_surjective q hq.2.1,
    globalQuotientEquiv q hq.2.1,globalQuotientEquiv_mk q hq.2.1⟩
end Poincare4D.ActualWholePatchQuotient
