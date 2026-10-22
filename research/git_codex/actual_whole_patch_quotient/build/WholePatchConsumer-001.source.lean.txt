import WholePatchMain
import WholePatchCoordinateConsumer
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding
/-- Fully expanded all-tau original quotient and actual local-index consumer. -/
theorem whole_patch_raw_all_tau_consumer :
∀ τ : ℝ,
  1/4<τ → τ<3/4 → flatTime τ=1/4 → 0<deriv flatTime τ →
  (∀ u : ℝ,flatTime u=1/4 ↔ u=τ) → ∃ R : Plane→Four→L[ℝ]ℂ, (ContinuousOn R rectangle ∧
  (∀ q∈rectangle, (R q).ker=(fderiv ℝ completePatch q).range ∧ Surjective (R q) ∧
    ∃ E : ClosedBoundaryTwistPatch.Q q ≃L[ℝ]ℂ, ∀ w, E (Submodule.Quotient.mk w)=R q w) ∧
  (∀ w, R (τ,1/4) w=complexify (ClosedBoundaryTwistPatch.reading (τ,1/4) w)) ∧
  ContinuousOn (fun q=>R q ClosedBoundaryTwistPatch.e1) rectangle ∧
  (∀ q∈rectangle, R q ClosedBoundaryTwistPatch.e1=0 ↔ q=(τ,1/4)) ∧
  (∀ q∈rectangle, ∀ ha : aCoeff q≠0,
    Bijective (transition R q) ∧
    (∀ w, R q w=transition R q (complexify (ClosedBoundaryTwistPatch.reading q w)))) ∧
  ContinuousOn (transition R) rectangle ∧ transition R (τ,1/4)=ContinuousLinearMap.id ℝ ℂ ∧
  ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r<ε →
    (∀ z : Circle, smallParameter τ r z∈interior rectangle ∧ aCoeff (smallParameter τ r z)≠0) ∧
    ∃ c : C(Circle,Punctured),
      (∀ z, (c z).val=R (smallParameter τ r z) ClosedBoundaryTwistPatch.e1) ∧
      (∃ l : C(Circle,Punctured),
        (∀ z, (l z).val=complexify (sectionReading (smallParameter τ r z))) ∧
        c.Homotopic l ∧ integerWinding l= -1) ∧ integerWinding c= -1) := wholePatchAllTauTarget_holds
/-- Fully expanded internally selected producer, with no supplied normal frame/reading/index. -/
theorem whole_patch_raw_selected_consumer :
∃ τ : ℝ,
  1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧ ∃ R : Plane→Four→L[ℝ]ℂ,(ContinuousOn R rectangle ∧
  (∀ q∈rectangle, (R q).ker=(fderiv ℝ completePatch q).range ∧ Surjective (R q) ∧
    ∃ E : ClosedBoundaryTwistPatch.Q q ≃L[ℝ]ℂ, ∀ w, E (Submodule.Quotient.mk w)=R q w) ∧
  (∀ w, R (τ,1/4) w=complexify (ClosedBoundaryTwistPatch.reading (τ,1/4) w)) ∧
  ContinuousOn (fun q=>R q ClosedBoundaryTwistPatch.e1) rectangle ∧
  (∀ q∈rectangle, R q ClosedBoundaryTwistPatch.e1=0 ↔ q=(τ,1/4)) ∧
  (∀ q∈rectangle, ∀ ha : aCoeff q≠0,
    Bijective (transition R q) ∧
    (∀ w, R q w=transition R q (complexify (ClosedBoundaryTwistPatch.reading q w)))) ∧
  ContinuousOn (transition R) rectangle ∧ transition R (τ,1/4)=ContinuousLinearMap.id ℝ ℂ ∧
  ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r<ε →
    (∀ z : Circle, smallParameter τ r z∈interior rectangle ∧ aCoeff (smallParameter τ r z)≠0) ∧
    ∃ c : C(Circle,Punctured),
      (∀ z, (c z).val=R (smallParameter τ r z) ClosedBoundaryTwistPatch.e1) ∧
      (∃ l : C(Circle,Punctured),
        (∀ z, (l z).val=complexify (sectionReading (smallParameter τ r z))) ∧
        c.Homotopic l ∧ integerWinding l= -1) ∧ integerWinding c= -1) := wholePatchSelectedTarget_holds
/-- Literal Complex.mk normalization in the frozen specification's real coordinate order. -/
theorem normalization_complex_mk {τ : ℝ} (ht : flatTime τ=1/4) (w : Four) :
    globalReading (τ,1/4) w=Complex.mk
      (ClosedBoundaryTwistPatch.reading (τ,1/4) w).1 (ClosedBoundaryTwistPatch.reading (τ,1/4) w).2 := by
  rw [center_normalization ht]
  simp only [complexify,Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp
end Poincare4D.ActualWholePatchQuotient
