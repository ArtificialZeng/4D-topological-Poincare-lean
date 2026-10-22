import NegativePatchMain
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
/-- The scalar crossing parameter is produced by the sealed supplier; no successful local-index premise. -/
theorem selected_actual_negative_patch :
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    Matrix.det (orientedMatrix (τ,1/4))=1 ∧
    (∀ q : Plane, ∀ ha : aCoeff q≠0,
      ClosedBoundaryTwistPatch.quotientEquiv q ha
        (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1)=sectionReading q) ∧
    ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r<ε →
      (∀ z : Circle, smallParameter τ r z∈interior rectangle ∧ aCoeff (smallParameter τ r z)≠0) ∧
      ∃ c : C(Circle,Punctured),
        (∀ z : Circle, (c z).val=complexify (sectionReading (smallParameter τ r z))) ∧
        integerWinding c= -1 := by
  obtain ⟨τ,h0,h1,ht,hp,_hunique⟩ := EndpointFlatTwistStrip.crossing_parameter
  exact ⟨τ,h0,h1,ht,hp,negativePatchCircleTarget_holds τ h0 h1 ht hp⟩
end Poincare4D.ActualNegativeLocalWinding
