import EndpointFlatMain
import FlatGeometryConsumer
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip
/-- Re-expanded exact second frozen target, not merely a named proposition check. -/
theorem quotient_raw_consumer :
  (∀ p : Plane,
    (reading p).ker = (fderiv ℝ flatStrip p).range ∧ Surjective (reading p) ∧
    ∃ E : Q p ≃L[ℝ] Plane,
      (∀ w : Four, E (Submodule.Quotient.mk w) = reading p w) ∧
      E (Submodule.Quotient.mk (n1 p)) = (1,0) ∧
      E (Submodule.Quotient.mk e3) = (0,1) ∧
      E (Submodule.Quotient.mk e1) =
        (Real.cos (angle p.1),Real.sin (angle p.1)^2/2-2*p.2*Real.sin (angle p.1))) ∧
  (∀ (p : Plane) (w : Four),
    w = w 0 • (fderiv ℝ flatStrip p (1,0)) +
      (Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2) • (fderiv ℝ flatStrip p (0,1)) +
      (reading p w).1 • n1 p + (reading p w).2 • e3) ∧
  Continuous (fun p : Plane × Four => reading p.1 p.2) ∧
  (∀ u, bottomClass u = (Real.cos (angle u),Real.sin (angle u)^2/2)) ∧
  (∀ u, bottomClass u ≠ 0) ∧ Continuous nullHomotopy ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, nullHomotopy (t,u) ≠ 0) ∧
  (∀ u, nullHomotopy (0,u) = bottomClass u) ∧
  (∀ u, nullHomotopy (1,u) = (0,1)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, nullHomotopy (t,0) = nullHomotopy (t,1)) := actualDiskQuotientTarget_holds
end Poincare4D.EndpointFlatTwistStrip
