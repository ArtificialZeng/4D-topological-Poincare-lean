import PlumbingCylinderFibers

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing

/-- Literal raw statement on the existing signed plumbing quotient. -/
theorem actual_signed_plumbing_cylinder :
    ∀ negative : Bool,
    ∃ H : (GlobalPlumbingBoundaryDefs.localBoundary negative × Ioc (0 : ℝ) 1) ≃ₜ
        ((GlobalPlumbingCore.localAxes negative)ᶜ : Set (LocalPatch negative)),
    ∀ b t, (H (b,t) : LocalPatch negative) =
      GlobalPlumbingRetraction.localHomotopy negative
        (unitInterval.symm (unitTime t),b.val) := signedPlumbingCylinderTarget_holds

end Poincare4D.ActualPlumbingMappingCylinder
