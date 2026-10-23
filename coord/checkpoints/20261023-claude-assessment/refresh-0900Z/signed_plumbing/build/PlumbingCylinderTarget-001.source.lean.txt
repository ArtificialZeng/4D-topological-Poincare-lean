import ReembeddingCoreTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing

abbrev PositiveTime := Ioc (0 : ℝ) 1

def unitTime (t : PositiveTime) : I := ⟨t.val,t.property.1.le,t.property.2⟩

abbrev ActualBoundary (negative : Bool) := GlobalPlumbingBoundaryDefs.localBoundary negative
abbrev ActualAway (negative : Bool) := (GlobalPlumbingCore.localAxes negative)ᶜ

/-- Same physical boundary, same signed plumbing quotient, and the literal
old homotopy run backwards. No successful cylinder realization is an input. -/
def signedPlumbingCylinderTarget : Prop :=
  ∀ negative : Bool, ∃ H : (ActualBoundary negative × PositiveTime) ≃ₜ ActualAway negative,
    ∀ b t, (H (b,t) : LocalPatch negative) =
      GlobalPlumbingRetraction.localHomotopy negative (unitInterval.symm (unitTime t),b.val)

end Poincare4D.ActualPlumbingMappingCylinder
