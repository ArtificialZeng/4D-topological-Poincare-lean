import Poincare4D.FiniteKinkRetraction
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideNormalCylinder
open Set Metric Topology unitInterval GlobalSelfPlumbing
abbrev PositiveTime := Ioc (0 : ℝ) 1
def unitTime (t : PositiveTime) : I := ⟨t.val, t.property.1.le, t.property.2⟩
def BoundaryOutside (n : ℕ) : Set (FiniteKinkPorts.Outside n) :=
  {p | ‖(p.2 : Plane)‖ = normalRadius}
def AwayOutside (n : ℕ) : Set (FiniteKinkPorts.Outside n) :=
  {p | (p.2 : Plane) ≠ 0}
/-- The original outside cylinder, with original base, normal radius and homotopy. -/
def originalOutsideNormalCylinderTarget : Prop :=
  ∀ n : ℕ, ∃ H : (BoundaryOutside n × PositiveTime) ≃ₜ AwayOutside n,
    ∀ b t, (H (b,t) : FiniteKinkPorts.Outside n) =
      FiniteKinkRetraction.outsideHomotopy n (unitInterval.symm (unitTime t), b.val)
end Poincare4D.ActualOutsideNormalCylinder
