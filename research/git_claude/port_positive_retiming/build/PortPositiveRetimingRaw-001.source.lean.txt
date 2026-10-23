import PortPositiveRetimingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.PortPositiveRetimingNext
open Set Topology

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : portPositiveRetimingTarget) :
  ∀ (R : ℝ) (_hR : 0 < R) (a : ℝ) (ha : 0 < a) (ha1 : a < 1),
    ∃ Φ : (Direction × (unitInterval × PosTime)) ≃ₜ (PuncturedClosedDisk R × PosTime),
      ∀ p : Direction × (unitInterval × PosTime),
        ((Φ p).1 : Plane) =
            (R * ((ActualPortRaySquare.toSquare a ha ha1
              (p.2.1,⟨p.2.2.val,p.2.2.property.1.le,p.2.2.property.2⟩)).1 : ℝ)) • (p.1 : Plane) ∧
          ((Φ p).2 : ℝ) =
            ((ActualPortRaySquare.toSquare a ha ha1
              (p.2.1,⟨p.2.2.val,p.2.2.property.1.le,p.2.2.property.2⟩)).2 : ℝ) := h

end Poincare4D.PortPositiveRetimingNext

#print axioms Poincare4D.PortPositiveRetimingNext.exactRaw
