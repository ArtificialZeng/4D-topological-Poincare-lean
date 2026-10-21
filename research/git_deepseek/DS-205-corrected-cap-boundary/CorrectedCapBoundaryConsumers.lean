import CorrectedCapBoundary

/-!
# DS205 exact consumers and axiom audit surface

`exact_raw_consumer` consumes the frozen target alias without extra input.
`exact_expanded_consumer` elaborates the literal non-aliased theorem signature
independently, with the same binders and with no added hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedCapBoundaryConsumers

open GlobalSelfPlumbing (Plane normalRadius)
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap)

/-- The exact frozen raw target is consumed by the Main theorem. -/
theorem exact_raw_consumer :
    Poincare4D.CorrectedCapBoundaryTargets.capBoundaryTarget :=
  Poincare4D.CorrectedCapBoundary.cap_boundary

/-- Direct elaboration of the raw public signature, independent of its target alias. -/
theorem exact_expanded_consumer (n : Nat) (sign : Fin n → Bool) (k : Fin n)
    (q : Nat) (x : CompactHandle q) :
    (‖((cap sign k q x).1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
      ‖((cap sign k q x).2 : Plane)‖ = normalRadius) ↔
    ‖(x.2 : Plane)‖ = normalRadius :=
  Poincare4D.CorrectedCapBoundary.cap_boundary n sign k q x

#print axioms exact_raw_consumer
#print axioms exact_expanded_consumer
#print axioms Poincare4D.CorrectedCapBoundary.cap_boundary
#print Poincare4D.CorrectedCapBoundary.cap_boundary

end Poincare4D.CorrectedCapBoundaryConsumers
