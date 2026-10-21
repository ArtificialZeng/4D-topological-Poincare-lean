import CapBoundaryTrace

/-!
# DS205 frozen target: the whole corrected-cap boundary law

This file freezes the exact raw statement supplied by the DS205 dispatch.  The
operands are the existing `ArbitraryFinite.CompactHandle`, the existing
`ArbitraryTree.cap`, `GlobalSelfPlumbing.Plane`, `normalRadius`, and
`FiniteKinkPorts.outerRadius`.  No cap is replaced, no finite-pair theorem is
reproved, and no design, quotient or infinite-tower object is introduced.

The statement covers every parent kink count `n` (including `n = 0`, when the
`Fin n` index is empty), every sign function, every cap `k`, every child base
radius `q`, and EVERY point `x` of the entire closed child compact handle,
including its base seam and normal rim.  There is no unglued, interior,
small-normal or target-boundary hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedCapBoundaryTargets

open GlobalSelfPlumbing (Plane normalRadius)
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap)

/-- The frozen raw DS205 statement.  The exact theorem name and binders are
reproduced in `Poincare4D.CorrectedCapBoundary.cap_boundary` in the Main module. -/
def capBoundaryTarget : Prop :=
  ∀ (n : Nat) (sign : Fin n → Bool) (k : Fin n) (q : Nat) (x : CompactHandle q),
    (‖((cap sign k q x).1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
      ‖((cap sign k q x).2 : Plane)‖ = normalRadius) ↔
    ‖(x.2 : Plane)‖ = normalRadius

#check @capBoundaryTarget
#print capBoundaryTarget

end Poincare4D.CorrectedCapBoundaryTargets
